import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s40468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 747680007421476886) (lf 57349)) (node (lf 29140078338083) (lf 8043600165833586163756) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 126457259802696) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041039229092) (lf 138001461477438) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 110511187435657) (lf 9329000500) (lf 1044946175230820388) (lf 110511187435657)) (node (lf 103915728511141) (lf 954865381221548084) (lf 103915728511141) (lf 103915728511141)) (node (lf 99740291233317385855918090) (lf 136354475212896) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1666396739890462770) (lf 6124949611188743929864) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027202705) (lf 13690830859) (lf 1044946176036126768) (lf 14027202705)) (node (lf 169328347856916) (lf 900819988146356278) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085556937) (lf 1103512759985618956) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260675) (lf 855785093397463048) (lf 3260675) (lf 3260675))) (node (node (lf 14698143899) (lf 1008889885857579032) (lf 14698143899) (lf 14698143899)) (node (lf 106115691405471) (lf 981886980462428218) (lf 106115691405471) (lf 106115691405471)) (node (lf 6107521051) (lf 1130507971080994852) (lf 6107521051) (lf 6107521051)) (node (lf 3424565) (lf 765688908372852748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335429) (lf 83571943604235) (lf 1044949472826228758) (lf 1335429)) (node (lf 6912663591) (lf 8486367059599694495788) (lf 6912663591) (lf 6912663591)) (node (lf 12027628456416746422278) (lf 8412724216084984234060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 1103496270666399806) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652990688889487364) (lf 12214919222) (lf 909828290939273254) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 981894675969933364) (lf 4228259887) (lf 4228259887)) (node (lf 5436448837) (lf 1103472077786349576) (lf 5436448837) (lf 5436448837)) (node (lf 9224480056518695862450) (lf 8191020976244990836744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 1008926172627337306) (lf 108863999901766) (lf 1220629)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 891787498916200456) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 8486403099391829803072) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913153249393756454942) (lf 138001058676774) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 6051207677487115059220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 10201653272) (lf 6272640672762163413028) (lf 2483101701)) (node (lf 162730942431240) (lf 8265096202707324796972) (lf 162730942431240) (lf 162730942431240)) (node (lf 40136939708425) (lf 8412724220483030745172) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 1130514570432561222) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81605370723245044590002182) (lf 12482723851) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 1117009263874179124) (lf 16040452263) (lf 16040452263)) (node (lf 1062962225558880396) (lf 1103492968507588616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 25233924214) (lf 6272631650169745866760) (lf 25233924214) (lf 25233924214))) (node (node (lf 10256632912558071889926) (lf 125351439925259) (lf 7674737355146901635140) (lf 10256632912558071889926)) (node (lf 105565532897432) (lf 126456051843126) (lf 105565532897432) (lf 105565532897432)) (node (lf 1098995421161226388) (lf 1130512368188047382) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 9150503878454858579992) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 116561118134336) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 1130500274902138922) (lf 15101321425) (lf 15101321425)) (node (lf 3178833) (lf 7674593213570546450452) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 1116987274648551468) (lf 828759099465662500) (lf 13221798021)) (node (lf 837765199679471754) (lf 8486529189186280128556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912455598217) (lf 1026940568922259546) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503516619794991923246) (lf 134704133767248) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 891813893100847152) (lf 1187857)) (node (lf 97318457409680) (lf 868404) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730831) (lf 1103472078054785036) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 8191102041038283653128) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 774702702281457688) (lf 1071984267951456326) (lf 101715094462613)) (node (lf 9224218816401005428890) (lf 7822338323837052616762) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769429) (lf 1130511268944838682) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424553) (lf 6125012663782550487052) (lf 3424553) (lf 3424553))) (node (node (lf 1335331) (lf 125354526933016) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 7822338331533634011208) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 1103489672657010736) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 1044943975133790228) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 828759098526138390) (lf 548869)) (node (lf 6778429477) (lf 7527109346167288709164) (lf 6778429477) (lf 6778429477)) (node (lf 125907571875973) (lf 8043735291414593568844) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 138002266783818) (lf 1892455) (lf 1892455))) (node (node (lf 900803497552822404) (lf 425995) (lf 127554355396644) (lf 900803497552822404)) (node (lf 130304007577741) (lf 102261695397940) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410416439491) (lf 136354743648356) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007251) (lf 7305541231908302716936) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 1008922874092453972) (lf 127555160703024) (lf 5570207763)) (node (lf 1499191) (lf 8043699250522946633782) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 1103472078591655956) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3449251) (lf 127555697967112) (lf 3449251) (lf 3449251))) (node (node (lf 120409073901723) (lf 7822239225953552613400) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 9150593969139103825978) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410684874907) (lf 1130514568150859812) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359035) (lf 792710506137124876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 837753097467133963) (lf 1044957169407737878) (lf 1335431)) (node (lf 127005875298467) (lf 7527172396562072010796) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106338197510) (lf 123158993305676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 134705745215550) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11611021453) (lf 918836587893719098) (lf 127555698212902) (lf 11611021453)) (node (lf 7449468971) (lf 954875276826345524) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 1103475376321282056) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023543) (lf 6493929528659879837704) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720644) (lf 119856096428122) (lf 127556906319946) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 981884781439172662) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 138004279754772) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 909801897425715208) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 7822338327135587500096) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 1103490771497566246) (lf 15101321435) (lf 15101321435)) (node (lf 3342661) (lf 828744804740546580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 837764092583575559) (lf 7305658340891777351716) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 123159530176596) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076801067) (lf 138001997561926) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433745) (lf 954868683179196480) (lf 1044931881982099498) (lf 1433745)) (node (lf 3288719405) (lf 119853881704500) (lf 3288719405) (lf 3288719405)) (node (lf 5436465223) (lf 134699301928968) (lf 5436465223) (lf 5436465223)) (node (lf 136905775456441) (lf 7231862342004387381256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893331) (lf 15301959780) (lf 909834882774548548) (lf 10268893331)) (node (lf 1116998273120780440) (lf 7379562422871689527354) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14161600663) (lf 137998776336406) (lf 14161600663) (lf 14161600663)) (node (lf 3195163) (lf 7305577262904345001996) (lf 3195163) (lf 3195163))) (node (node (lf 12953313433) (lf 8412670144302153367576) (lf 12953313433) (lf 12953313433)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 1130514568553513002) (lf 1859683) (lf 1859683)) (node (lf 3277139) (lf 7453277320681902964756) (lf 3277139) (lf 3277139)))) (node (node (node (lf 188423) (lf 102263909990452) (lf 7453277329477995986980) (lf 188423)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 9150621008329054142554) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040706222) (lf 138004280246352) (lf 16040706222) (lf 16040706222))) (node (node (lf 3288473609) (lf 13422878792) (lf 127555698294832) (lf 3288473609)) (node (lf 1466419) (lf 8043618185729653817398) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 1103475376589717516) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 7305676339897124077576) (lf 2007229) (lf 2007229))) (node (node (lf 10268876937) (lf 7822194189957278826520) (lf 127557308186704) (lf 10268876937)) (node (lf 1548475) (lf 918836585679126586) (lf 1548475) (lf 1548475)) (node (lf 66526426865689) (lf 137999044771866) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195179) (lf 7453178237092054122508) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8265096218100487585864) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 1103492971191943216) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 1044949472692011028) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 855785094336987158) (lf 548875)) (node (lf 125905692565637) (lf 8412553061706957799468) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 954875278302806092) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643271) (lf 138003608961118) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 221195) (lf 918834388870463542) (lf 7305703377987562766374) (lf 221195)) (node (lf 8707709976289488486564) (lf 981890277923356724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981897982156300426) (lf 1103458883646619656) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 116557293109332) (lf 936853188446388286) (lf 12013707411)) (node (lf 65425170161687) (lf 918834386655871030) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008921229322158224) (lf 1130496974890811412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3178761) (lf 855758701897170952) (lf 3178761) (lf 3178761))) (node (node (lf 1269901) (lf 100065759117336) (lf 1269901) (lf 1269901)) (node (lf 864796144299262110) (lf 126456320278586) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1126020317460381850) (lf 1130525563267301412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211583) (lf 936849886958714892) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597579) (lf 981868290979348504) (lf 7453250302382673575962) (lf 1597579)) (node (lf 1035927981061849222) (lf 9150485875051465343020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 1117004865827848268) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 1130514570298343492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 981886979388424203) (lf 7674737338654227218470) (lf 112711552835717)) (node (lf 11879702699) (lf 112157300195380) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 134702523547656) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712130791) (lf 7674521149379438624776) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 14630469643) (lf 15570763864) (lf 10268876933)) (node (lf 9076653869361651925142) (lf 8486511180285328752694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385285) (lf 1130493676490096662) (lf 5973385285) (lf 5973385285)) (node (lf 3326223) (lf 127552476348424) (lf 3326223) (lf 3326223))) (node (node (lf 1302679) (lf 8412616101106624823320) (lf 1302679) (lf 1302679)) (node (lf 106115557171377) (lf 918839884214009920) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 1130517866820010022) (lf 14967070927) (lf 14967070927)) (node (lf 3260743) (lf 8781325800401094754324) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 918828887084204043) (lf 6494019616045590200356) (lf 9463472261)) (node (lf 96218878664867) (lf 8486484153190006341676) (lf 96218878664867) (lf 96218878664867)) (node (lf 12101460473106039078920) (lf 126458065109076) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1630361895557480490) (lf 138004280164422) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 1008911878976176192) (lf 127555698245674) (lf 1695883)) (node (lf 401453) (lf 1035951066443415604) (lf 401453) (lf 401453)) (node (lf 6375989323) (lf 134705744773128) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 738665111585325064) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6715326495144419672198) (lf 15436177510) (lf 1071964470836396100) (lf 6715326495144419672198)) (node (lf 1414164371814629418) (lf 8486367067296275890234) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577519767) (lf 1130534358420930582) (lf 16577519767) (lf 16577519767)) (node (lf 3326235) (lf 8191020978444014092300) (lf 3326235) (lf 3326235))) (node (node (lf 1843353) (lf 116558433779736) (lf 1843353) (lf 1843353)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 6778806307) (lf 1130525563669954602) (lf 6778806307) (lf 6778806307)) (node (lf 3342681) (lf 101165002588180) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1237127) (lf 119856096297012) (lf 1044931881579446308) (lf 1237127)) (node (lf 1351104630041640972) (lf 954863182198259764) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1044949476249731208) (lf 136354072559706) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 24696963152) (lf 16443572312) (lf 24696963152) (lf 24696963152))) (node (node (lf 1187981) (lf 1008918476045942860) (lf 7305793455477668479024) (lf 1187981)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 134702523580428) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 7010555456314998652936) (lf 17249018049) (lf 17249018049))) (node (node (lf 828746454143238280) (lf 8486276976612030644248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 66526426767385) (lf 1103473179177041956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326251) (lf 7453223273088327909388) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 981879282806980652) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 981894677043822664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474425509) (lf 134701986283568) (lf 128108474425509) (lf 128108474425509)) (node (lf 3441003) (lf 1071938082557329428) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1044943975268007958) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 7822284272944942678060) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 8412697194487219961932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288199) (lf 138004682702958) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1269899) (lf 1008906381418037302) (lf 1044931881713664038) (lf 1269899)) (node (lf 8707709976289488437388) (lf 1116998268757737524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1103464381204840456) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 828743704423596040) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 909834889216999492) (lf 14161207443)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 12470404363979179180050) (lf 138001058529300) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3326217) (lf 882780299661443080) (lf 3326217) (lf 3326217))) (node (node (lf 1220749) (lf 8264979098121896673304) (lf 1220749) (lf 1220749)) (node (lf 175926223028272) (lf 7527172407557188288576) (lf 175926223028272) (lf 175926223028272)) (node (lf 794709) (lf 1130496976098770982) (lf 794709) (lf 794709)) (node (lf 3408193) (lf 1044943974596919308) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 1035911486239457304) (lf 909828290133966874) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 918828889097732140) (lf 3288653833) (lf 3288653833)) (node (lf 8486430125394151096454) (lf 8412697198885266473044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 1130525565414785092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 647185) (lf 102261695397899) (lf 936839987864404006) (lf 647185)) (node (lf 11745452199) (lf 1008922871206674484) (lf 11745452199) (lf 11745452199)) (node (lf 130305886822541) (lf 1103489669972656136) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 7305604282303086018568) (lf 16577781943) (lf 16577781943))) (node (node (lf 954846693886673028) (lf 1117015861950873696) (lf 1044943977952362558) (lf 954846693886673028)) (node (lf 106115288719513) (lf 8486529194683838267446) (lf 106115288719513) (lf 106115288719513)) (node (lf 12544182333624451366932) (lf 1130500273559961622) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277077) (lf 5682263784414951669772) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 7822338305145354944536) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 8412670166292385923136) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 134705745018918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 7674584206371291693076) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 1008900883591462956) (lf 7453250307880231714852) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 8412724198492798189612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035271) (lf 8412724223781565628506) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307430383788) (lf 138002265997386) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1433759) (lf 918844284206678088) (lf 1044946175633473578) (lf 1433759)) (node (lf 106114751783085) (lf 1117018059967332404) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 7231871349203642138632) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346057) (lf 868363) (lf 1044949476047454278) (lf 48929945346057)) (node (lf 105015911211163) (lf 8265042167208377647162) (lf 105015911211163) (lf 105015911211163)) (node (lf 135254024700054) (lf 1130500273828397082) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260711) (lf 6272568601973985820684) (lf 3260711) (lf 3260711))) (node (node (lf 12953264273) (lf 119856968712216) (lf 12953264273) (lf 12953264273)) (node (lf 14161633475) (lf 1035933474525855808) (lf 14161633475) (lf 14161633475)) (node (lf 15369789603) (lf 134702523875376) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 7674728321559367811092) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899086345) (lf 125351036878859) (lf 7305793448880598712356) (lf 4899086345)) (node (lf 130304007577771) (lf 100062672109620) (lf 130304007577771) (lf 130304007577771)) (node (lf 58829979639883) (lf 1035951066711900256) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 134706148212846) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 112159515033676) (lf 891809489148756016) (lf 11879456905)) (node (lf 12550824099) (lf 864791191127326774) (lf 12550824099) (lf 12550824099)) (node (lf 101553310987325458780586000) (lf 1130514566540247052) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7674638242969750470664) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033136959498) (lf 900803493190074392) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893935505438) (lf 116560715481146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 828753600296828940) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 1116987273641361452) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1008916274808094792) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 138004279984176) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375473) (lf 7674584207470803320854) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 6494019608349008805910) (lf 90117)) (node (lf 55528894275619) (lf 8264961094718503436332) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342661) (lf 1117002666804592712) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003056068993060733092) (lf 134703329247300) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 684626317392527492) (lf 136348502523956) (lf 936838888352776228) (lf 684626317392527492)) (node (lf 97318390243469) (lf 1008908577555300404) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1035953265735155812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 6272523563778688778248) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 981901273039798283) (lf 936845485422542896) (lf 1204243)) (node (lf 1387137825643986964) (lf 9150485880549023481910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 114912724066449) (lf 1130534357749841932) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293443) (lf 891813890416492552) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1026904284635496472) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372719) (lf 119859250413626) (lf 106115691372719) (lf 106115691372719)) (node (lf 52232909840411) (lf 1103489671851704356) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 1044928581433901068) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 999881586957287446) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 864785693569187884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 8486511192379956658252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1130517868430622782) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797105876965343236) (lf 12214255627) (lf 936849888703545382) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 1008916274136809524) (lf 7449485359) (lf 7449485359)) (node (lf 44535388872717) (lf 1130493675550572552) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 6051207670890045292552) (lf 2040053) (lf 2040053))) (node (node (lf 46732801155093) (lf 1026940570868416602) (lf 127556637884486) (lf 46732801155093)) (node (lf 105015642841255) (lf 8265123229802647207990) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794259) (lf 134700107235348) (lf 1794259) (lf 1794259)) (node (lf 3293453) (lf 8191246156226359771144) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 8043645190834743672856) (lf 2080595991) (lf 2080595991)) (node (lf 12953575613) (lf 900825485704495168) (lf 12953575613) (lf 12953575613)) (node (lf 12913153249393756454942) (lf 1130507971215212582) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 6124994653782087483412) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630585349) (lf 10200743947) (lf 6494001601647080685604) (lf 4630585349)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 8486511196778003169364) (lf 48933703852103) (lf 48933703852103)) (node (lf 1117020816129425608) (lf 1103496271203270726) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187979) (lf 12483387450) (lf 7231916403891613597738) (lf 1187979)) (node (lf 16040583343) (lf 14227767348) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027648652) (lf 1130514566271811592) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 206716307161176) (lf 6493992579054663139336) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256632915856673923078) (lf 1117018061242564708) (lf 891820484265033796) (lf 10256632915856673923078)) (node (lf 136352328261814) (lf 1116992771199942710) (lf 136352328261814) (lf 136352328261814)) (node (lf 134154714382484) (lf 1130514567211335702) (lf 134154714382484) (lf 134154714382484)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079))) (node (node (lf 1302681) (lf 112160387203096) (lf 1302681) (lf 1302681)) (node (lf 4765294659) (lf 8265123235300205346880) (lf 4765294659) (lf 4765294659)) (node (lf 17248821471) (lf 138001058709546) (lf 17248821471) (lf 17248821471)) (node (lf 3211601) (lf 7674611227969055965204) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7231862348606289805445) (lf 1116987274916986924) (lf 7010555471708161441828) (lf 7231862348606289805445)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 9150612001129799385178) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902862) (lf 138002668650576) (lf 16040902862) (lf 16040902862))) (node (node (lf 1140957193) (lf 1035937874518523976) (lf 909828291610361904) (lf 1140957193)) (node (lf 864788446912544912) (lf 16643981364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 1130493675819008012) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 1044926382142177288) (lf 2105581) (lf 2105581))) (node (node (lf 10268893321) (lf 7084324427007554584600) (lf 936859779073704010) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287332377) (lf 1130512368456482842) (lf 53332287332377) (lf 53332287332377)) (node (lf 3457321) (lf 6272586616372495335436) (lf 3457321) (lf 3457321))) (node (node (lf 2617548835) (lf 126454038577176) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 195719848542276) (lf 1130511270421233712) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 7674755343157132083220) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 7674638250666331865110) (lf 155655)) (node (lf 29140078338053) (lf 7822257251347178405932) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 8265096220299510841420) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 134704134553680) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900803498022609030) (lf 1138740) (lf 1071984265669754916) (lf 900803498022609030)) (node (lf 103915460010125) (lf 12482723892) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 15435907174) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007219) (lf 7453115184498247565320) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1026937272333533268) (lf 1071953475720118320) (lf 1812127763)) (node (lf 34638307680295) (lf 8265060179407863906358) (lf 34638307680295) (lf 34638307680295)) (node (lf 8265082710607389065360) (lf 1130493676355878932) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 7231979435594699227144) (lf 3482023) (lf 3482023))) (node (node (lf 120409073868947) (lf 8264961083723387158552) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 123157785346106) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1126021967331868874) (lf 1103496268921569316) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391803) (lf 1044931879968833548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 864774695634010123) (lf 6272631660065350516762) (lf 1597575)) (node (lf 127005875364007) (lf 7822320301741961707564) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512067) (lf 9150611993433217990732) (lf 13490512067) (lf 13490512067)) (node (lf 9076870068535266394278) (lf 138004280098878) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758505101) (lf 954865381221548043) (lf 1071957877524906022) (lf 13758505101)) (node (lf 4228243495) (lf 981896874993221684) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1130496974085505032) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876947) (lf 1117012563684425818) (lf 1071967774337515594) (lf 10268876947)) (node (lf 135802505322647) (lf 9150566945342316298294) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569875) (lf 1130534358286712852) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 936823495189987336) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 7527172385566955733016) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 8265060184905422045248) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195727) (lf 1130512369261789222) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 7453160227091591118868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 837764092583575563) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1026937270387376212) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1103503967784779846) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695889) (lf 954868679756480523) (lf 855785095679164458) (lf 1695889)) (node (lf 4362477615) (lf 1117012562409111604) (lf 4362477615) (lf 4362477615)) (node (lf 6376005711) (lf 137997836812296) (lf 6376005711) (lf 6376005711)) (node (lf 141303956185273) (lf 7305649318299359805448) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282175639) (lf 1117019160485757030) (lf 936856480538820676) (lf 12282175639)) (node (lf 136352328261784) (lf 7527136375461634375738) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577716423) (lf 1130525562327777302) (lf 16577716423) (lf 16577716423)) (node (lf 3244315) (lf 7453151215494289850380) (lf 3244315) (lf 3244315))) (node (node (lf 15101075615) (lf 8486457120597125791768) (lf 15101075615) (lf 15101075615)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 1130517867088445482) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 7674638249566820237332) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 109960223064116) (lf 7674638258362913259556) (lf 319495)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 126458467762266) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407076245678) (lf 1103512764549021776) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957257) (lf 13422362635) (lf 1071957878195994672) (lf 5435957257)) (node (lf 3691421747) (lf 8264979114614571089974) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1130496974353940492) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 7674611221371986198536) (lf 1941693) (lf 1941693))) (node (node (lf 12416393365) (lf 8043555118842196099096) (lf 1071971067906162768) (lf 12416393365)) (node (lf 12953559213) (lf 112162668904506) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769417) (lf 1130525562596212762) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244331) (lf 1044919785340747788) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 864785690750517292) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021381) (lf 9150539933640156676168) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848296484) (lf 1130514568956166192) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 8781587009179482718228) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 936849887629803542) (lf 286739)) (node (lf 94569074278532) (lf 837764095804915756) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608643239) (lf 16443572408) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 352267) (lf 954863185889493046) (lf 7674638259462424887334) (lf 352267)) (node (lf 8707655931444491223180) (lf 1008911876090232884) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 981896882577490058) (lf 1130480481410842632) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 6124985639985762959368) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 116555346771979) (lf 104465953390654) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 112162400469046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 1103478675661520916) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211529) (lf 7305793433487435923464) (lf 3211529) (lf 3211529))) (node (node (lf 1548443) (lf 7527109335172172431384) (lf 1548443) (lf 1548443)) (node (lf 864796144030826654) (lf 1116994970223198266) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794715) (lf 134705745002532) (lf 794715) (lf 794715)) (node (lf 3277119) (lf 101164465717260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 1008889888743620632) (lf 7305703371390492999706) (lf 1335443)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503794375) (lf 13691076684) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1103496271069052996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758734477) (lf 981886982677020730) (lf 891803991590617126) (lf 13758734477)) (node (lf 11879702695) (lf 1117004865827602484) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 138001058430984) (lf 130306155323589) (lf 130306155323589)) (node (lf 2040055) (lf 675614716802023432) (lf 2040055) (lf 2040055))) (node (node (lf 14295441557) (lf 14630871130) (lf 130854232637528) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 1008906379203444790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385237) (lf 1130494776001740822) (lf 5973385237) (lf 5973385237)) (node (lf 3178773) (lf 1071931485487562760) (lf 3178773) (lf 3178773))) (node (node (lf 1564831) (lf 900803495471939608) (lf 1564831) (lf 1564831)) (node (lf 12953559225) (lf 112163071557696) (lf 12953559225) (lf 12953559225)) (node (lf 14967070879) (lf 134701315194918) (lf 14967070879) (lf 14967070879)) (node (lf 3293511) (lf 1044919785877618708) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 954857688062918700) (lf 828755800930730020) (lf 10000343173)) (node (lf 102816082665643) (lf 981879283881033772) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614661) (lf 1117009263874359380) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 1103512763877933126) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302663) (lf 1116998270033264704) (lf 7674728333653995716650) (lf 1302663)) (node (lf 4362477613) (lf 1117015860944044084) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 138004279656456) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521933496) (lf 1044925282630533128) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1253401) (lf 136348502524010) (lf 1044946177512521798) (lf 1253401)) (node (lf 1414164371814629402) (lf 864793390150582330) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135254830104774) (lf 1130493676758532122) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162407) (lf 1044916486805815308) (lf 3162407) (lf 3162407))) (node (node (lf 1581201) (lf 8412697165899917639704) (lf 1581201) (lf 1581201)) (node (lf 13624729795) (lf 123158187999296) (lf 13624729795) (lf 13624729795)) (node (lf 7181492323) (lf 134705745051690) (lf 7181492323) (lf 7181492323)) (node (lf 3211615) (lf 127555698065428) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 123154362794036) (lf 101166076330020) (lf 1368199)) (node (lf 1351106279510409228) (lf 981884780365135924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 1026943867457142880) (lf 1663051) (lf 1663051)) (node (lf 24696963120) (lf 134706147213400) (lf 24696963120) (lf 24696963120))) (node (node (lf 11879456909) (lf 1026932871938015243) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 12550856883) (lf 7379562420672666271798) (lf 12550856883) (lf 12550856883)) (node (lf 5436448841) (lf 138001058463756) (lf 5436448841) (lf 5436448841)) (node (lf 17248821441) (lf 7231916385199915925512) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269787) (lf 9150359763266782461976) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 8486457139288823463994) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987481672) (lf 1130494776941264932) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3375405) (lf 7674584201973245181964) (lf 3375405) (lf 3375405))) (node (node (lf 12013854883) (lf 1008900880973856812) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 9150566955237920948296) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497681093) (lf 138000521166896) (lf 130307497681093) (lf 130307497681093)) (node (lf 3285391) (lf 6125057705276382412822) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 909809594007109654) (lf 1106053)) (node (lf 1026915284114751620) (lf 8043645201829859950636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 981896876067078220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288167) (lf 1130511271360757822) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1400971) (lf 1026920779659116598) (lf 855785095410728998) (lf 1400971)) (node (lf 1433647) (lf 12885426228) (lf 1433647) (lf 1433647)) (node (lf 5436448843) (lf 1130485978969063432) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 14228185172) (lf 936856486981271620) (lf 12013756563)) (node (lf 101717107957911) (lf 8486457137089800208438) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 1130507970007253012) (lf 1745107) (lf 1745107)) (node (lf 3178765) (lf 8781532959386884407304) (lf 3178765) (lf 3178765))) (node (node (lf 1548437) (lf 837753100688637976) (lf 1548437) (lf 1548437)) (node (lf 21475369022) (lf 7822320312737077985344) (lf 21475369022) (lf 21475369022)) (node (lf 794701) (lf 1103478676869480486) (lf 794701) (lf 794701)) (node (lf 3440961) (lf 7674755338759085572108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 83571944275992) (lf 101165405241370) (lf 1089541)) (node (lf 3288637449) (lf 9150503889449974857772) (lf 3288637449) (lf 3288637449)) (node (lf 1646665) (lf 981901274113589332) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 134705745264708) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 253963) (lf 102263910383674) (lf 1044949473899970598) (lf 253963)) (node (lf 12819226795) (lf 1026937269984591924) (lf 12819226795) (lf 12819226795)) (node (lf 1062963875027697860) (lf 1130511267736879112) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023607) (lf 7674539163777948139528) (lf 2023607) (lf 2023607))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1044946176975650878) (lf 1237015)) (node (lf 136902151184567) (lf 1026920777712959542) (lf 136902151184567) (lf 136902151184567)) (node (lf 117112149942421) (lf 134702523662358) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326229) (lf 6051198665889813790732) (lf 3326229) (lf 3326229))) (node (node (lf 14966579355) (lf 8265060162915189489688) (lf 14966579355) (lf 14966579355)) (node (lf 17248559289) (lf 8486457142587358347328) (lf 17248559289) (lf 17248559289)) (node (lf 6510288977) (lf 138004279902246) (lf 6510288977) (lf 6510288977)) (node (lf 3195211) (lf 738671708655091732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 1008900883859898412) (lf 7674611236765148987428) (lf 13221601413)) (node (lf 783720904639398026) (lf 1008900881645305900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912455614601) (lf 1008926170412744794) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 1130525565817438282) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 918844280247222283) (lf 936842186887659562) (lf 1695903)) (node (lf 106114751766673) (lf 15301640244) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 1130484879725854732) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 7305658325498614562824) (lf 2105595) (lf 2105595))) (node (node (lf 48929945329673) (lf 1138794) (lf 999907975236354118) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 8486403096093294919738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135254830006422) (lf 134702523695130) (lf 135254830006422) (lf 135254830006422)) (node (lf 3309863) (lf 6493929530858903093260) (lf 3309863) (lf 3309863))) (node (node (lf 15101075609) (lf 8412724187497681911832) (lf 15101075609) (lf 15101075609)) (node (lf 15235375299) (lf 126456722931776) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 138001058758704) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 7674737328758622568468) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4899151881) (lf 125353654517812) (lf 7674728330355460833316) (lf 4899151881)) (node (lf 95119232770189) (lf 12214255668) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979607107) (lf 126458870415456) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 138004683096174) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 1117004866834595916) (lf 8191246178216592326704) (lf 14026940553)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 1130517865075179532) (lf 114912858317001) (lf 114912858317001)) (node (lf 3219847) (lf 792708307113869320) (lf 3219847) (lf 3219847))) (node (node (lf 10404369013426501148682) (lf 918817891967991832) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11732412989545260630046) (lf 8265123232001670463546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6376087579) (lf 1130500274499485732) (lf 6376087579) (lf 6376087579)) (node (lf 3522861) (lf 7453232280287582666764) (lf 3522861) (lf 3522861))) (node (node (lf 8338730055520019054755) (lf 11543150636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 9150593976835685220424) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1103512762401538096) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408241) (lf 6494001593950499291158) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3359091) (lf 765694405930991638) (lf 155653)) (node (lf 3557138469) (lf 8486322023603420708908) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 13422641224) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 134703463465030) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379382255801213173892) (lf 136348770959412) (lf 1044949473765752868) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 1026922976333217844) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 126459138850916) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056437) (lf 6493884492663606050824) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 981901276328181844) (lf 1044949474571059248) (lf 1543675923)) (node (lf 1387137825643986964) (lf 109963377180726) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556881) (lf 1130485979774369812) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 936849886690279432) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 1116976278525083672) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372703) (lf 8412724206189379584058) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 1103490771363348516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522869) (lf 828759097855049740) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138823) (lf 774702701744422923) (lf 127553415872534) (lf 1138823)) (node (lf 100617059360931) (lf 9150449846254446313516) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736542807803314182) (lf 1008918473831350348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 138001460691006) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 864793387331960843) (lf 101166210547750) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1117002666804314164) (lf 3154468903) (lf 3154468903)) (node (lf 5436448781) (lf 1103473177297993736) (lf 5436448781) (lf 5436448781)) (node (lf 2007269) (lf 6124994647185017716744) (lf 2007269) (lf 2007269))) (node (node (lf 10182836929063844724740) (lf 1026940571136852058) (lf 1071965575314260038) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 8412697182392592056374) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 1130525562193559572) (lf 1728707) (lf 1728707)) (node (lf 3326221) (lf 1044943974328483848) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 8412580072309605793816) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 9150485886046581620800) (lf 106115691389105) (lf 106115691389105)) (node (lf 1576312652513787934) (lf 1103489671985922086) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195205) (lf 6272568606372032331796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409392645) (lf 94567328546860) (lf 828753601907441700) (lf 1409392645)) (node (lf 58827026571307) (lf 8486457131592242069548) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120453641) (lf 1008922871877861460) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093896) (lf 1130517868967493702) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 900825487650652224) (lf 7674638261661448142890) (lf 1187975)) (node (lf 8781505959783715651750) (lf 1008926169741606964) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1695823) (lf 1103496267042521096) (lf 1695823) (lf 1695823)) (node (lf 25233924184) (lf 828752500516749320) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256632915856606773254) (lf 15301927012) (lf 8191246189211708604484) (lf 10256632915856606773254)) (node (lf 1116998273120780440) (lf 12214681654) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14967005383) (lf 1103496267982045206) (lf 14967005383) (lf 14967005383)) (node (lf 3326231) (lf 7010429357724455305228) (lf 3326231) (lf 3326231))) (node (node (lf 1581215) (lf 8043735262827291246616) (lf 1581215) (lf 1581215)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 1130507971483648042) (lf 17248821457) (lf 17248821457)) (node (lf 3244369) (lf 765693306419363860) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 11543085067) (lf 7231916400593078714404) (lf 1105927)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 125358956118106) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902830) (lf 1130525566220091472) (lf 16040902830) (lf 16040902830))) (node (node (lf 3288473613) (lf 109960223342664) (lf 936849889374634032) (lf 3288473613)) (node (lf 105564995960976) (lf 7527109351664846848054) (lf 105564995960976) (lf 105564995960976)) (node (lf 14966972619) (lf 1103473177566429196) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 6494019600652427411464) (lf 2105533) (lf 2105533))) (node (node (lf 12416393367) (lf 7379472332187444281368) (lf 1044949476315889738) (lf 12416393367)) (node (lf 12953559227) (lf 8265060181606887161914) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865737) (lf 1130514567479771162) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522857) (lf 6493947545257412608012) (lf 3522857) (lf 3522857))) (node (node (lf 2885984291) (lf 1116976278525526040) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848542244) (lf 1103490772168654896) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539301) (lf 909808494495481876) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 792716003695263766) (lf 548871)) (node (lf 55528894341157) (lf 8043618180232095678508) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 8412670172889455689804) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 138002669437008) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1138699) (lf 837769590141796359) (lf 828755801064947750) (lf 1138699)) (node (lf 130303739076749) (lf 918839882200645684) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 136354877866086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056439) (lf 7674476113383164837896) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 1071984266475061296) (lf 10134659219)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 941365585509941392) (lf 1103473178103300116) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3514795) (lf 7305766411889671651336) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539877081226) (lf 819738702179123224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144299327662) (lf 125356808634426) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1126021967331868826) (lf 1130517866685792292) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440955) (lf 882806691430170636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 900803497686532120) (lf 6493992588950267789338) (lf 1204363)) (node (lf 819750800901554310) (lf 8043681230626878980140) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127007083520195) (lf 125358016593996) (lf 127007083520195) (lf 127007083520195)) (node (lf 8781695141208057757862) (lf 1130534361105285182) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988677) (lf 954865384912748602) (lf 7674728331454972461094) (lf 11610988677)) (node (lf 7449468967) (lf 1008918473160097844) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871749) (lf 1103478674856214536) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 7231799291609604079624) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 14630469639) (lf 114361558040656) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 119858981978166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 1044949471886704648) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 7822320290746845429784) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 8412634137495366893632) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321423) (lf 1130514568285077542) (lf 15101321423) (lf 15101321423)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 900814492534374444) (lf 747687704002871332) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 8265123224305089069100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 1130525565549002822) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302667) (lf 954868683447631936) (lf 909828291207708714) (lf 1302667)) (node (lf 4362477613) (lf 14630469684) (lf 4362477613) (lf 4362477613)) (node (lf 7449747535) (lf 1103503963624030216) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284712) (lf 7453223270889304653832) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159251) (lf 15436144742) (lf 8781587035567761784900) (lf 12282159251)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 14966907031) (lf 134705744887830) (lf 14966907031) (lf 14966907031)) (node (lf 3277083) (lf 7674512144379207122956) (lf 3277083) (lf 3277083))) (node (node (lf 1253521) (lf 954846691000483864) (lf 1253521) (lf 1253521)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 134701583630378) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 792714904183635988) (lf 3178841) (lf 3178841)))) (node (node (node (lf 581639) (lf 109960491499572) (lf 792723700276658212) (lf 581639)) (node (lf 1351106279510458404) (lf 136350985551916) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044945627757707400) (lf 1117012562409242714) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407076245678) (lf 1130534362313244752) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 954875276826345483) (lf 7674701315354766327856) (lf 5436219409)) (node (lf 3959857203) (lf 837769593363054646) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1103478675124649996) (lf 16040845519) (lf 16040845519)) (node (lf 1153058959936815292) (lf 765686709349597192) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 101715094446217) (lf 8264916047727113371672) (lf 1071984268622544976) (lf 101715094446217)) (node (lf 1581245) (lf 8043735281518988918842) (lf 1581245) (lf 1581245)) (node (lf 53332287234073) (lf 138004279803930) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260715) (lf 8781343810401557757964) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 900814488306352172) (lf 12013838499) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 116561655005256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132963) (lf 1103496269726875696) (lf 130307766132963) (lf 130307766132963)) (node (lf 3359083) (lf 999880487445659668) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 101165136805910) (lf 548883)) (node (lf 125355869642914) (lf 102266124582956) (lf 125355869642914) (lf 125355869642914)) (node (lf 7822338331541218279556) (lf 116561923440716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777095) (lf 16846225592) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 614411) (lf 981884783653765174) (lf 792724799788285990) (lf 614411)) (node (lf 8707709976289488486540) (lf 1026926274868150324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982089117834) (lf 1103463281693196296) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056419) (lf 6272559592575707807752) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 116557561544788) (lf 127556101013566) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 8043735279319965663286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 7453367386077380771848) (lf 3227913) (lf 3227913))) (node (node (lf 10403094669) (lf 7822257240352062128152) (lf 10403094669) (lf 10403094669)) (node (lf 860289795624386718) (lf 12483117114) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 745557) (lf 1103512761596231716) (lf 745557) (lf 745557)) (node (lf 3350935) (lf 127555697999884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 1026904286984699928) (lf 7674638252865355120666) (lf 1597587)) (node (lf 3288653861) (lf 7822338316140471222316) (lf 3288653861) (lf 3288653861)) (node (lf 15503777987) (lf 136353133035596) (lf 15503777987) (lf 15503777987)) (node (lf 136904835916005) (lf 134703328460868) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046280383705464964) (lf 1008908580441292858) (lf 8191246172719034187814) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 13690830900) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 1103486371437723656) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130743) (lf 6125012661583527231496) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108257235077) (lf 123152416636939) (lf 127558248497246) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 9150593966940080570422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 1130496975025029142) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 1071984263790706696) (lf 3195157) (lf 3195157))) (node (node (lf 1826975) (lf 9150485864056349065240) (lf 1826975) (lf 1826975)) (node (lf 12953559217) (lf 8043735284817523802176) (lf 12953559217) (lf 12953559217)) (node (lf 1008928926708908190) (lf 137999850078246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342663) (lf 6125057704176870785044) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 7010528450110397169700) (lf 11074084997)) (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 14227947604) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 1130534361642156102) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 12886007872) (lf 882798991359115306) (lf 1433735)) (node (lf 4362477585) (lf 15033172020) (lf 4362477585) (lf 4362477585)) (node (lf 6375989319) (lf 1103512759717183496) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410180968632) (lf 6494001586253917896712) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13745439023113) (lf 136348770959466) (lf 936857580050448454) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 7527172404258653405242) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122059885166742) (lf 1130494776270176282) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 8781316788803793485836) (lf 3211559) (lf 3211559))) (node (node (lf 1843345) (lf 981868288764755992) (lf 1843345) (lf 1843345)) (node (lf 14161600707) (lf 8486529200181396406336) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 138004279935018) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 7674701299961603538964) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1630343) (lf 123154631229492) (lf 127555698196516) (lf 1630343)) (node (lf 97318390292645) (lf 1008906378532012084) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033081294923) (lf 9150612004428334268512) (lf 50033081294923) (lf 50033081294923)) (node (lf 202317522141232) (lf 138004682096728) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14026940557) (lf 1035940073541779532) (lf 882802289893998640) (lf 14026940557)) (node (lf 12282388643) (lf 7822284278442500816950) (lf 12282388643) (lf 12282388643)) (node (lf 6510223437) (lf 1130507969470382092) (lf 6510223437) (lf 6510223437)) (node (lf 141303889002688) (lf 7305703361494888349704) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738740763) (lf 94568200896536) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 954865382698156090) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691792317210304249880) (lf 1103475378200330276) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3391789) (lf 738667310608580620) (lf 3391789) (lf 3391789))) (node (node (lf 15235080355) (lf 1026915279751774252) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853827) (lf 119860189937736) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 1130525564072607792) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309935) (lf 6272631657866327261206) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1044946174291296278) (lf 1138821)) (node (lf 125355869642884) (lf 8265006130714777223212) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172896167501956) (lf 9150566957436944203852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608413863) (lf 1130512370872401982) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1663115) (lf 100064887128118) (lf 882806693175001126) (lf 1663115)) (node (lf 3288719403) (lf 918844280247222324) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 1103466580228128776) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7674512142180183867400) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 14227767307) (lf 127556503666756) (lf 14161240211)) (node (lf 105015777091751) (lf 954863183674900534) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 1130512368053829652) (lf 14698586323) (lf 14698586323)) (node (lf 3195149) (lf 7453376393276635529224) (lf 3195149) (lf 3195149))) (node (node (lf 1548429) (lf 102264782405656) (lf 1548429) (lf 1548429)) (node (lf 175926223028272) (lf 8043681241621995257920) (lf 175926223028272) (lf 175926223028272)) (node (lf 696397) (lf 1130500274633703462) (lf 696397) (lf 696397)) (node (lf 3473729) (lf 909804096448970764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 83572212711448) (lf 127555698114586) (lf 872488965)) (node (lf 162730942447652) (lf 112161729380396) (lf 162730942447652) (lf 162730942447652)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 1103512763743715396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385035) (lf 1116994971498381370) (lf 127554489614374) (lf 385035)) (node (lf 16040452267) (lf 1035944469373550644) (lf 16040452267) (lf 16040452267)) (node (lf 936861435992506508) (lf 1103490769484300296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 693629115311538184) (lf 2039929) (lf 2039929))) (node (node (lf 84022336846697872777953286) (lf 15033491552) (lf 936853182003937342) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 125356540198966) (lf 136901614297241) (lf 136901614297241)) (node (lf 134154714497220) (lf 138001058545686) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 8412634115505134338072) (lf 12819095703) (lf 12819095703)) (node (lf 17248559281) (lf 954868681233039424) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457315920) (lf 1130534359494672422) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 6494001592850987663380) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074183301) (lf 94565113888779) (lf 765702102512386084) (lf 11074183301)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147913) (lf 9150593986731289870426) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 138004280197194) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695919) (lf 954873077803057163) (lf 855785096081817648) (lf 1695919)) (node (lf 864788446912544912) (lf 126450951569460) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 1130485979237498892) (lf 14027448519) (lf 14027448519)) (node (lf 2056429) (lf 7674593206973476683784) (lf 2056429) (lf 2056429))) (node (node (lf 10268893333) (lf 16644104312) (lf 127556637098054) (lf 10268893333)) (node (lf 9224227824150620029082) (lf 900822187169611834) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108007568218308758) (lf 138001058578458) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326247) (lf 1044917586317459468) (lf 3326247) (lf 3326247))) (node (node (lf 15101075601) (lf 9150593950447406153752) (lf 15101075601) (lf 15101075601)) (node (lf 8338874188302428700867) (lf 12885770304) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 1103486374122078256) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 891794095985967124) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726516) (lf 7674737337554715590692) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 864793387331960884) (lf 130303739125925) (lf 130303739125925)) (node (lf 99739700883462732043010058) (lf 1117015860944126048) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811059) (lf 5460866824533992112136) (lf 811059) (lf 811059))) (node (node (lf 1450129) (lf 1117004867103031372) (lf 1044943977012838448) (lf 1450129)) (node (lf 837769598262853778) (lf 7822320307239519846454) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573325) (lf 137998105247756) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227907) (lf 8191147077034557440008) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 954846689523826712) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 8412697184591615311930) (lf 106115691405495) (lf 106115691405495)) (node (lf 6107586635) (lf 134702523777060) (lf 6107586635) (lf 6107586635)) (node (lf 3375413) (lf 828755799320117260) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 7527091331768779194412) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 123158724870216) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130534360165761072) (lf 130307497435301) (lf 130307497435301)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3391859) (lf 1044928582104989718) (lf 286725)) (node (lf 6778363941) (lf 100067101294636) (lf 6778363941) (lf 6778363941)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 138001998348358) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900799099506311300) (lf 1105972) (lf 8781587017975575740452) (lf 900799099506311300)) (node (lf 103915728511117) (lf 1035930175722176564) (lf 103915728511117) (lf 103915728511117)) (node (lf 120410282221763) (lf 15301689444) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007267) (lf 7231754255613330292744) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 1008922873824018516) (lf 999895880608448560) (lf 1812111379)) (node (lf 169328347742228) (lf 7822338321638029361206) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 1130488178797658132) (lf 123709085524113) (lf 123709085524113)) (node (lf 3350935) (lf 101164197281800) (lf 3350935) (lf 3350935))) (node (node (lf 14698373275) (lf 10200973336) (lf 14698373275) (lf 14698373275)) (node (lf 105015911309487) (lf 1008908578226700346) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245001371) (lf 1130512369127571492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 7453277316283856453644) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 774702708119928856) (lf 1071939182068957206) (lf 1204359)) (node (lf 127005338427555) (lf 105564659515436) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736546106405347334) (lf 9150593979034708475980) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 1130525565012131902) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270128132100) (lf 918836583665713163) (lf 999900283486847014) (lf 9887797121270128132100)) (node (lf 4228243499) (lf 13422362676) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 1130494775062216712) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 6272568599774962565128) (lf 2007253) (lf 2007253))) (node (node (lf 10182981044251920580612) (lf 119853881704459) (lf 936859785516154954) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 8486484158687564480566) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 134705744871444) (lf 1728659) (lf 1728659)) (node (lf 3162383) (lf 7674755336560062316552) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 8486367048604578218008) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 109964048269376) (lf 12953575609) (lf 12953575609)) (node (lf 1576312102422429726) (lf 1130511269750145062) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227973) (lf 6493929535256949604372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 819749699509993516) (lf 7010510435711887654948) (lf 2483134469)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 9150593983432754987092) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 134703462678598) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302673) (lf 918839882200645643) (lf 792726998811541546) (lf 1302673)) (node (lf 1450033) (lf 1026940568519524404) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1130517864806744072) (lf 5436465227) (lf 5436465227)) (node (lf 141303956300009) (lf 7010501413119470108680) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 100615582834835) (lf 15301640203) (lf 7674755369545411149892) (lf 100615582834835)) (node (lf 136351858475160) (lf 136351656640566) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967005335) (lf 1130517865746268182) (lf 14967005335) (lf 14967005335)) (node (lf 3162395) (lf 7231790286609372577804) (lf 3162395) (lf 3162395))) (node (node (lf 1843359) (lf 8265096191712208519192) (lf 1843359) (lf 1843359)) (node (lf 5570601027) (lf 981890278997311552) (lf 5570601027) (lf 5570601027)) (node (lf 140752589668560) (lf 1130512369530224682) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342673) (lf 1044928581970771988) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 11543863340) (lf 7305703376888051138596) (lf 73735)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747652) (lf 1035947768177016922) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407076245678) (lf 134705745363024) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 101166881636400) (lf 5435957261)) (node (lf 105564995944592) (lf 7822257256844736544822) (lf 105564995944592) (lf 105564995944592)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7231889363602151653384) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462601) (lf 7527046284777389129752) (lf 999913472794493008) (lf 101715094462601)) (node (lf 12685107373) (lf 8412634134196832010298) (lf 12685107373) (lf 12685107373)) (node (lf 48933972287513) (lf 1130517866014703642) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162411) (lf 7305604284502109274124) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 10201415704) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 112163608428616) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 1130512369932877872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 936830092259754004) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 1044931880639922198) (lf 155659)) (node (lf 125905692565667) (lf 8264979109117012951084) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 16443179096) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 837769595577647158) (lf 828759099599880230) (lf 106507)) (node (lf 6936768500368374268044) (lf 954868679756480564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 630578720528236552) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1026937272601968724) (lf 909831590682116158) (lf 10403094675)) (node (lf 65425170161703) (lf 8486421108292781178934) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008921229322190992) (lf 1130494775867523092) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3383707) (lf 7674701293364533772296) (lf 3383707) (lf 3383707))) (node (node (lf 1269909) (lf 9150404799263056248856) (lf 1269909) (lf 1269909)) (node (lf 864796144299327646) (lf 1035930175990972474) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1126021967331803290) (lf 134701180977188) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3473723) (lf 909828289194442764) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 954846692946640920) (lf 828753601236353050) (lf 1335435)) (node (lf 1035923583015338118) (lf 8265042159511796252716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893181639) (lf 126457528238156) (lf 13893181639) (lf 13893181639)) (node (lf 9076843046387410583718) (lf 1130512371275055172) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758472325) (lf 981886982408585274) (lf 882796792335859750) (lf 13758472325)) (node (lf 7449600047) (lf 1026932871938015284) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1130500272620437512) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 7305586267904576503816) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 14630838362) (lf 127557308973136) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 8412724203990356328502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933445) (lf 1103472078725873686) (lf 5704933445) (lf 5704933445)) (node (lf 3293455) (lf 8781587002582412951560) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 8265042148516679974936) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 8486421113790339317824) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 1103496269055787046) (lf 15101321375) (lf 15101321375)) (node (lf 3227975) (lf 1044917586854330388) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630814725) (lf 900814492802809900) (lf 1044926384021225508) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8412697176895033917484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852041) (lf 125358553464916) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 134705745281094) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433739) (lf 1008911878707740736) (lf 101166478983210) (lf 1433739)) (node (lf 3288702993) (lf 1026943867054456884) (lf 3288702993) (lf 3288702993)) (node (lf 5302214727) (lf 1130525561388253192) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302812360888) (lf 7674584199774221926408) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282224791) (lf 15435874315) (lf 999906875724726340) (lf 12282224791)) (node (lf 34638576050203) (lf 8043645209526441345082) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716375) (lf 138004279771158) (lf 16577716375) (lf 16577716375)) (node (lf 3293467) (lf 666609716570521612) (lf 3293467) (lf 3293467))) (node (node (lf 1581209) (lf 9150539907251877609496) (lf 1581209) (lf 1581209)) (node (lf 14161584323) (lf 1008911876761583680) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 138000118513706) (lf 6778806339) (lf 6778806339)) (node (lf 3277145) (lf 1044931880505704468) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 112159514787892) (lf 8191147092427720228900) (lf 1122439)) (node (lf 1351106279510458380) (lf 918834384642424884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1044949476249747592) (lf 14630600794) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449747505) (lf 138003608223832) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 981896878281670732) (lf 1044939578966261808) (lf 9731940489)) (node (lf 3557187603) (lf 9150422830154240180278) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297862) (lf 1130500272888872972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018081) (lf 828759097586614280) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416393353) (lf 8412490000317058220056) (lf 12416393353) (lf 12416393353)) (node (lf 1548461) (lf 8265096210403906191418) (lf 1548461) (lf 1548461)) (node (lf 66526963769369) (lf 1130534358689366042) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 828752500785184780) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 954857684640104492) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 8412697192288196706376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474425541) (lf 1130517867491098672) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391851) (lf 127553281654804) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 1071957876451164182) (lf 548899)) (node (lf 1026915284114751620) (lf 7379562415175108132908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 8265123241897275113548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 134706147819630) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 8191147093527231856678) (lf 1155211)) (node (lf 8707709974640019669132) (lf 1035933474257109044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130484879457419272) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 1117009264881107028) (lf 1071961177267748926) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5704933395) (lf 134702523645972) (lf 5704933395) (lf 5704933395)) (node (lf 3260681) (lf 7674728314962298044424) (lf 3260681) (lf 3260681))) (node (node (lf 12684845205) (lf 8043618169236979400728) (lf 12684845205) (lf 12684845205)) (node (lf 1581121) (lf 136351925076026) (lf 1581121) (lf 1581121)) (node (lf 745549) (lf 1130534359360454692) (lf 745549) (lf 745549)) (node (lf 3375425) (lf 7674737324360576057356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 1026904287253135384) (lf 792718202718519322) (lf 1597603)) (node (lf 2617548809) (lf 8265060173910305767468) (lf 2617548809) (lf 2617548809)) (node (lf 15503843527) (lf 8265123246295321624660) (lf 15503843527) (lf 15503843527)) (node (lf 128108608659657) (lf 138001863344196) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253969) (lf 1026922976333217803) (lf 1044943976341749798) (lf 253969)) (node (lf 16040468655) (lf 981901273039798324) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 1130507969201946632) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023655) (lf 6493947543058389352456) (lf 2023655) (lf 2023655))) (node (node (lf 14295408773) (lf 123154631311456) (lf 130857454469230) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704818709) (lf 1103478675795738646) (lf 5704818709) (lf 5704818709)) (node (lf 3227925) (lf 5534689831825006821388) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (node (lf 12953526449) (lf 8265096213702441074752) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 6493992585651732906004) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 7231889378995314442276) (lf 13221568645)) (node (lf 102816082649251) (lf 119858310889516) (lf 102816082649251) (lf 102816082649251)) (node (lf 110514274869385) (lf 136353669906516) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 1130517869235929162) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 12885426187) (lf 1044943976610185258) (lf 1695879)) (node (lf 532529) (lf 1035953265466703924) (lf 532529) (lf 532529)) (node (lf 7449731143) (lf 1130534357481406472) (lf 7449731143) (lf 7449731143)) (node (lf 2056411) (lf 828753600028393480) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 1106026) (lf 8191291226307494019142) (lf 48929945346069)) (node (lf 105015911276699) (lf 8043681238323460374586) (lf 105015911276699) (lf 105015911276699)) (node (lf 135254830104726) (lf 1130496975293464602) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227943) (lf 6051207673089068548108) (lf 3227943) (lf 3227943))) (node (node (lf 1843393) (lf 9150566928849641881624) (lf 1843393) (lf 1843393)) (node (lf 15235342531) (lf 125357211287616) (lf 15235342531) (lf 15235342531)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 1044939577087213588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 125353386082356) (lf 7674701308757696561188) (lf 1122313)) (node (lf 97318390292621) (lf 1026920777309929524) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696717360) (lf 1130534363252768862) (lf 24696717360) (lf 24696717360))) (node (node (lf 1187977) (lf 112157300195339) (lf 7674737344151785357360) (lf 1187977)) (node (lf 12282388627) (lf 8265006136212335362102) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1130512367516958732) (lf 6510223433) (lf 6510223433)) (node (lf 3187075) (lf 7453277314084833198088) (lf 3187075) (lf 3187075))) (node (node (lf 10404224882845061103626) (lf 864774695634239512) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96111964126363120197550110) (lf 9150539925943575281722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12691900403601361141784) (lf 1130496975964553252) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3440941) (lf 1044925282898968588) (lf 3440941) (lf 3440941))) (node (node (lf 12013887651) (lf 1035922479140732972) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 8412724213885960978504) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132933) (lf 134705745100848) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342703) (lf 6493992586751244533782) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 936831191771381782) (lf 1204357)) (node (lf 1368103) (lf 8412580083304722071596) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1130514569895690302) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 1116992772475125814) (lf 891813892429758502) (lf 1155085)) (node (lf 3288719399) (lf 954873077803057204) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 1130488177992351752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 666607517547266056) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 936857586492899398) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 9150539923744552026166) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1130514567077117972) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 7674737322161552801800) (lf 3244301) (lf 3244301))) (node (node (lf 103364428988556) (lf 7379562404179991855128) (lf 103364428988556) (lf 103364428988556)) (node (lf 21475369008) (lf 8265042170506912530496) (lf 21475369008) (lf 21475369008)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 8781559983183671934988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409359877) (lf 1116976279532273688) (lf 1044943975536443418) (lf 1409359877)) (node (lf 162730271342600) (lf 8043735273822407524396) (lf 162730271342600) (lf 162730271342600)) (node (lf 48933166964805) (lf 119860995244116) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 1130534361507938372) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647179) (lf 12483354682) (lf 1071984265803972646) (lf 647179)) (node (lf 12819226791) (lf 116555346772020) (lf 12819226791) (lf 12819226791)) (node (lf 1062963875027697804) (lf 1130512367248523272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 206716307161176) (lf 6125057697579801018376) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256524826167014998022) (lf 15033171979) (lf 1044949475510583358) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 1035927976967716918) (lf 136902151184537) (lf 136902151184537)) (node (lf 134154714497172) (lf 1130507970141470742) (lf 134154714497172) (lf 134154714497172)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 8486421091800106762264) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 9150539929242110165056) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 1103478677137915946) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293515) (lf 828753600833699860) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 1044928583044513828) (lf 13221666949)) (node (lf 837764100167843978) (lf 123156845821996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107132035269) (lf 123159932829786) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960527) (lf 1130534361910591562) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842271574581133446) (lf 1008916277022687304) (lf 882806693846089776) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 15435874356) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966989007) (lf 1130488178260787212) (lf 14966989007) (lf 14966989007)) (node (lf 2056381) (lf 747672310840082440) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 16643981323) (lf 1044957172628963398) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 109963645616186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287332425) (lf 1130507970409906202) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408169) (lf 6051225687487578062860) (lf 3408169) (lf 3408169))) (node (node (lf 1008911880251703440) (lf 123155503644696) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1613893) (lf 136352327729216) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391845) (lf 8191246162823429537812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370117) (lf 9060565044) (lf 8781541981979301953572) (lf 110511187370117)) (node (lf 130303739125901) (lf 900822184887795764) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291179273090748661770) (lf 15033253984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 679987) (lf 6051162634893771505672) (lf 679987) (lf 679987))) (node (node (lf 1712273) (lf 13690830855) (lf 909823887658270768) (lf 1712273)) (node (lf 169328347856932) (lf 8265042165009354391606) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085573321) (lf 1130525561656688652) (lf 123709085573321) (lf 123709085573321)) (node (lf 3252619) (lf 1044931879700398088) (lf 3252619) (lf 3252619))) (node (node (lf 12550660251) (lf 981868287690702872) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405487) (lf 8486484160886587736122) (lf 106115691405487) (lf 106115691405487)) (node (lf 6107586587) (lf 138001058660388) (lf 6107586587) (lf 6107586587)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797))) (node (node (lf 3557072931) (lf 7822239236948668891180) (lf 3557072931) (lf 3557072931)) (node (lf 117111747322053) (lf 125357748158536) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074085041039229124) (lf 134702926594110) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457393) (lf 7674593214670058078230) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p40468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c085806901ca099c154809325524ab406f84c525454ab607f92ab8cde3832954c09d10be192c704527d80e6357490a801f0066073c0e98083042649f2953d27f1bb54a0e04e84db01bd49fe15f9252a4f70afc039927f03d24a0c0d9927aa54b4a740605295a52a0302950c8090e814a763a088090e554a5639691cf027949ee15f80f124fe07a402c809724f601cc30686d9072a037c184832903224a4c117929d1aba376c70a82a3098a07a4039861d252a34f4034810b254203a4951c0c10e561bfc3a08144a5431a5c346929f09be157294fc66f198d4a7669e81a31ab94a6e3378d46a53319bc6b352978346069c6a55295a4e2021a949c0910126355a948c0ed01d2331a93fc1b324fd4a3e6ac81a31a714a366ab81a31a694a2e40c873ca4ff0afc36c8395063a49fc028927ca4a301a4928528982a6020a943c0c1245748ac3885285857e01cc941c31d04594a063f9874ca4ff0afc03986d907220e5418e80f1039e020c93ecd7f1bb608ec659527b8db207c413052798db20e9493bc31d071929a60b385588c1b183492a8dfc8c1b29a430686df0dba0b1c14882bb24a63862534c1b314d149ce0d1813ca4db0afc1994a69a4da18341418dfd24e6335c36c8a6907220afc93ac2391b7949ce936805923763862938c63704311d4e40c8752a4df01bc041526d8c1a49ae92a9266a4d3206c3a452678dbe1b7436c82950532026c15d9262a4cb0a64931c1eb04c1498640c87aaa4bf132403681a724bb0304395925b8dfe49663d78420a4af1d2440d8728a4ab06cc36c82b507560e42306c60d1c31489634c868d00e201cc19992248c1b1834929c6d903660e9c1c852518216493e060924d8e56492e37f8741027d49260dc9214a48b04340a8460da472375c30682b51bfa09946cb82671a060afc6de80592489491e3a187f30eb149168dd823919ad490e39e88190e21490640d87348c1b490c70c83a51bfa06cc30686d9042a365c11a8dbd24820c741ca524383661b641c892418c1a0afc15a8dbd1bfa08d410a8d96a47f021491ec45b0aa548ee40f8804a4731b6410ec09b043948de2558490a38702748e147058e0a1d6a91ad1dd0ab948ce0b7805101051fbe40e87eea45b1b6436b922c843b0aec12e4215842a008410e52318db20c7c917c3a7071948b608a818ca457206439352298dae135426892279caa477472f52258db2034c06a8394a4471a5c8d2521f80e60afc90dc1e90459183630686d9071a29a61d38e18811301bc04447ff80e60afc0f4822e8e171c2c3ff460d9cf6486c3068a690db61a3434292010da218d418f921f142e0b5c6fe82b52355487e73a921f1cda110c2248e551c7e01d41e59212a43f39d436e86950d0a487c72a8075233a484c3029221804600dc109521f888e10fc66b8e3f243b015c8cd521b8c1a29b2534c6d7242e29a431d8a492423165452a4a698dba1b6c36b86950d1a1a142ff86cd08020fdc5348a5510c628ec24984771cbd1836908860ca42f1a5c3429216a43303dc0415217880a14f290ac6d90dae1c3e04c818c8c1b39ec34b868d14d64854519863714ce174c35586c110161c3c3f3860d083e156290ace750ae215944ba91f51495484e34b868d087213a42ab5211863e38621c7c6970d1a15621c6c38f01b20e32907c6a707fe14f2906c3530f121c3c40586c0a3e747cc3c4520b8d4e1b42904c1f303ea1a8240ac6a30c721b32386c70d1029481e0a58332a3db47b43c45205901a480e40e877e8e13203c384879b0731480635a86a30de20cec36851ffa38e00e23cbc70f0f2d47f62cc8a42a3f71c3c3cb839a862b0e6c18a91f98f2e1e1e40f8786a3ef088485c51f58d4e146c099853ea3e7207c3be51f185d60c028f7c05d042d47b640f880aa3d71b641ae835f05f2096a3c0c8110f0147a601980350bbd479e34a868723111f6e15c825a8a27203c40887da8a1314240658512a3cb007c01a8414a3c707b40f591daa3c30d748ed809b03d60aec12d51df80de03e404151a787a6469a8eec09d09c60f4c24a46d58dde1b521b0c6d906ce0d828edc6d906c1476635986d2a3af0dac37651d588863c928e9c06f01ee05a404240018012001400084c90886108409f91d18f62473e3f98742a39b01d427191cb8872186630886190d41472606880d70071471e0f681ef0d41155635b855500ea138c21c51c5813a333c8e1c4e50929470635986cca37f13b406f51bd8d1e1a6c2ab51bb81ee01bc8dcc16f010546de2bc9199234146d60378465010d46ce2e091b189be14425cac6d9172946be0378463010d46b607e82e2a35703f41db82e4a3530adc33551a7813a138c24651a58d1a155a2adc55b0d2215528d1c5c50dd946866618583199d467e2ab85550d6e46728c9c09d079a464a8cec4dd00ea114c1e58438a32313748c8519b80de03ec2308086a33306d42e084df0b69465e03784dd08b610e28cac06f01f611840425193894e136c246519188b614428c7c6ad0ade1b0a8c6c6570d2e1a248c5c36f0dd946261b686eca30f0af412e518583e209628c1c6c10bca460640687df903a1f7a8bfc6570dd9141e27f850701bd45f634d86910c5e18a4160822ca2f71ab436151798a3e148401c51778d8619ec17f517585a619da8b9c2f106e60d428b8c2d304d945be27984f7184d) (q (ReplayFast.packedGroup 6 0x357419f8b45172a1e24178831115c24d046474b5d96ba34b44f38b931c37327c037805324312e4e0ac8d6896bb01c408681b102a11f2e15b93208e1b1c343e54a898566486a3c4c789245e4d0c6af8e0116ba0d041db8a8896bb1b6409d91a51a361a1434b8e250a7e2dd429a8e1b16ba07445c34b5d8d0a1a3436d86d90d2e15842af8b9316ba1b3422a8558a34b1a5c087921503764692544c6d915121b7c36e8ddf241a06446c08299040a284a917c6d9071a4d4c0dc8395057e0ad4917934d1b42376c11a8d7ea45f1b649175353874e35729a8c6d9074a0e329a7c1c10aad1e263c48b44a69b3574919d25524920644019801f24ce084a906c0990dbe1b5c36e86d9058e06bc0c681910066009c00f81cf03a6084c0418295196e098411c82b91b452f769198d9c94f31164286478985e21e2464786ad24191e261788a7917ba1b641a98789103e1df49a68e011aba06e41ca82bf056a2b846d08ddb046a0bfa9a6c6850d2e0cfc57089e706020484091934b8a7e315253cca7923f70bc48fd4a7994f24d2617691fb86a647ec3c4534782b2055c64b480f9022203a9a2c72f01814d0e6af922d1a7d4d069728300a67f34f499ed22d1ab94cee1768300a6630e5c9988b94a66f1b6499b5339a3324a6299bd33116a54cd66aa8d5f0d321a3436c8d2d066e0c349988aeca6670e946ae5331968a0dcc5ee47978f2e1e22997c62b0c5e13ac334532d85da0bfa995ce1f09a638b2993c0990db24c9a994c1b907294c9e12f825d0066036490a522d836e48b2992c03d007e33d40ca8d1aa6470b0c990c4e10cd11cd639a881b0e254c366ab864b1ac902fe163930d19e6183405f8da1046a08e46bf8cb31c2a03dc8da92aaa63f03dc0b18082a61b02fc34c868d0db20b0c0d98395263e0ccc6d08235047235fc659805502c64c328d0d1a1193d4c7e36c82c303660e5419486650d1a1a5c312931d8aba4c6e2768668a633138406f530f853a0a7c6cc40bf858e02fc9879232a5eb135426892f4a62f1b640de831f07294c5611d8d72a6270b0c3345311821e492205fc0bf261f0b0c929530d80de020c0658668a5db01c40de92eca617036c3345231898a19a205fc0bf034248c40379301242a007c96f5301a58e46ea976c31f02a14b7e0b79218a46329ac05f860d247248c492980cf01ba4b7c11c8caaa5bf192c11c81a10dae326c66181a3092a327c01a9214817f0b1c96f80bea5c704f408581051a0d1d9e40c8766a5bf1b6450a823525be281c1c682f1067e29b44fd86ad25cd4b7e19c92b385ae289a6bbcd7725be33aa948c6970ab146de07780828df719bc72b46f78dae37248ee8dc6817f48cc306930124620a8c36c86d724a60e9c06780dd05760e3418480bf0df6499c059819109221bdc95980e9252232ac64f91b70c960b545e352b3a5264b8a37bd2931aca350c661810b01d24a8a05fc6d7017202fc26684d309b2135c95992ed0dee1c6c37f92ef9cae466472d46ff8dae12449748497007a028a37dc6d9074e0e34184925305760374067806b05461b5c37d8473092a4bbc01a92492526030439586ff0eae08e465592b3251b079c30582228df71bec11c8cc2a4fb20243ab46fb8db20e9c1c6830924a60aec918806b0546025437d819124fa192c94692e38472326c64f810b25454a3636b80e92522327c8db82cf14a549f669a927d25c64a3237dc09500d60a8c98280c10e521cac37d86ff0ed21d049858d3524fa4a340c79308a617025415181e70c9608e4125826719254c2669a8d1119564c1e0aa813ca60b03a40728c92a60708d411c8ca29aef09ac1338d76a60301bc0d980f701064b1c00f9214a5ff059c041471590121c52976c06b05461c9c06084d309ae08e4959c6d71986477465f5233a46233cc95992330c1a1b5c69992ed035636dc8cc92fd8cde36c2959c6d9011a02440498d551b3206e4959523381c203a4653806f24654bb66798d3325da183497b82a30db20e9c1c6830925454bee034813ea5f3192c6d652f78dae134c26b92f59b5a47746d552a380d24a8a919c0e901ca329c9198ce6a5db040c08592eca5e703b406052f1903e1e22977c0e901ca4a4491b8c92a5db49246aa52eb81b60e52974c6d7013a47742488cf709563912973c2ff25cb4814360528d812a4a3495152e3a472038407680e901ca372c6558ceb03660e9c037816f00a2021404b80b525c314040ef52df84ca338a8e9c05323a51dfe3bf82fea5bb1b6434c868d0366494c1998394a5b736b43058e40a5b3206c38e52d78dae35546b2860b23ba358a96ace450a9a3992969ccf70a9a33fa91dc5e50d0248ec3ee52d18cba31ba967c755259b206c3b452cb8e4e206438d52c98db22e42963c6df00a2014c0cf523789b648da962c4d309ae3902383c7b501821c1c39852c38dfe4b0639580c0a57f0304211872b257b20243d752bb8eb61f5c3d952b980d601b46d552b78c164ad291bc0970dae48da95ac3c908514ace90a82bb256300cc13052ad8db20c24956838ca55f075c2da52ad874e376a954c6d709a6135c93fcdeb23ba379a916c099245949ee8ee8e4c99e749ec933923924fe33cc6e152a78e8204f293ec103021649246ab4cf3a54e183493d927f24ce0afc36c81b307220e54184832924fa33ca8dac055236949f669e807324fa) (ReplayFast.packedGroup 6 0xf34261809f28660a6c16193d524be4fe2a19d42b281d50c613280bea81f4f842c18e1f0586494c70453e18b061b5c36c834f281e00a4012802b01aa035c13093e0a62f4c5c708542fa4aa37d2a16c6d9069e374404d922b057a36461308db703d608dc6c8542b89ce19a2a11ce1f0586508aa14c0f101bd508e98b8e08a81f160c36c834f281e4fdc04d922b057a09840f594252845509e07a8298a84b1b6404d82bd04c200dc36b84e70929508ea0a8daca81f0d3c2c181750122488c03386d709aa506427880ff09c2507c6e4940f013a1244071803d01be125c051829b26fd50662c192230dae1b74a10809d09ce124424a803707820f34261941901e2506c06f82bd1b95508636c8dc9013648ac15e9416a83f1384a0ec2bd0cd1506e048925f81d6111492f54198db20a6c15080df04c203cc6e0541784c236b40f59415846e3622a09ccff246e3992a08cd03246e39b29eace271c4633d42c193d4a81f37446758dcb0b0648dc6e4540d869e05f2a05cd3f1a86502623d8482a80f49e46e147318e620302a02cd4b0b06350aa01ce770b06489aa00cd5109a6350a9fdd3751b8e4e9c9fd53ffa7fe0a9c1548e1d274e38b29ffd3751b8a371c9d393a2a7fb202437e53fb8dee134c6eb53f5a7464fd2913c6d7244d4fe636b8e1d1c4e47742c18e1ea7ef1bdc2c18dd0a7eb37141548e2ca7e7125c24853f182aa04fa9f7c0c701b20b821bbc23305ba0c241cb8376a7db342c9f5d30d1add120e3258482a7470a9c9d153e98b3e4f9e20f93e58d1a1a5c2ae53e3861208b29f0c4951b914f7e93c8e1088f70a9c1a78015002e05f423d824ea7bb1c1c213520d87820f349068420a7b7477472d53d98b022e02953c809254d4b169628e55099e397a9ebc72701814f5691b8e1ea7a74ea41508dc4a7a337e430a8de6a79f1b5c26884d51c3e4f368ee8e1ca7974f2c15682af1b454f2e6de82ab1c5949ee93d8e5aa793160c2d353c78dae37242c18c6aa787192c9e153c58c962e02911c1b1036a488a9e1c483278300540bc53bf8c963712403c81d100e1a029dec1e7069e098c12453bb836a35aa9cec6d70db24e741b98b82a7731b5c5e5465f8cbe2ca29dbc34f06ed4ed606d80d90cd14ece12e82632761492e0bb924b0e954ec601e80a0a75f182433653ad9bae4dcc6cb53ab8142339a91ac6d70d1a1a5c0498095246a37229d4c2a7053a377a9d3c6250cd94e9601e803f19ce065468752f58dae4bd29d1c2af1bad4e861cb82e4a73f036c06c86170cd948a626c9228a73b1b5c596539b818e036417253999bbe0c3469c5397a5421d2a9cad33116a54e4e397824927231f5c3b752638db235ec6e0809b24c54e369c68d6ea6e707ac9b9538f81ba14429c6c34f1bad1e9e40487a6a71707ac14a5389856236629c3c10d25d94e163ca87b4a707025c36c827704b94e0615b8668a6ff4b2c060537d80b209ec9bdc1eb04254de61a792578182495c0bb53779b820d3c6ef52778db249da9bac09b24554dce36c809b04ea097a9b8c1e925094dbe0b5834aa6d7019c071936aa6db055468c536b814201f49b4c7150e3d4d8e1a78248a66b03f499a536180e62a229acc2b507214cd691686990d1a49549ab83369ae7024c1244d31847a1d8c4094d0b9a0e0c44685922d01321b7c34c868d0dba0644935936106611dfe40e877e9a17341c916933526c634c499383110d321a340c8818f1a1605546bf89e7039e07346b9833714d635dc9ac8d7a9ae7495418e8d7b047235ca9b1cd0706224d8c109922d0d321a3401981e924920cda9b3c15b02b234129b2c2cd073d4d8e04c86d70db2007c0d7818ca6c30cdc915829526bf03f49aec3b726ad4d6615982dca66b341c04c81fd035e48540c8803326662b841028a6aa6671b7c36e86d905320a5c971c2b104c148ae36c922a9c371e7c36287a1102d1e2e40e878a9ad3031c1724d07a66a4b8c6838e1b266a4ccc6ac8311047235746aa83211a5a35a40ac89e6a66b4b8c683816b1ab94cce9718d07266601bc02980f902d2020a999cc9f266a4ccc99a83110d321a349ac83b706610c169028304a6b34cd418886990d1a4d649adc3b7065d4d6618883211ab94d5607e82e4a6a71f1c9a7c7950e494cd699a868d0db21a5c15a8391037a4d3a99acd6d25c6341c18886850d321a3434b8d5f01fa4d5c1978d55266a08dc155810d02c2354c02e81390a7a17ec10a821904c60a0c13a81e119be355c94980e3007a092c05087238ede1f5c391533781e60a0c16e52e386220c24090933702a6357419c816502de34b464f8d6900d200fc9a98d5f266a06a4971873d10321c449aa8d5901fa4d5e15982e4a6ab03a46b6807d089e111c2268d671ac6358430e919ca6a70c7492a921aa69b49546ac534b901e1e6a99bd34b266e327a9a5c9e702b635a299bc121245f01bc36f819f258e46da915c1f10572098290dcd550472356290cc059033d48362208d60a34b16d4274855892af0acc11647898f061d8e400876286232d14188878912ae4cc499b86df0dba4694683922d035e48540c88d050066336c1868d191a1e0edc11682b91a2a344414a826714d5469618886850d2e4d2c3c49331266e073c4f3812315c12e4e34686970aa52d76060922b00f90c46188922d23490c463c49331266e2d740ae8d2d0242))) (q (ReplayFast.packedGroup 6 0x13142da83710b3e1b5c34c868d0db2525c2a6833726622d4c0ed9199133652540ac8e62a92f1b5ca3a54858dae133c2649484a917369c15381a50af6024403380c10e5620243a0948b0b0239042a68d43021604fc0ac8e58a923019ca48810b027e056473a5493a926198aa4ad2d51a8d524e11c93d0a92339542a68d50a7bf069404893dea91f13a42768e54a917369c1538091034a019c060872b10121ebc394881b069e1604a46948b084152362238e58a9171d24048801502ed522606580dd05c1521e96d92c8a8ff13b4a33547d80ce51dc2108429088e18243368e74a8ef137c2768e6ca8d7019ca3e4da7834a15ec04886d70db251ac239809d23ba139424a80371b4e51cc915942504c20ac4a3f9477244d51fe26b93a0a8e71b5c23986f7099246646e54da78dae139404e8495079a0f0401b91dd06e2019c36c94732456509413093cb0562030439588090f5e4e84a3b8067084210a4220860b1b4d51ce36b84e5013a12541e0847300ce1bdca3f87af10121cac060829b28564e8aa35c57b0dae51aca3984cd09a652168cc8e56a8e751ac15781a50af6024403380c10e5620243d7874128e64dd46e494812907371c2a68d35021604fc0ac8dcea9034dd41e4947f80ce10842238dcea8fb11142105473a8d60abc04881a500ce030439588090e8215ec95b8ce328e651ec2c08e410a9a4f7c6a1547b80ce36ac2a68d33021604fc0ac8db4a8f3019c9cc8df31a7205640a154779bce1b5c3379475a3323912a39c2af034a5064a2cc09100ce030439588090f5e0f24a1d9459084151c604d86d904c207ac98a5459888e36d2a1dc3c900ce030439588090f5e5162671c09b0db20ac49b9938304ba098c67153b189d24eae07e80de99c7024403380c10e4e206438d8ce3008208dc9d54ce38e4e206438d80912762338a95bc2af0122069403380c10e5620243d78dc91b324adc6e3854d28754ade03392b6a8d715eca3286d71cbe51ac263946fa33239b2a35cdd7013648ac6de837127960694048806701821cac40487af28d639542a693df1aa151ae1e4946b28db111c73a546b80ce1082a34cdd7013648ac6de823727595196276946528cf0b04334546589da504ca0e9438a8c7133c2648dc9283e395aa30c2a105563672a2dc4ed034a02442a6941d1b3250ee9ef8d34a82713b49c053df8216495e18692a28af7495c2bd945b28c20de4713837ba7be50eca32437986f602440d2834f06f10dee07180eb28250de673b82a90dae477472684d7013a019c060872710321c6c1bc8df50cde399491b84db27e633fa1bcc6d723ba518c73b8e4d09ae0aa403380c10e5620243d7946700e61cb43f9879324460acca078e6506f250bc304823306120dea1bcc2b3013a1b5c1e0849501960de2a33ce771c9a135c0338db70c16109aa30c57b28b6374404e922b1b6e5184a32c2391be9518e36b91dd1c9a11042228e3923263992a30c09d05623642a2fc63328bb182c5c7538385624e0aa2dc57b0b02396a9efcdb727be33caa1dd2230db20ad4a1d8390a8b3182c21453f384ce4fcaa2bc65d28594fce9f9944697bb2f746d054559c3a0e441d28e06a8a7488c36c94499b4651241c8545186120e52a07c09d0dae503aa27c3cd289b03cc261540f89b60404a078494a8970e54194855ca8930e946d04e2d8c1a38b29d0cdbd047237f21bcd37527464e841bc5447807a02929eac0e927a9511626e8b92a887032c17254418cde37aa9e7c6d9279d4c5e11c8e09074a37aa92bd257262e5104a155317a4ae51049909257262e510615b82c1287f37d4a1ac2391b6d4c5e98b8668a837131c03383c9283550be033941b888a108a98bd2571cb6399406884eb1c9a50d47138d911ba2506c98b9296a837111492b8e5b0792131c033942f283550ee1d28e10a85f396c26380eb0122019c3d788090e56030414e942ea86b495c2758e4d088a0f2406884c701d6024403381a51b22374415380c10e5620243d7941b88464b0e30486649b231b649158d90a4af506c92b82c1056e0a6c06e80cf0b06069c04886d7286a47742489237094e12541e0943d0cc61824a13806709aa4b0ca1d543d81d2038c677543b80ce1ebc21184411b4e08e46f154399b8250de11c8d98a86b0b0415b9418a837495c16082b70536037406785830dae50648ee84950782506ca19cdb1047237baa0dd41b284f36aca11c2391bcd50666f593e1847236b292bc66924ae160c346869709d6139ca11855ca7ab49546f55257a642495a92fc6d9013609840149426a4af50ac9ea82a72832160c0d3925f0122019ca028e57021603ac2659256a7ab160c36b93d527c20274273802b092950669909418a84f1b7c36e86d90136097413080df03d6509aa0cc07124be4f84153942b0b06069c04880671cae03ac26580c10e5620243d794190cda1824a198e410c2a3972a19c4cb285b019c2228426a83302442c18e5701d6069c03384cb01821cac40487af0e52206c3a484eb1c8211140bb9417802a10829f0c58327aa5094a0c86f6a7ab1b646e493cf813648aca0b525fa4be4f3c161942d1c4d4f3ea168e2724a6384292fc1750122019c9f0925f09e250cc14d82b705860af49ea8dc5279e377c071803d04ce4dfc050540f8056037a92fd3e101221b5c36e940f013a139c24884950782) (q (ReplayFast.packedGroup 6 0x24403381a50dfe4f2c060872b10121ebc394881b0e92069422284c9049a024403393c108411bfe27381a501ba034422284c90122019c36c857b01820a9c15594211b320f249c1825d0842339c13187b5093a4d3ca23457b80ce1ca4395881b10121d243d78421091706941268091002a0f240be834f284109362bd86ff049a03a4075925b24aa5262126c57b049a4ab424582bf263633ca126c24d0dae15eca1992ad849a15ec37f946a92b74c4c716448b8af61bfc92d824d849a1bfc4ad94671c5a13342458cf31bbe0a8ca03448b92b60acc92a86ff049a122c4ad94671c5a13349ff940692b7122c2bd86ff12b638b4266941124aa338ca2a854d0cde02440b9928f1a72042c95692a2a8234f2ca03c48b0af61bfc0488067259338742a68d3f1c4a042c0d18159249d256e126938126261bfca4f448b8af6093437f895b09164b24a338cf324b54b26245895b049a1bfc2bd809100ce1b5ca038e2d09ae36d467187af10121cac060817523321a3420f86950c6636c430592c8a4b71b5c92d54078916093437f857b0dae19a4161925ba332388a245c95b049a1bfc2459467282238b2245c4450992256c36b857b244609342da85b70dfe024403394a11c5a338ca0381750182496c24554078d1a107c34a8633280d528633482c3293f368ca4dc2391bbd256e2bd86ff12b651aaa28c329072949e69ba868d0db21a5c6e28395065215624add279244609346d386ff28a21bfc033824d0af61b5c91185b50b6e49e415984450cd238b426480910db20f2421087ab0f5e206440487c10e5613e424e847712b603040ba88bb01fa52724add375055233ac4ad948781e6527293cc6ff0af649e4a35c6d7233249547114db589ae107c0338db507820f24a2c92db291a109aa2cc6d728a7027424a5225a44a037a6dac4d700ce108421484470c1636d293cc6ff049a4e0471692790c1649546d1527980ce09342bd86d7244616d42db86ff083e4e04716844528a6122c26b868d0d2a18cc04892792591122e26b841f0dae1c9c395881910121f043d784f90842109c24b83c109164b6aa29c4450dfe09349c08e2d09ae1b5c2bd92230b6a16dc0488067079210843d587af103220243e0872b09f211dc5ca927982ea030414d82ad28a5093637f857b09d213b4716824d1cc649e4a2ac66f1bcd49e691180dd0db21bfc2bd84e928aa093637f857b09da137c1268e2324f237bc6799449847236c293cd22301ba1b6437f857b09be09347118391074a3832126c6ff0af613b4716824d24f2504667992e98cde377a93cc57b09da0934974525b8e5620243d78b5b888a019ca11424d8dfe15ec2729411049a387c93c8e08849b5124a0886ff0af613b47168b5b0552111426280cb01ba035c04880670792192c126822f03c2093c92d876a849b1824a0d87ad05c2206c1318769049951262bd84e50dfe5124a28d2551c3d512626280910dfe15ec2768e2d16b60aa403381752883030439588090f5e1114a11c3c90841504637f857b16b6139406e92230db25044a118e1f07220e9470454238af613b434684e90d2a18cc37f8e2d01ba488c36c864b171e182ca2454118dfe15ec2768e2d16b60aa427284c501ba024491180670db205d4060872b10121ebc3ab945303ce182ca0d822328a2387a5adc57b09da1bfc5ad941126ea33cc6e254118af613b45ad92e98dfe38b427284e9098a1a54346863325d205d4a03d2c90c1619bc6ce52e999c65164a204ce385460ab46ce4b5b8dfe2d6c9ba94071b892d6e37f857b09da38b427284e909be1a54346863316b6521c67192e9270649546e252e98dfe495467a4ce38dba027c24e84bf0db22daa5adc6ff098a037404892230db205d49748b5b19c64e0c6e28391074a370a671c6ff0af613b471684c519d6338c67352e98dfe15ec2768e2d09ca13146e48dad19c70ab46714b5b807a0f2424e80a30e3e20243d7946a8dff15ec91186d70dfe038407480e301d65264a45834f2936025c5ad8e63293a4ba48cc8e6306e2167c34c868d0db2395c96a94951b620cdc186938115da192c7364e6389be13a47224b5b8af61bfc07180eb2936025c074949929160d3c070922300ee1b5c34a868d0db2107ca11949d2702398ca088633246e12446d884af0c1638dc2348b5aa93b01cc15980dea84715ec2729422a9371b5c8cc8cfa9cc71b5c9c091991cae39b43258e62a9331b5c8cc8deea9171b5c8cc945f99f64e0c6e5544d9bae4e0c68154238dfe03ac2bd84df0b02395a731c41f0d2a1a3436c945f1b611bfe2bd86d71cc611cc8ee84e50dfe5134a11949728eb1334a339226a8471b5c2bd84e523ba36aca3a9381284551d636b91dd08e6489c2669474a89b1bfc2bd8e6309ca135c264944d28ce521636b84e5270250ce8cc9432a89b1b5ca37857aa497112c27c4da7813a1b5c24a83cd0056124436e82b3281e513406f46ff9cc6027436b857b09ca12541e691dd244616d424884970782369c1538091034a019c060872710321f0439588090f5e492c38d85b70dfe392422784f8a497019c2108e37888e110471b4e639b4e0d3c0d2857b0122019ca4594851cc639042a68d431cb2042c0ac924a8e971d04404874b02ed4e9e16093a69cc715ec6d3948b290a1b5c262834f09a6131c23c8e6328ce51ba731c6d72446) (ReplayFast.packedGroup 6 0xdde32f93750dfe4fd4126809100ce03049ae872910361eec1bb8e271c5a139470f83c929490dde32f93750dfe4fd4048806701821cb43f987930e5620243d7872910361da43a4935d01960acc039824d27660d3c0be8015002650bc124860904c60dda9d9d3751ba213949c4c72b10121ebc9ba94811b91398e7318e00a6bb024403392ad81821cb43f987d52765398e1598073064208cc30484268dff197c9ba824d0122019c27684eb16b61bfc70e8dc71c5f0d3c15380c10e52206c3a4817a96b706940d38e268dff02440338b5b01821bfc71782a71c0138be32f93750dfe370a5adc6ff09ce11142bd8e008dff032c9ae865e89171cac40487af0e52206c3a4941b285e122c70f465fa4aa093436b865f0dfe13149c0932b1c5e4f3237fc6ff0cbe2d6c92d8e2696b71bfc32f8e2302020934048922300ce1b5c0d38b5b27024f2c71680c10e52206c3a487bb1c5e387403a91dd1c3e38dc06f82b12786371271bc6d701364efc4944e2f9c5a501c6d14b5b8dfe197c7118da3049a1b5c34a868d09ba138470e8633259238b232fc6ff049a1b5c34c868d16b6131471793811c6e525c8ee854d066e500473192f7061a197a731c6d728dd38de36b84c5244616d412681730db2107c26b92c51cda0274248940f232614041588e37271a2d5a717c6d71c5e48a473b84d709a64f6ca534e2f898a4e025adc1a50dfe02440338b5b1c5e4e049e580c10e5620243d787411cc636d4a3d8b5b0dfe38bc0d2809100ce4e049e580c10e5620243d787411cc636d436b859f27be4664a4a4e6380ce5244a3692ac9c5f093436b86950d1a137c27484ed28ee398c9ee8db096b71bfc12692230dae1b645ad8e2f1b6204045c1892f1266037c1a793889c5f069404880670dfe2d6c9c093cb01821cb43f987d5049a1b5c36c8e2f279e502e1a78b82a79f01d491193cf1cca37440808e48a79f06949d9c24d0b4d38be12686d70d2a1a3431994a7259250825adc1a50dfe093404880670dae1b6406880dd16b64f2c060872710321c6c7178d8709ba2e0c1a78dcb2766517a717c1a50122019c060872d0fe61f5412686950d1a107c31994a3049a1b5c71792c98c1631aa717d4451cd92d6e06e81a50dfe024403384e709c213ac72b8db11c8a0f2415580c10e5620243d792c308511bfe7178b5b1b461bfc126809100ce4f3c9c093cb1c5a4b24a03c6d70d2a1a3420f93dd8c1618cc63553cf849a024427484ed09ca38747168e1f0c160f24a0d94a50f5a4ade40d87ba96b72d6c717c4c5099213342639381244d2d6e0d286ff049a024491180670dae2d6c9c093cb01821ca4395881b10121d243b487bb0f5e1d046c88e2f292251ec03a91dd0a9a4f7ca0592b701fa392604d82b101bd38be36b9223270202440d2806701821cac40487af1b221ca440d87bb0ed21d2439388190f8216d42db8dab1caa392422784f9092e38bc72093bd813a1242717c24d01224f7424e848319ee4e0c6e34d9180ce11149564b5b834a1bfc048806709d213b427293cb01821cac40487af1b2236ac5ad8dac9b2302440d2806701821ca440d87bb0ed21c9c40c871b09ca13a406e80d1049a1b646c88445291e3904717848108fa192c00493bc9b2302440d2806701821ca440d87bb0ed21d2427684e909ca09346c88e411c5e4f7423e4d918122069403380c10e5620243d7872910361d241268d91069e4f06a0b817c9b2302440d2806701821cac40487af28d24adc30593732836505237fc24d0122019c36b86ff1b224ffc9e78e271c3a069c8ee8e1f27024f2c71680c10e52206c3a487bb278252929ffc6d70996131c93d53cf9b221bfc12693812796529c04881a500ce0304394881b0e9206941268091280e504436b91dd0e5a1fcc3ea872910361eec0d2824d01224ffc2d185b91b9e0ac49e784f508f9529e36b86950d1a395431992d118d5364637f824d0122019c36b80d101ba13146c88e271c3a069c8ee84eb1c3e4f2c71680c10e4e1ca440c881b0e361eeca528009294e3714a54c64b09361202a53c6d92706097467a8263093a0292a52c48308fa371424e938319e94ffe72d8dd108fa4e0c24e8cfe9b231bfc033824d27fe131404881a5279603046c3872d0fe61f546c8844f034a13142d38e6ea947169c6db4d91a80e3642a10c72910361d240d2824d012251a4a08c34f02f5364636b91dd0e5a1fcc3ea872910361eec12686d91b2251a41a7842f16ad36460d284c501ba034412680910b4e364472d84831ba1501e394881b0e9206949e0c24d01224f026c3c24d0dae1b646d58b83069e361a9ffc1a5098a037406880910db2139c2758e411b560aac06087270e52206440d871b0e921da43dd8e2f08fa002423d93bd9b8e4e0c12e8cf704c60292717c2ab019603440488497093212747178cf72706016c6e393bd01694f760d2809108f6361e6e3823726e6361a37fc09100ce132422286ff27024f2c9ff8e27034e4f729ffc6ff27024f2c22284c90122019c0d293dd81821cac40487af25594d3e6cc938319cd4ab620f8421084e0f041e4945925b6397a37fc4450992024403386ff1c4e368c0d392ad1c5a4f2c30593dca55b0374264824d0122019c2738e1f07924ab4961941aa55b1eb43d7881b10121eec395847d0182127415287b599ea4e0c6e246ff8992)))) (q (q (ReplayFast.packedGroup 6 0x133426393ff244e51d4989847b0cbe47742a68e1f1b5a2f74a32465f8992197a5eec3371a8615ee1a7830d15d111ee36b927e86f711ec2bd860d0cde0dea241c23917b90dee1bd837708f615ec679860d28aa338c048817300ce367424180c1034e4a3c2a68df489071ca440d87bb0906370415d938889071b5c8ee8deb049a0244325848309020f142798de31bf211545f8457b8af619bc23d8e0726ea4fd404880670af64c3c0d280c10e52206c3b4874902e6369a703c57b0cde11ec93a857a9b4f375c9c692968af70ddc23d837b049a02440338ddf1bce37f46d381a5055e026c91580c11b3a1cac40487411b2215ec6fa4d918a9a51e22bdc1a50122019c15792ac88f70dec91186d908f60b0c1ca857b28ce0c74703457b86ee126c6c893128937379c275931288f70dec1bb824d0122019c2bd92e926ea519c9e984ed09ce13ac5ad8e411c3a371c060872910361d243b487bb08f6126c23e52e986f64ba40d281a316b638742a68d3ea5d30dec2bd8d9106ee4ba4a498da2a5d30244033837b0af60a84060872910361da43a492e9069e4a5a974c37b0af636443318669057a0ddca1386151ba93646275865f847236aa2bdc3771bce13ac9d394931b390dee1bb824d0dae1a54346841f06f615ec679860d0c6619bc9648d9c8af70ddc1bd824d0af64dd46d393b306f615ec9ba824d06ee197a2bdc37706f615ec04880672796364406081a525d238b26c8c72b10121ebc6c853a1883e1a3434a86330dae36749648dfc86f715ec98983770af6519c1bd81a529410dee22283770122019c1bd93a901821ca440d87490ed2122c94b8757869e08e46d1448b8122019c1bb93a901821cac40487af0e52206c3a48243049a4ddc9e0437b86ee0dec2459461053e368a245c37b0af6024403380c1286e509415e93af09150dee1bb8ddf1b8250941bd457b86ee09343ab93750af633cc6d393a12767069498753a1849a0ddc3ab93750af633cc32fcda727ea024403380c10e52206c3a487690cbe4a5c1a7930f8cde38b294bc24d012205f400982d10491369e36b86d926ee2e0a32fcdc10cde375a2bdc75701ba488c36c84ed0af62d6ca2892968af713b43ab80dd083e488c34686d90d2e512c27383770122019c32f93a901821cac40487af088a019c2bd94231c3d197e273875726ea111432f4757883e0ddc12686d70d2a1a346d386330eae06940d38e2d0cde36746fa93cd0c161394633864b28311d5e1bb8da719c60374048922300ce1b64060930f0e5620243ab93a1072a1834184928d17b94e869878377049a4c5c11c92791b454c5e93c8dde99c74f2c671860ca61f0ddc06e8da7276619bc9d04da786ee13b46d381a7287d369e1bb93cf0486369c98782a51b39369e91180dd0db2369c1c884e727ba4c5c6d653dd8122019ca2053cf8db203740688377012250e413081eb279e4f7414f9314a7bb03741bb93b2a7b71c4440c87ab08414f3e06e84e700ce030439588090f5e4f3433286090472506c6d653cd81ba4ece6ce9389846e498a6d3c4e706ee527c1bdc44506ee0244033946106f5197e1bb809100ce37046e282a106f715ec0604377849a488c36b865f00e64dd41598377098a0dec9c493fb0cd24f3471684d32766369a9e6d229049a488c36b86d91cb60d3ca4b88b327614e261bd84c50566107c2678da7281e4e049624da79b4e395a1bdc4c5099213342639227274e369c720437786ee0dec0d2925528d62d6a1bdd25506f60ddc32f82b326ea01cc1269223271219a471b9279277d38de7118e2d0202503c71b80dea77f1b5c6e593b382024efa9c4ce2f24f24d7671184dd1c3949e636b86d928151bfe37f8e6d09ba3952717cdcb09ba371a37fc4e109d639121bdc65f0566024491186d9083e38bc1b8839506120dec9c0860d2712042c93c82a925450dee717865f24460acc36c839506520ddc9ba824d0122019c37f860d27d20dec26f84e51b96395c154935ca71338bc32f922305661b641ca832906ee4dd4126809100ce351c69a940f0552350c9aec0c10f264adc39446ff883e1a3434b86fe9c5f0ddc32f82b326ea0934048922300ce38bc33493f501821ca4395881b10121eec3d793cf26ba4f341bc8da7271252341e4879328f94d7604880670cbe4dd41598e2f0cd24fd49564e2f86ee197c9ba809100ce38bc9ae93f501824ecc71184df1c4d4ece394881b0f760ddc9ae865f26ea093404893b306f2137c27294770f26395a9aec4ed09c23992717c3770cbe4dd412680671c5e4fd49ae53cf9b8a388c716940f0f26387a717c09109c2388c7178dca9c6f38dc70f53c580ce520a72dc6d70db239346e88e7723ba0d3c9e28e5aa79b1cac40487af0e52206c3a4865f049a024491180671b4e10849c4801528190de612680911cee37441bc87931cb50dde1bb865f056601cc12692230dae03f49dfc93301bd398e24e88ee86ef49541bb4e0789d6381a3c9c3c909051bfe276855c86ef0ddc37f81a516b613a470e46ff86ee197c9ba86ff27ea093404880670dae0304394881b0f761e4c6e28e1d1c5a4774a548e1e8f27197c9ba86ff27ea024403380c10e5a1fcc3ea8377049a1b5c36c85a7281637442748dc686ef1bfc32f824d0122019c2228377034a068c5ad8e2d1a7e139470f83c9294a1ef440487af1cc5) (q (ReplayFast.packedGroup 6 0x369c15b92230dae1b646f38dad0f763594155809317e1379e0bd84ed06f6131406882b724461b5c36c8de7031a00cc1308df9054e381e1558d989bf30f2404a84450f96369c033925c9bcf05ec276837b098a1f2c6d382b71aaa0aac1bc4db58132063401393aa9b4f05ec07180eb19f606446b34d6ba7e234826a5c17b2446019c36b86d91ac648b40c68d410066040c0878d1d02aa04f4184895697e348b40c68d430206495a528c44527b601f24add2610e211e4e0bd92230dae1b646af8dc501321e4a457c17b24461b5c36c8d630f26371a3ddc17b24461b5c36c8d651b921e4e958818c86f706a40d68d4b245a35aa1bcd2c3049b019c04a8707283505ee91186d7049a05ec07080e901d60de41bd943d1bde025c91b93d5091618344ad8de709ba29446e0864b00f21eec5f8448b85861384929922486f749541bcc17b01d209342459317012209340bd80b909160de46d38e2d01d6488c45782b300e638dc9ae80e901c60deca078e1f0f261ef440487af0792019c03c84209b4f122c1a79223049a05ec07480e301d60dec07088af0db21b5c459949d09ba137c5c948af891609340bd80e901c603ac1bc837b115e33d471692371c3e192c633848b06f238b4126817b01d2038c075837b19ea48dc70f864b0dae01e45f884591c55319e6d18e2d0dae1a5434686331c3a182c6334d879006338e3d0879f073d22be245834f0dae093436c8b82891709340bd80e901c603ac1bc837b091650f46e0809724564e846f3817b01d2093436b80790f762fd2245d223049a05ec07480e301d60deca4587b5091601cc9ba82b3288a4efa245c17b01c64d3c0758379289a488c12680e906f6038436b848b280e529c03a893301be0ac40bd824d0dae01e45fa84591ba9122e126817b01d2038c075837906f61a5434684dd0c66361c30586d718d50dee36b86d91bde388ca05945e86f305ec07580e924460dec270938106f2377c1a7848b1bce05ec074824d0dae1b6403c8b570f7711646fc448b86f613849c0841f02f603a4075949917250dee0bd80eb01c603a4070824d24461b5c36c8def1c4633eca2f82b7069e025c45780df06ef13b42758b9282f70ddc0bd837b0f761834679848b04724bda3ddc37b02f6131498944839bd613446fa437b849a1b5c36c8483281605ec3dd922906f61b5c9958e2d1c4e477426b94968f7705ec3dd82c124611eee67186d72332369ca1a87ba9b4f05ec3dd823925e936461338a0c99c7120c0bd84c506f6093436b86990d1a1b647119467069e36c46718e4523ba395c268949525aa0c3419b8ae899c705ec262946706f6133c26a8e57290a39923ddc17b098a519c1bb837b1bde05ec36b87bb08f613448cc8df497bb4e749dc47bb82f60dec1bb84cf09aa37aca428df4890705ec36b848324521eec5bf84d709a6466436b927a96ff1b5c8cc8e768f7705ec914837b0dae39b473284d709a6525c8ee8e5689174aa46fe448382f6120c24586f709a251946e8448b89aa518ca398dd089071314a0e43799bde370415e925e82f70ddc245817b06f233cc241437982f60b0c1bd92230db20e542458379053a338c9908309012236c41948d470eaf042c0d192a286f3122c1bd817b2646372c04d922b289105ee245837b06ee093404880670dae2dfc0bd937527a60304394881b0e921eec3ab837917ba36447168e1d23ba4f0c70f4d9196fe36425eec3790eae0dec5bf809100ce122c1bb817b26ea4f4c060872910361eec39388190e36093436b8bdd1c4638b43c98e1f013a48dc26d93f319e92f761bc837b16fe0244033848b06ee05ec9ba93d317b90de63ab837b16fe0244033848b06ee05ec9ba93d301821cb43f987d50e5620243a08dc506f209349e285a71cb50de60bd937506f6372c6e2875716fe0244033848b06ee4f4c060872d0fe61f54394881b0f76093436b91990b4e0de23abc37b16fe0244033848b06ee05ec9ba93d301821ca440d874905821d5c6d38e2309c219b430b8e2a9b4f09346c8c09128211d5e16093751b96138433686171ba9197e97c8dbc82f705ec1bd8b7f0122019c32f93cb01821cb43f987d50e5620243a0824d19c651eca51417b86f62dfc04880670cbe4f2c060872910361d242458d910eae0934048817a9b230dec32f8b7f0122019c9e580c10e5620243d7848b19c636f46cc8db501ba51c2671c23909152f76060872910361d2412694108cbf0dec32f8b7f834a496c5ad465f8cbe0ddc9d4848b049a024403380c10e52206c3a482392822368a32fc48b0cbe507ca1b465f89160deca24448b86f60ddc12692230dae37bc245865f1bfa256c6f3847b09ba29446e0864b18dd294615d925e92b733cc6ce8dfd0dbe1b5c34a868d0dba1b6420f860b0c66319c5bf823712b6090c32582471bd6294491b829492b7370415d92628cbf122c1b8837b06ee37bc32d84e112b5122e1bb824d0122019c6ef81a50cbe37f415780c10e521cac396881b10121fcc3a487690f761d043ea848b1bce11ec5ee9375281237025eecddf034a09346ce8d910b4e37d2245c3771bbe069432f824d27424dd4245465f86ee0dec6f784e128ce0dec1bb8def09c2377c0d2824d0122019ca3080c10e52206c3a4941d26ee05ea245cdc10916111c6f9437b86ee093436b86990d1a1b641bd84c50992) (ReplayFast.packedGroup 6 0x6340878669057a04fc05d81a9035a0dec69c8d051a6a00fc0c891991a923374a4a936704ce113c9b5413f86160de432f8099245a488c3ad86d70db206340878669057a040ca30806709061eac6cc8d331a1e36b40498155027e1d0c3f9872d115e03023d5c3790cc61cf411c87aa915f0c2c36b84c728651eae18593d089070de439e84831b56198c30a8dba89070c2c32f8099245a488c3ad86d70db20634081946104720c2c6f593991a72120c04a92a28e7b107c39e922d071d1d6e0c8943c8e7b0de4a33830b0cbf05ec90d44efa7524f4c6e04379861613b41bc922d0d1a1a5c248c4eb0ab90de60bd84ed06f613846d384eb098a019c6ac8d651ace358c150809528810c2e0bd8d0b2446019c36b86d906f20c2c6af93431c5a02640c69325006a043c68d81550922024c154864b1c3e477424a8e1d098a136c2728da71c46389c22281ab16b91246185879305623712185c37924461b5c36e84ef06164dd41598bf1115e1bfc278809d09221254a27949c861713bc0bd92230dae1b64185865f013a477424a8d63006a063232fc30b06f24f2c277817b1a16488c03386d70db2197c04c922d031a2fc401380350206043c15885170eb6192c6d68e411a86347c0f3830d007e055472c81410e7a1d0c40c87f30e661d6409382230a6a1824718843908aa39723add22d1b9234d40d483c08a2f019c6a88d2b1bae36f472a81a9061a00fc0aa81e7245639d439e874310321fcc3998759024e088c29a86091c7e10e422a8e7a87831b5c36c8099244606340878103245a05ec6858067012a134c3258d991a2234d40aa830d027a1d0c3f9872d0182038c187c19119d50c2e1bc93cb09de05ec91180670dae1b6466f8473013a124424a8497006e00d41e083cd242a35846b78d5525ae010c22084d708521eac3d687b31032206c3eb87a30df21d6c1f783ed25c605ec68585cd00ce4a4c6ab81e7251a006411b830f0616145c91d4cdf883e0de434686970cbe48b42ac4bf18dae1b646da46ff82f64fb2277c4ef0dfe037406b837926ea22bc91686d70db20344911818d00661a643468957066203748d548af82f6342c9118d671ade503c98646ff82f613bc5f8837b01ba03441bc8d0b24461b5c36c93cb115e1bfc66f922d031a00cc081810f04c238bc3258d1d23ba503c7224d1d9bce369c26e8e4099bf359c26e8d6297e30374068817b1a16488c36b86d909be51dc2728d671cae0634325803304c2372a457c68d083e13bc06e817b24461a5c457940f17e122be0bd837b06f24f2c06e80d11a16488c36b86990d1a1b6432f922d031a0cdc0198103021e09846f380e30dee489c325819119f11bde3468695083e18cc9128e5a8cbf05ec6858d6f1aaa37e498644ef898a037406b80d106f205ec91180670dae1b64075865f115e0dec92b93752746337c916818d0066040c087822f09de11cc8ee86f71a82347404981550182255c3958309254d13be9ba817b09e2342c277861d1baa39ec3258e5ca4af05ec32f88af06f60de49e59256915f037406b80d102f6342c911948f27621394457864b1c81495e07584c501ba034491180670dae1b6466f922d031a00cc081810f04c2379c23991dd0dee36ac6a08d1d01260c340aa92949bcf13140bd8d0b00ce379c04980c10e5620243a0922b0c9636b46a192371a3d48ae0338d511a5648dc6de4de7898a0374068806700ee1eec6cc8d35012a0c34060929d2611337e07584c501ba03440bd8d0b00ce1b5c36c8d631ade47749868d6526e64e0c12e80951aa6337c13180c10082127496580a48cbf037406b80d106f205ec68592230dae1b646f3922d031a00cc08782612746197c117860924561394929844501d6131406e80d100ce09343dd8d431a3e024c01f815516b948ae1bc922b1bcd197e36c80dd01a21b5c911818d006609840878103245a05ec68586990d1a0cdc91584e50cbe494e0d48d511a8648c63258d348cbf4e8c07584c502f6342c0339231244a024c060872b10121d0432f80670c1635446959237861a4c1a918c41f0d1a1a5431980eb098a09346d68e371a8548ae91693e6a44f064468152259bae182c6cc4e5b9b3234d471bc30d1681379e07584c502f6342c0338d6f055e379c9ba9293261a13941bd80c10e5620243d794569bcf05ec6b78d0b1aaa38dc98684e51bcd38de0bd8df9a6e608dc6a94de782f635bc6aa860b083e1a3434a8633055e03ac262806706f6253c528c0c10e5620243d7942c86f305ec91186d70db20adc3e58da706f2357c7118099031a009c9d5817b2686357c36b86d90132488c0c6810f1a3605549928067098a139c2758e1f1c3a0f245284379856e0de43344d4b8dae1b7404c8097013a337c25f8e631ac90de63e5817b0d1a1a5c27684eb1a960de45f8cbf11acd352e0bd84ed06f613ac26280d701a21f2c6d382b72446019c36b86d9115e358c04982a7245a06340608d410206043c3958d1d101205543a0813d1a960c346d5437982f613b427584e70d1a1a5c1bc8d6517e348b42ae437997e24dd40bd84ed06f6131406b80d10f96369c15b922300ce1b5c36c8379245a06340198103021e08bc304941b049a1ec415387f31a6a34443a193f086f32fc49ba817b09da0dec26287cb1b4e0adc6ab82a706f12fc60bd84ed06f6139c26280d10f96))) (q (ReplayFast.packedGroup 6 0x125424d86ff09de1cf403a8741196e38043d5c0f90f2705bc96380828e831a6434683370db20d3c3a08dad1a860c345784741869e1a6434683370dae1b643a0858117021d0c325830d1b791d6e93c874b8b0650141868db68e830d3c36c888d15da1d0c085874b02891cf624a838e89df126c37f86990d1a125419b827b0dae37146e48d991a6a375c18684d309de107c39c93df23321b5c27485b5017632ac6e580e719d607440cc922e8e731b5c9fb8b2c89df1b5c34a868d1b8e18cc9128581164d126e34c868d092a0cdc05d86dd056e1f2c39c8d071abe359464f8d551a5a359c03780f9061a126c27580df012e13bc6a54739856e125439c849b00ea107c275866d0c2a1cf49d88e2b0db20d3c461473d8f960adc34c868d066e1b5c36e857b01f2037c04b84bf0e7a387c9fc8e231cc633d239ec6d70db20d3c44788b3117622a4a028477061a36b22bdc6990d1a0cdc05d86d70db2329c64d8cb7234215ea39cc7cb056e1a64346833701761b5c36e8cab1b8a37246cc8d3500de03e4186849b09d6037c04b889d112a13be25f84771121126e34686972826157224ac49b09de1bfc24a865e8dff4fac683465f81761b5c34a868d0db2329c65b8cc319ae0d3c3258b8123421534319945d197d18360a8801f263d145e3a485830176504465b44ef86ee4e0224dc0bb195612560388491a58e4c7a1bccdc91bae134c6cc806b0e561cb440487f30f5e1f5424883791ba112466e48dd709a64f246ab448b8d2a1a346e38633244a4f1a23dc15f01050de62a68dc707924894214430b80a246da13dc27b054e0a946d1427b9c0e3712122ce09027f160c70840bd856e0b9205dc0bb24aa02f409f8245017502f605d813f26ea11ec277819124ce02f405f92331aed02f609f80bb09de33cc911847b01320afc03986d907220e540e980df09da0ca405e8d39035637d209fc0bb24461b5c36c813f013a09ec916818d006a125406e92dc82f71fcc39c40bd817602f40bd84ef048b0f04679417b817a027491186d70db209ec0c68035092a037418540bd817602f41bc92550eb502f605d813f24461b6415f839506520e449ba85170922026498884ef19e606440e992670916183405e82c9017d02f605e80bb02f6342c68a8dc119de126c6f7803f02aa0914222936a8c1b34e414e8d3489231bfc334868d0d2e13b42484517817604fc91186d9057e0e4403980670dae11ec04c818d2622040c0e980df098a145c0608093012a1eea28bc0bb24461b6415f8395063a0c24033872b10121d0428b936d0279145e05d92230db20afc1ca831d02f64cfa277d255017511ee05d813f24461b6415f8395063a05ec6ae437981d202ec0bd934c827f05ec685813f017609ec18582bb0586120c30694390c964f82185d22d25ba02ea13dc65f027f02ec0bd92230d321a3436c82b507220e541d2933d066502ee0bd922300ce1b5c36c830b0176357c6ef9343013248b40c6875b006600d4081810f027e387c24a80dd098a139c26d84e50f2609849fa8e2d1c4e024c0d5873d018104fe0bd80bb2686357c36b86d90132488c0c6810f1a360554081802700660c2c3ad8d0b012a04fc6d193751b8a13bc3258e2d05820de413d81ab28fe389a13dc06704f603021bcc4c5099e4e9c70e427b80ce1cac404874127c604f209fc30b293602ee185817b24461b5c05d91dd06f24dd427783c1027e0dec27285b5071e48b46ac8d6f0b824a6209fc6d723ba02740bd92230d1a1b6434b813f04f6358a09fc6d723ba0274911868d0db21a5c28b813f08f51cf6033872b10121d043378d6b1a8d11ee0bd806708f5145e0bd8067245a11ee6ac92931ade03a426b80c10e5620243d7847b241a516223dc17b1ade356426d92988783139ca334379861602ec36b91dd013a488c34686d90d2e197c13dd22d027f063401a849509ca157205dc17b1a1602ec13d93750dfe48b492980bb04f64dd437f86d70db20264911818d021e040c185875b245a4e8c09f806706f2350c68f8dc902aa024c1e080c1098a51d491492ee8783019c9264379817609ec9ba86ff0dae1b6404c9223031a043c081830b0eb648b49d18067012a0de406084d109a6131ca378e7686f305ec68593750e86019c39588090e820de432587aa86f31cac404874100ce2d7213dc0bb061605ec36b865f245a09ec0d4837b1a7235448cc929a84f70c2c09f827b27c211ea13dc0bb27960c2c09f865f013248b43ad86d70db2488c0c680330206043c1bc83c104f6134426984c716fe39b213dd32704c6025436b86d90132488c0c6810f02061d6c916806701821c9c395881910121c6c3a0851704724e940508ce704f64c5228bc0671a72345491b8d9c87831b5c36c8099244606340878103006a009c91683c10a2d04fe05d830b02f6342c09f93750dfe48b43ad925327461bfc36b86d90132488c0c6810f020648b420f92c502f6342c033873d012a030439588090e821d0c457864b16bb4fc469548af80ce1eae9f88d108e8748c46a8473d80ce37246a18d1f0126055492744839bd637043258dfc827f0c2c05d93cb027e1a34916841f25210de636c80dd04c2379a09fc41f258a05ec36b8d6f1ab235946aa813f26720dea09fc09502f63564074943a81770de4a33873d06f20c2c0bd92230dae1b6432f8099245a) (q (ReplayFast.packedGroup 6 0x144576834f0dae4664a3081a50122160c6db806b059e206c394879108ea030423c82d500de0d3c07f86d72332069436c8b53276e11dc3a58b4b02c64b84042447980de03fc36b91990dbe1a3436d8697077e05bc91f44758dae466473786850db21a5c267847908ea39345b4845b096a474c71c85411a4a14d45ba42cf8122230a0bec34f0dae46641bb9461034a024405d86d9194e15ec8d08ccf00d6079c3d784d10a2e059440d87290f2203040be82d5169d05f6038834f034a02441cb93b706120544081817d0e9a1fcc3b682cf04911eee1a7837728c2069404886df0dae1b7436c8295161e1eec13380e5141a2124509858308f236dc06081e727252c3e05d86d70db246846c88c9295db0d3c07f86d7233202ec36f86dd0db21a5c6578df500de160c3d788b302de1ed41488d7b141a09a46778051016a06640429195241e34546f18df30a6a2db23b7c6d7233237442c1876f0f5d282602891ba8edf02ec9808caa8e7b1cb4060472786ee1cf43938d99069e1dbc02891bb1b411dbe6ce8d991b621b7c36e86d9052a12fc673849d04ce2822397cb0f1b6d1c9e1bb873d28c2069404886d700d6224427685b50e4e0144576834f03ce2dfc1318b27049246ec3b787d70e5e38345c7c4c725e52dfe028809701ee01bc34a868d0dba02d40e884bb010a118c22b862f0cc52c9e8dd8dda95db51840d280911b82372c6e780ed164d1c9e27686d70b6a16dc2cf806b28c21b7c36e86d9052a12fc5bf834f0e4e37bc67d826714262834395c47714111c9e03581a50122131c3938cef19fa03b406093df0e5633744048aed25a51c9e263834f01ee01ac03781a501221b64073849d01824f7c504872704ce09a440c8d391af61f040b1805509f210ec0424b7fa8c206940488dc119d6372c6e780e5164f131c060945b0e56371c4048aed8792110c92c489180d651840d2874111220d3c5878e65098e2bb2587c74100a2160c578d1bb0f5d2bb60488df501da0304394881b11871d240cc84951a492246028806f1ba222362c187af0f5705bc8db47418dbe1b5c36e86d9052a12fc3a0834f0f761eac6f78e6504ce160c50647bb8dbe1b7414a86d70db233bc67f8583141a35dc3d787b580aa46ea3d7c6df0d321a3436d832f077e2f723d5c6d70db212745048b6304ce160c6fa47418dae33ac6e88dcb0b061eba39ed461034a024405d8ca7198e32ac657806b01da131c1a781e701821ca440d87490ed209241338c930332325c24ac10702ed0dde346869706ee12549dd859f09df06c42ab4495892a0ddc34c868d03620cdc05d8cb71c0205bc1db8340892b1cf41bb80d9019a02ec34c868d0db213bc6618dad092a0cdc6a1830d0e8237241308b5b1cb91d0636c834f15e113be1bb81b509dd1ce6325939489df1a643468495066e1d0439e841f06ee068406c80cd0d2a1b6439c824326e64e0c12e826104c600dc277875b16b618ac8cb475b81761b5c6538c9b23420c3459644ef883e024434a868d09de2d6c31587ba8e731ce41a7875b0f551ce66cc8d35061a1ce23d5c6d70db22bb4574864b28051d069da83768e7b0ddc0da93e5092b06c41bb448b891637421bbc0bb0db2125404d82b104c21d0464f837716b635b21bbc74106ee35bc6aa8d5f0d321a5434686331ac6182c39e83371c6e34b239ec7410176327c36c849501360ac4130873d1ab91d0636c849501360ac413080bb0e8232dc3d58b5b1c551eae24a82430e821ed49b98d81008e368c0358377265638b470f80910db2026c158826103c238741e4860b0f5634fc08580190df2206c3d692b48f571a3405d8cb7092a1b6404d82b104c200cc01493830dbe1a64461474181220ddc36c849501360ac4130802904ba098c9c19373034a1d0444687ab11211eee36e84bf0f762c9c587830d1b752c3e5878b5d8cba2d12593cdbd061a2c9a5adc0f90052008422e8086964f1b5c736944d280612745844891817613bc661488d8202137406f47ab892a026c36c82b104c200a43a0802101f2037c217808689df02ec66b84d3194e01ac277473d81f21cf23a0c1a501220ddc9e586d9092a026c158826100524e0c34c868d258a1d0419b8b5b115e1eac6d68d431cae33e407393de8f571b749c184bf01364dcc15886d904ba098c130802901220694448868d0d2a18cc95c81e1048622345938b5d0f5636825aec6dd097e0c346a38cdd1a8212743058c2e964f4e0c1218b0f16fe4d3c5ae8db0961f1b5c5878b2696ff182c7228cf716bb12745894b0f967e11dc587488d81223544736944d275a3954085888c96b702440d2868d0d2e1d042ae4891a58a4ae405d8cc309de22bc44847418d1a0ddc96292b90db2125404d82b104c200cc014825d04c64e0c9b986df0d322e4c4578741118703e439e832f02a2057c0cf48af8202227626f80de91231a3434a863301761b5c6538cd7197e46849644377892a0ddc1588668911f039c951488d8792011c24e80e7014a00649fe871e8f771b7425f86d7280a351c66e87af893a307a3a0c0bb09de330a39ec02900424bfa277c0bb194e331c6518c930556011c24e80e709374dfc05244958d2a1a3436c849509361bfc0d281a316b6387c6d18dc51c5a34fc2a6864b0c663874633860b02ea2e3a24dc49b1abe504c1bd449ba8262d6a24ad2930176) (ReplayFast.packedGroup 6 0xdec2188dc91a86395c67c8093111d10c62188bdc86f30de469e466d817632ca32fc0fd076e46e45ee80bb0dba329c6618c9b19560c3423b864b1626335c3e584be8b47370c3258e1889231bdc6e3448b97ba1d0c23b8b13061a36643258dbc886311dc5894379861a36821bbc20923050726034806b1a6504fe09f937503921bfc16086650c2e35b20e4c1c91c02072409f80bb196e03dc0398792848b020c0b78e008393122c09f80730d321a341bb81c906f21244198824508623862122c2c10d321a341988bdd263609120e4c37701ee04fc0e480730dbe1b6c3c983be88eb01cc0d8832102a10dde245834f039204fc9ba80bb0dbe1b5c36e86d9195e11d42d1865f169e0b345068cb3052207a41bb465f817651fc8d045a3827e1b7c36d85a3077d11d605d8caf0dae335c23a872e8b474dd42d180f1012e02ec65780730dbe1b5c36e86d905820ddc0f48ca30522099450681c5237e46821bbc377058201cc3468697045a0c8498e45a3817632bc66186df0dae1b7436c829519262c3c13391991426283425f872a891704fc9ba80731b8602ec655837981ee1e4a0e4c13f26ea01cc36f86990d1a1b7407e83790b4619b432f8739052e014498f808302de0cc470c81c90863122c70441c9827e01cc9ba866d0d321a3436f865f0dba1ce414b8051263e03f4041816f06620acc1198087012e0724a4e8431071d1ce607e86fb85660b82336c0fd056619b4172465f8f6a1bea1bcc13f06ee01cc32f837900a24c7c1c7437981fa0acc9ba86df0dba0de41db87b5052e0b721bcc0fd05664dd436f86dd0df60de2396c1b101bd1c9e01b841a8df701cc34c868d00aa2a2498f83308cbf02ec32f8cd28cdb02ec1db8cb28cbf0acc30b86648b4704fc9ba80bb19564b1c05d9375195603f4039808302de370a28bc1e9043112560f48216890710cc2ac44798176334a167c0c1059e1cb21bcc29705c10dde27593a6827f04fc1bb8d551aba356405d8c9f0f6a08d46a942c58136461a09fc377027e368c1628e008617015c8ca42c59bbe02ec65b87b5046a3602124c2bd0cd905f60378055010d04fe1bb86d7027e0b148cc817d1bd61bec72f417d827e0ddc36b82c5233209240be837925560ddc09f86d7058a4664124830b02f911d68cc848286f311d46ed417d86ee04fc16286d723320de412486990d1a05f423c832f1b86122e36c834f0e7111e636b919904924c042414249a8c206940488dfd1b7a39b403584c701da0304394881b0e921da41248e190176145c66b4249834a02446eb938d03ce09241338d030332125469543798db61b5c8cc86df077e0de423c830b88ea120c0b7806f06161ed40b780f700de026c36f86dd0db21d6a23cc6db0dbe0efc1bc86d7233211e497e86d72332120c3da866f046a3632241c0bb253d11e6241937717290de605d8cd70cbe37f2162c37701760b1466183790a2e38221bcc0bb08f10b161bc813f06ee02ec2458727058a168c6678e110a2f03dc037809b0db205bc3da85170105168e2699461034a1b5c34c868d0b061ebc5ee892f066e06c40b28491012202ec3a080f103be06642db8c970b46041c3ec81790f2a1d423a0c6d7125a15ec98280c90182077c39685b7059f1fcc3ea85a2858b0ddc09f872706f2122c36b86990d1a1b6439782c51b6e3744448834f0c961eec3a08b8126621d2c16742c586ee0de434c868d0b0649e43d78bdd1b320b143a5c1b1066d1cbe05d8cab234249e2393cdf50e9a160c23a87ae891702ec66b8dfd1b7a39dc2c187af0f6a1c9a1bcc37701761b7c36d83bf06f2330c6d68deb0f6a08d46c443798db60ddc36f83bf027e02ec36b83790e5e1db46538db700de160c496848b0e951db6397847500d61d2c504937d26051d2e2698475013651840d280910dbe1b7436c857b01aa03243a5816f0f6a1d6e14c825f0042020a3a5c0bb2342333c98280c10e5a1fcc3ea85a68e5f11d405d8cd70cbf1ed43a54475813602ec36c8caf01ee05bc3da84750a2f0084028933304bd11d605d926f195d0de636d83770dbe0efc05d874d038a0b146538d990e5e11d43dd42c586ee04fc3a6876d09a61a643468379058a0cdc504875a891701443d542c589a60de40788097027e0ddc16286d70db201c406f848b0cbe0d3c3258891059e2e02245c0bb1956122c26e889086f301ac1bb874d027e51840d280910a2e1eec67580e506f203023b6c0bb0dbe1b5c36e86d919ae375c9c68e770f6a160c1488d9704ca28323a6c0bb195e36746e08aed11211d2e3938dbc8e831b5c36c8b4f16a6160c3258e768e4f08d46cb457b81361b7c36e86d924ca09720bec6d70db2120c9bb93d8827f0ddc05d86df0dba1b640be809b057a09741308021005207ac14c857b027e330c3d58e088af705f415e930a827f1b7436f837702fa026c15e86d904ba09840f5829901e200a401080df09da15ec39387ab027e1eba393c6d9057a026c13081eb01764c0c653457b817632bc4468df482fb4ed40be451786ee145c3dd857b15da1d0228bc6df0dba0a5434c868d066e02ec36b8cab1b8236646e88d350b060c343d78a010f6a35da0bec377017605f423cccc31b920d3c23c80512376382223ccdc91bd61b7c36e86d9052a33e41338a1482fb0ddc36b872723321dbc57687bb02fa11d60288af1059f))))) (q (q (q (ReplayFast.packedGroup 6 0x34ce1eb83d50d4134b604982a726f134ae15a83a51a2134965b684149a3b347468fc3bd076a1bb268ec19d23460b9417380dd0166143a68dc4dd08712fc628d853c85130a245f84d15856a03f41d582dc9a2304041724d0f88aa10e2685c5c103bd0ec61d886ec9a0f00f422584a31a0b01f4681d369014533fe0df815099fb47e41cc4cfb81f2329e0298ca699cf0e441c9836919cd1cb6038872c99ef04042864cf5875633ce15a935499df0aa496043ad875a1bb2673c2f323b5337e1d282b505c933761c080de858707041614cd78a36483a669c3c308410cae19583250d410b0e16191be999f03040bc4ccb85da0d42663c4a30145330e184838a997f0bfc90187990731142e97d91cf0e010a3626e850a85170a3414586ec997700dc20b4cb78e06125c1f74cb3858619aa657c535024d32ae8f18212994f05b49374ca3a5f64e5c0bc4b27964e1cca0bdc17b0e01327e0148212941b03a41338a0c9937471c10d4c97992e05540ad901a992f3eac0ac8fe4992701549374c678786108a5f8c4b701692f760de8b95821a0542149c1a302164bea147c2930dd60a3a5c9c3cb08aa10625c7c5fb08312e062fd821496ff0f2c20c4b6d87a20f3c3504b5380b20a3425c80b4969f069c3dc4b4b85860e4a593d28b25f52c4e07b816900a649ba587c45d02f92bc696c80a095db1aec19b43358d760cba196c32d0d260cd2544d2bb0845283601e80a0940b042c0a2449b811e126a500c07523950936267824c8aab15542ab495787a6473240fc09326c52076075924a8b4f167c91a44d989b2169a40dc06d25192066047936a902301d490948098d464762402c6d923c1200604794468fef02ec8d047f580ba084a3f9c44f23a91fb636b91c480fb019c03e4177812205da052c08f0149029e04780a68497024c1254179812205e2212c06d0849108e03684228143023c050447f812a11fa210c06d084110a60368428884f01b4213422380d6088a0a2c069028905060348140828701a40a1413d80d204f223ec09508f9120604a84808147023c051424f8126093a3f5c6a323810636038818c88eb059423a47e990221fa23dbc8110f6d1d8640887608fc320443f04775903a1dd237ec8090df91cde40487368f7320649eb47a190321ee23cfc7a10f3d1e163d087848ef71e843bd47658f421d923f3c8010fd51f8e40087e28d03207c34047d9903e1fb23ebc81f0fcd1e563ca87f68fab1e543ec47d18f2a1f423e3c7950f8d1ea63ca87a88f9f1f5c3fa45198fe614623e4c7f30fa91e963f987ce8df3206c37c470390361e92340c8050d0114663e4851880331c0c00c47018e02006237ec6fd00311be637c8018925b042c0349272918703bc028926e912301bc98f488f8d622052446c6b324151f6e04d87da8dab1a8c36a484980c246ba3e5c0fb23211eee07f91b2891b027424640b5812e02d2300c6a50c0108b6039822c891f02742474493813a124a118c073046108be039822e846701cc11942618136098212cc09b04b1096e04d825a84bb026c12e47af8136461212fc09b04bd0d7636c835c8d9b1a8c366453f8d4e14fa2c6c6d70b19163e36b858e8b231b5c2c8458b8dae162a21cc075087105460388150810b01bc042408b80de022a2ffc6a50bfd181e35286068c071a9430146058d4a18122a1c6a70a8514f6353853c8a831a9c2a0408780de021a367c6a30d9d1b4e35186d28da31a8c36843638db20d8a1afc6d906bd0d6e36c835a8f5711cc1bc41c9813607223c9c161270d1e4607d91b48ef302ec66b476f8176332a3b6c0bb198d1da605d8cbe8eb702ec65d4751817632ba3a6c0bb19551d2e05d8ca28e9302ec64d47478176324a3a1c0bb193d1d0605d8cb68e73194c376472f80e2014498f472b80e206c40b281508e5306c4038815d24891c7637a86ec8dff1e0c37bc8010ef1197e25b91a28c1b01c40d8816302a1168e03881b102c61832248c6f306d645fa245c05101de01bc944447b8b6a148c2c8443181fe14321bcd25501050c4602a91de831b014c23d413f8cda020c36c82b5074a35a41c840c190321d1a041c0c11c12020c0608e00810704fc91680c1035e05cc34c868d06620c4404193750dae1b6404c818d004e00cc11682c10b45020e09f81730d321a3491680c106620c4436d80830dbe0efc36b81910dba1a5c1bc8431097e46642ab437b811e0394135804701410306041813f013202ec36b86d9035e0634013801f25be330c65b8095031e064491680bb0dae32bc64d93051926325c1508069035201141bd80a10e3a206c3948b8f0182331c2689199199d0dee05d826304ce4c9c6554083810601cc09f922d01321b5c34c868d0db206bc0c6803312ae0cc41db933484f70a5c122c0f305c9020e09f80990dae1b640d7818d0066020c0e4c6d925c5020e36b86d9027e02640d7818d003e009c07e922d0d321a3419b80bb04f6020c1228cb681071b5c36c8099035e0634081801f004e00cc07e819102e60c4491686850d2a1a3436e865f0cda021c0418153039e0de41bd81c92336119422d85ff098218ac248821909164ccc6c48e5f19f24b6c1348a048393072436e84bf0916372472f8d431cae33e404981a9027a133407392a486f71b5c36c8099031a040c0138173062248b436e82b70f96037c25f84c509da) (q (ReplayFast.packedGroup 6 0x38be2e68e2f0c99493e1b7865701660a52926c3f7081200e282cd08d2142192c85550478fc21ff27bec221215124ee37887ea916b1754219862e91331bc4367485790ae22640eb88b4915b4024847830d21b922662cc8593115a4954459485783ae215c44c8f7d127649542c9892a9efb215c44c893b0b322462484c6370bfd24161358f7c91331d0444c88d3120a24242ca8920920b1d0444c8904a083081c2f548998de22232438c09d0132163a42bc85703ae226435681d706da025c04c819f024221d4972933a90af215c48281cf24aa025c04c836d033e04842c9883110e241048c749058b32164c4698904a0832034901933aa0570c043c288170d853b1e35286550dd924de04b809b052a0a3c32a90ca912b1794449c7e30f0521ee04b8099033d120e35b848290df0814434c2eb25cd215e2cc889511251d06927838b019e030c04e801d005e1a8c378833f24de08b41b683b7074e075c041925910ae21a43a08213108a24dc103887b1102091c376887501a2030c04d865310de143c27a82d1218924de04d8ec68e830e9c1db836d013640ac3a04857813a0cfc1b683a70106075c1db86f10d46025c04c925724aa1bb40cf8121126e40ac42b859310b540ae00e802f249a195410c493785d60074017826304260c043c187e3126e497a763d02b20820d3c8238ec70472418a820d0551fea0c348204937813a026c2c988b5040a40ac49b8581048e416292fc921040a166c4778653124a24a492dc5cd0bc9495e04b802d003a026492b5259812e00b400e80991132225492bc139033d225692a85931129495604e809924a540ae04b809b01323d7c81582672059494e28e8590a49f073c1a3524d812e026c1db828ea4970074922c02f042548fe172828ea4771c2c3385237852a48d606780c305c948ce2ea86a0a19700740178218a077144425f48d3813a0264466c5230b21227e01e807d26d220021c5d233005a03340a8813b02ca227c466802d019a054406781cf071523360e788cc91a3025c04c86eb2469233646991f520760c54466856103a2234281dd1f5112615840e8889891a7026c04c903b219e0d3c88943158d5a0bc41b98314913f00b4066815102ca48cc06792370dca0dbc1b6838b013648c444f88d310c60dcc865824712a948de04b8099246b1ca40cf5233805a03340a891f5115a07442cc88b4a4631acc368522f819e030c170522b8d661bc43685229857207c4117522785664832912c05b0169488e0a5851b0a7a155c2ac84e91a1d486e0fb81f90d41484e35081f923b548360f4822e9a1f0f2c687520b81fa0edc16e51f99b82514a8f0c2ab035a4b028efc0e901d641aa8ecc159028547562dc85a4a39b03f40d980dea3970edc16f51c581fa47060da80dea37f0ac417051b989ba143286ad0d5056243d286dd0db0562440a8dbc1eb04b146d607b8c92a2ef0e6c3cc879b2406203c8bb51b380aa02128d7c5eb23434604360519b8a4a152c1eb86a0a30b01c48c251978b9a17a28c8cfe501be02648ed4fa59f4a0d22813cd990c9d3fc63398fb18e16204a7d2c6b30366464264bcc971f4a05540ad90270c9640127d2cff102b23e943258fb09fe33f143258ff0a32b3d3c0ac8f36a323077c377918786821b428c2c0750ab545fe07f80f11e99363601e849d014512062c1847c82eb099c0ba424f80ba04e20bac0a10e4635ca00bc0c903bd0036269864b0552039c24e80a30e361d9c3d0847f0902003400b8d8d02ea093a80dd2d9014532be0268cae9fcb026c15d80de9f570afc1164735889a14d439a807c9cf704140858f389cef0ad41c947358e6a049a737c069249d39b603085fb0431399603080389cc7176c35c86a09cbf0374065822f0042021a718c4e31c610b9e07980b485bf0b9c06482de8e871e043cd474185220a543da819105161d0c3a6834f0e8139761be82f306b5396e27691a89cb3172c2f24e578de21bb272ac3ff0a85393637787ea9c8b14f434d85fe9c8314749074e3f85760e4a71cc5ab091d38de07a850e9c630f4c21c4e2f8bc610763f087f08827104c011841c9c5b1c2c33b4e2b80b612bc713c3cd0829388e37b8db09c3f14742a04e1d811e024c6d84e198a3a14fa708c0b3030e067a706c6bb0ab9382635d83309c0f10142a14e018de6171a6fec69b0c0217fc03083cf082937e628d853e8ee71f643b94df5881618126f9c5a90b1937be3c68781267537ae35d814b0661379e1ef853c9bc71aec0a585569bbf061c2c645138a261b0a6edc5d90071375e15d83909bab20343614dcf8d4a1ce26e5c51d0a79371e09b85409b8b17642eb80389b87061c6e0c5230b1909be168826e9b7b0d9c3764dbba6960e6a6dbc1d5038e037a6dac1330a7d36c6169826e9b5b101429e4dab86e20e6a6d3c2ed06a9368e0f5825a9b3b02540498d969b33203c3f84d978b9a19426c8c2bb06b24ca26c6c09509a61ee26c4c0972851360600f82129aef4ef4a2983cd098535b602e82189ad74b643d6489d836a03fc44e4d698d4a08624adc0430882108c4ad807c9acf04543064d618b62357e291858a9abb195c2604d59819603243344d5381f2354602b91ae9a9705840a84d4983520c3409e4d478a7e106a6a1c5230b52162a6a0c0e70092128c0524d3f83620eac0ef4d3d8366077a69cc5df0d41) (ReplayFast.packedGroup 6 0x67437683bb266e3bd46fc90fb082a02cc429402780de01d40388eaf020a009c75c81a3164e4da2013c04500de01d40388eaf020a01cc76d80d501a6009c38781270e661cdc945871f1a924bec78680b706b20284774826304ce482e9058ef4922f01d40388e190ab616a49738907920e15ac48b5369808a049a9b3c69b0a814d8e13580a4a673204c36252ef8b421f543a25223a6720ee696e83b187720ec2902c24722e51c3638686c4a2cf01d4038869b0d1e15722dfc5bf22b7167c8c25157a40a0c028a7c07526ee3c967928447223f11148964f25a2423a6e227911e9c8f01bc4a58e4708863cb24a5c4471295391e0378f30929711148b445bf9d36252c7928e47033616fa750c20d1c970c1c71ac8930bd516fe21d8441088e38d42df8ea11c9538d69b48e349d43111c22080bb08761bb48ab85c1229d392e2238441088a02ec21d91691cc2452c37685f726d642ca723ce9b12963c942df80750052392c74f8ea11c8e11342279141268608dc83e4e4780ea3a7c05d843b22424554723844b26f2450a725c94b1d363c942e08e4aa2af035c0629362a28b1aec91150fb85a6232285ac2c704724c3a725c5bf017610ec06b80c500ea456c725844d089e45148ab819b26cd16fe06a80750de642d48b392ef0b7e344487d52ef80ea4b7487b844f21f1459e37980d5088a111c8b385bf25ba440a8b3d2ef22cd42d685a8445088e170c2e29166a16b01d40398239216a16fc7504f2592963a6c21d807500de46141c7937326ee4e047908f1f1e4a112478985c300de01d465e9378a7034ddc0379185071e10ec9c08cc91e563cc421e8f190b864de29c0d37700de46141c7843b088610fc7968f170b8601bc662937982d64b940cd86ed0bee4daa9bbc07500de3c0c78384431e094dce4a5936d8b8246121c7c07500e20e3a9b5d33d25f218f29b4c02b00361a9c3528418a6cf1bb49b1c4b30a194d76a18874ca6673c9c24f8e8ca61b061c179835ca16700ac00d84190ca61052858d34b21713fb621d86469fbf19ec180494b929624f27eec80d240647c2750c07500e642cc98690b09d3f4564227915c9d373a7c03a806f1d363a847ed844f1fb93a8603a8e9f1fbe17049954e9f9d3e111c7f78e9f08763a849648441088a3f647f693291f713fb603982371f813a8674f8447088a3fb42e08fe69d3f01bc750933308764b2474f533380de170474fce9f08863a72007c7b1257a473c960800f25f5252e2db933309ee10ec06b80c500ea01bc4a585111e3d252e999843b01ae0314288894aa69f1754300533f8d361a3c2ac52e1a5c23b8a4a5c4f725ce035c06a807300de3b74795856b267e252c305866b1e5d4d3632386450baa181299cc0d5018a191c32a82e0a66b172c2f15333a672111c2209335266613dc21d80d7018a01cc01485112172452c9a1934b846e420a9a1c5fb1ad94ce697393390ad6257299cc4f708764ce299fc56b0abe245c99ec6b725ed4ce606b80c500ea4cf299ac4f7266a4ce299ec51122a94ce621d80d7018a01d42889158a66b111c27b843b01ae03142889168a66713dc21d80d7018a4ccc2888fe88c63480c183462d8c621a3c316533389ee10ec06b80c500ea4ccc2888fdaa66713dc21d844125923f6499992e70c8d4cce0398fc10bf64cc611b8fb8a65710ec9644b8f8056006c5c753298bf64b2a992c6570166130a383c707085111f61e4847ca4a3068c928531f8efe203298ec20926594c6e10685ea912f13dc44b53178e2249842104d6b9ad6028a44cc6b50676226265fc2eb197d4c563cc931185ae0e7a4adc3c312b54c3e03a807300de3b6c824d04904764242986c07500e601bc221844f1db54c2e03a80710ab14c26039806f1dba412c11d9092918b0b5c4625307846a08dc77d530591260bfa979c0d701a601d403892f2a6033a440ab8ea2a5ff08e40ad8fb6a5fb3aa40ab8e96a5f31acc97b4ff380e601c40378ff31d4a056c7d14ff380e601bc0ac81571d253afe039807100de3afc0ac8ff2a5ef01d403892f58a361562979c5590a4616d2977cd11220d4ba638183eca5cf461406b80d300ea01c42da86b30a461562972c027003604e2971c0d3018a0db40ef4dbd8db236f2970c2351dfd4b7e9018300a5bb035406282e4a5b708e411b9060a5af195430352d580ea01cc969c5d50c5d4b2e00d802904314b2606b80c50a214b1e93780210459002638b87b1088a1084004807ca487490c0a152c58d361a7c0fd52c386ce0d7295cc3c3087e108295ac53d02714ac602880ef01094ab63d387bca557472421c528189d610e23a7c3cd091905de15180e52581004e904822c800b0d3c133874f02ee001400981748e9f1d3c94093910e42207c00380a0a5530da43764175853a05d2502c1a314094a9e29283db0d414a9606280c3079a017c01c52a3854a088a94fc05f08de105a94ec4851ac14a6e0778086a533104402e8604a52f171c8c285069cbb0d9472e529380e608bc01780dea52320343ef85e2a51f1b641b286eca51b1aac35f52898a3649fe35d86a0a3af1bcc8eb527b80a6022293cc6b50c821b3293ac3e724e717342f152658d76155a182d2650fc6179433c867d060a1b02932c78310260c0c33d86c0a4c706cc7f2525f8ff619da484c5d51211389e30085ff00c2389a92cc6bb0aa5))) (q (ReplayFast.packedGroup 6 0x49d23a1c743073d0dde2e68376a747008c10c53a18d061bb29cec2090609266e091899aa73300a406a8260a72f0b6c14c4e578d46395a9cac0d903bd47ce6d391f326594e4e20e8650a71b1974628538983d618129c3c0d500714e0e28085c6a7031004302537980c2130a9bbc40309854dce3c283009fbb3f748bd536da2ae45ea9b5c40f26d308443025363835e037a9a5c40f09854cde0fe830690d7000c435532b85620b92994c1f105720982987c4590c6618fa971c6ad14f54b1e8bd8a7aa553157c2b08aa4800b0a8400252898db24aa2696c1a51a590026075800882eb03940ba4177811e05da8f0c06b23c1475626591d4849b03ac1264d3f81fa34fa8e6c04726c5453e15992c69d7b1a9c9444cc781ce331a708c101237135be15a91cc9acb0da47084d0781ce341a40fc2a7103d169e09d85a689b306b426c481b8552206a40cc03d1031358e0f98ebc9aaf0adc8d546fb81f21bea5a5c1c116950a2607a82889003038c40047ed81761fb26aac0910dae02546b291dd1ac6024c6ab93751aaa50946b786950d1a453a964c6ef24614a6e028929aa5470cfc91547af85721eba948d3bd091e14741e68540a50303742475223830e163a905c1870b1a1a7c8ed51778122024c6d3515b89da0af406f4ecda2b63b3411c9068a2b708d411b8ef6a29f182c319894ea1f70834138494190ba19544a050b7830e24e285ac6350d9942ce0f4822ca1230bcc197504984121792811d2590e513ec61038e589f4b0acc1194f258fbe1d7a788c033003e086275ec31904613ae60f482309d6719dc7d886c49d5f1a7c1994e9f874e3e92747c3c30849092627382489d1307042da4e4783ce4a8a6a5cc010cba3012661c6b90baa18a24a5c0f905c91fce4a58f2d0fe63cc24a5c94b1d3d327e2f58b8fa08e19ca593c1eb042d24e628e858c920f1a845b688cf8bba00e21cac39507260d948ed48978c2a4a023edc1f10fb5214e8248239164d208e08a92ec9043008c1e692b48f8b043418d8d4a8ccb1adc31446638cc6037433245bf856608ba1dcc4490946012407384c907864ae43d692bd0e061f141f6856309f104f602b84630109009e35585cb25221b02001c071087616fc0138003027a111c222901f259201c400180270b7e04f42238445203e456c2e09022827b01c403781211d66110c09e8eb0853f04846fc4003804e000c2228447053e3c941dc8e8922050ee6039823921710a7e9b6843b01ae031428885bf0006009c2228441088e048421d8e4722960ee403880750ab6035c069829e877301cc85c8b8f26950a7e70c85b48007009c001843f088601bc14f8f171c8e16fc7928121087601cc0378edd01aa37e45c78ecf23560ece11a8ef8853f16fc0018121027b4db46fc92e7120e157c2b2893880070ecc79280270b7e10ec0378eb91e5610f42648f19053e208441183b9020a01bc032813d252a1cfc0478095000649047478f29095e327a411c06f01aa03b441143b9887601bc0138eb91e5610f478c83b90b7e04840d18ebd0326214a410c0d306123c942df8105076601bc75c8f2b004e132441080d500e63b7c18683931e210ee679280271d72391c0378f2b087a3c642df8105076613244108121077233240398edf0ede10ec27b92e7119e24e491188731df608d48bb429f80e601bc76f80d5053e208e8d58efa877301bc4118cc900e63b7c3b7806506e20aac18681a9112e4a5407683b91df5208e04780911d1e064475e482180e601bc76f8065076e0e9c77d8f11053e03b418681a9252a208419c8822876701bc013843b01a603140a983b31e3210f47958cc326da077a661c1d725910ece03785bf02a633240398edf0ede3c94090843b01a603147578f2b0766077c97183bb074e3c4418686ed112f10ec0398071216614fc44b87578d221a7c19b43b3887616fc0908f2500de33243b7875707760ecc66186ec8eaf10ec013806f0b7e04847578f2b0eae214e4298cc39bf242ca429c06f19921dbc42986ec8eaf1324039806f1dbe041406a80d300ca00a40ce819306de0da47478ebd04b2023c07381a31dda0a94696875719863c42792ceb9229d3c8e08292fa96a706ac97d4027804e01d45a9843b1e4a3abe9b692c896a7009c03a8e891d5e2d4c87e807500e6424411b932920cd2d4e7578b53004d327e015801b193e10525a9c07500e62d4c11c90b69e3b129c8c98f0d9c3210525a9ce8916a53ba66fc841496a74ca45a94eaf804e01d47578eb9a6da4caa757ceaf089e11348a04eafa286112c8aa4e89876e4b726a4c19d0dd9327e296812696a742d403a930f164f08dc83349178036327a013c07500de16fc78180271e41214e2e19184804f10ec013852d0056006c03a806f0a6a3c4c20a8497216615942af80711d5e055c082812101aa214c7448045122e3ae40cf81a306de4bec39f92d901460394905491780de01d465e876903261bb48ad807500de3c8c2e192e71271214e21d802b00361054859807300ea01bc76d80711d5e32f43b48e2b096a3c7478f8095098e0ee477a829f01da39bc0d18b26804f01bc03a80711d5e055c0908917004e3a244298b2783223ae2429c121122e10ec037807500e23abc0ab810503464bec39f9241004e3a240908127009a012c7898ecb018a2d4c0378075197a1da406a802b0036) (q (ReplayFast.packedGroup 6 0x53b4a788cab0c0a52a4a7783fb1efb0ebca694c5da86e2b0a1d4c65329de061ca78916718ba02642ff83fb29ca3974300836926f6487c1bf94a9075250d4a588f7d0d6e4cba7becb211efa3142a78c653004602bc20793faa86f16545664c5da9e2459ca7a8401030e52c43228c5d212350dc5614c5d830e52c48488aa598ba2a92a71c5630ace2fea848c36901320feca7194ef0d6e1004a5494b121221c363868c490ad62fb2a75cc490ade2742848c187286a061c84886c5101a480ca75544794960b44a2354eb962a0baca7582fea9ef0b44136509187764242a7ac65306d218149bdd37b04260be41ad4bfd966a157c581470d8ac215945fe45398e1a14e2a79c2eb0d5a0c4a8b3c18302fe061c04c85d90bae47248b394caa9e352a41d794ef8dea52a2a76c69d0bb251ea62ec5990b2a3172a73d4e7176d53ae1029448a9d31b6435092f3298d534e1b4835d06be009417c94d4a55304e4a694aa5a9ba311a54fca9f154a2b4c2af8ac0953f53a4954856b153d53a655185651571539e2b58b9a97872c5c2b28afe93bb16642ca8bc2936b27744da855f139d52ae06694aaa81f194ca079222a077025c04e80c301a240ea012c099004a534233fc67f205553969e094d4a9c701cc3ed94e1a98e0d6aa6fc02903f6095c06f54dd8b2630f2a6ad4d5299521d604c802f28f521ce43a88732995536e27a84f71539193e2e9865d0c9d53662cd8ab0a9af2aac56a51678b6a459aa6ac0d504b5534e1b494c103660d72555c59b0b262aaaa68c35d06be026ca6354cf8132026c1af54cd818603340ef54cb86d2531c01c94c9830651eaa50c2d32941531e17c82fb007153162ec81faa98713dc8ba54c1833e03c40ef4b098b36164c58453fba7f61302a5fc2d3073152f6158825aa947528c52654b1a962147485b81870b22139429e840b29770f3424754b98d4a1b6417c85d90d4152de66b8510a96b15bc2b591f5136552ce35d9090a9632fc42059478a47713cc91d54af840a0bfaa13c5ff284e181a99bc121266d52b62ea9470a95703640e091eaa773194c9dc54a98d4a194c9444c37986e165c6055473848651caa53cb230b2e2c2aa52d1c70425528e2cb8a36a9431e6c1cf549fa7521dda1cec2d306d21ddc3cd917104860d6c1b8839ca93708348d7853706095266102941a987716642c98c3aa92f1b6401c82f9120d5256205853ca927164c6365491879a124a5a2c6ad1689523e2058bf08eff460c406867d0efd46be10691af2636523633d9304a74f4e9c3624c5b98b6166c2c98c1a98b7316c2cb8c24a9170dc4384548591263962a38c6d928e130662cd85931831520e1069460a90352042cb8593184d520662e859b183951fe35c85dd0d41318e631859318e92b165568597158951d634d869128e951f62c98ad4a8f7476c1ae82bb04b52b1e5638593159d51e6a3c85930b36307a592cb2f0b262c92a3ccc290b2e317a610cc210b2e3162a3bc56b28da1792a3ac2290c651b0e3618541101a048496f547386e20d7aa38c2f31d7951be29e83df234151b68c086bea8d7147429e8e1928d30f34a33c05f082d519609091f0a8c70f7c0909461a852465aa2fc67b276551761ef81210a81225644a8306a8b70bcc1c3835aa8af048470c545598ee166c61654518a3a513e030805d0a81513661f85971829512e35186d905e61ad43505389a712096a58acb150b262c5aa24ca3f0b262902a23c20504d91c2638486c0a88b08246be51a1a34249caa20c2cd197d50fe2ca859d18314e262ec9388a87b16542ce8c1ea877018420c4dd585d6201c6ea5439840e460aa1bc5950b322b1260bc5950b3a166460b54358b2a166462f54338f5a4ae28a7c0f9229d50c61798e5d06fa1ad419d87db065d50be2e586ab23052b462b08ad09bb7181c300840f1bb550a64498306a81f0da4a078485030e482c2c6869b0d3e20141ae86050576103c12d80ab0052498aa13c69d100950962919258a4671aec9195403841a4f36a01917aa63f0834175931f0d8502ae05593cd033d508e35b84330aa5508635586c0a83f0834a0dc2eb05fd482e1b4920aa8330d94179837d06b9505e2738632a7434e84319541591260c0aa09c2c70521504626d85c6a81f14ac0c5858ca81b082472c540b89b6123aa04c6d905e6398aa03c3d309c6123aa02c46700ae11baa01c2eb263d50062ea93ff8d6e1a82811d0230ab54ff604e91790a7a14fc1e6812f00714feea2984db09852fde9fc8bf70ae2276a9fcc56b0ade26c29fbc0db07254fd601a9452a7e710346e353f186d6395a9f6c7f10fc249ca474c00311d1239e00188e691cb000c47253eba69a181a9f4c2b104c14f9e019803504c20374a2953bf81b2036c9df53e583720e429f1c1731b4d4f8601a802302714f7e9468adea7bb164c5db53db86e20c4a9ecc2eb06054f5e20093248a07140c06f53d582460c029e5c02b27954f4e35186ef0dd94f46163839ea79f052c2ad53cd839a04e29e5c0d728a54f261ef9324a78f1adc2a953c58d6e18ca9e1c56517e94f060fc81eb0c014efe130803728a54eee34d868f0aa54ee62008908a76f03fc28853b3a63e1b129d8c59315954ebe9539452a75b1fbc3fd8670a7571acc2a953a98f020c1a70dce1b073d4e9e318880ca74b00e417d93938a4e1a8293ac5cd2726) (ReplayFast.packedGroup 6 0x31b410695131656397435d921b1bf2295410686a706d221d436c8121026e0c1ca6a87831cc61f8c62c5441a88237e4a4b5441a882525c353801706d2146c35d9213030e31c2a20d497002e0da4a2095252a6742dc0c3952d8b6638faa92c2091595510600b8369031e0d741b88a6d17be2d1ca208ae29937018464d54478b32511a402c36910ea2012a23d38918aa17345259447292e061ca0c8b210d5a50e2a23d3890b320da40c391db04862f045258c5515860834a235497802e32042cc9496900b061c8ed880528f61f6c1b4818723b607e41ae83811b8616c40e994dea86310cc23351eb830e0da434f869305e6377c2c888d30b6216cc8f580d5019250c40ef55158eea1e62a6ec5251cc5528e0c394dca92f005c62b5447aa3645c299cc7a10e3537563f1933891a323443624c698d5a375262ccfb118d12b1635f88d1a302496a0bfc59518b1005e00b9447075231da00bd44718fe05fc00b94471812528ca948ac482ff005ca23817f11a250d20bfc6b3002e1734a2386a3075250d48fa851b17e24be466b94cd27e614fc1ef83f9025e54540ca949702fe509c8d2815124f21b8c93987dd0fbe1f643fd864d0ce211cc27884be949b29342ca8a40971f2e3c92d5435a86a3122a64c3690066532200bd4470d460da436c81870d66234c6e18523242616c42d9847b05d20bcc17d92e708e6005c378928f25460544a9681d30962037c0cf837f02420d7c1218d970fe21e041808ad4a86304c4a03848f0ab2008c0ae94e48263061c1b484870262531a625c59918952346a1886f10d460ea497c928f11a219629eac2eb27a9511ea2383a92a4a50c4378938925f22344a3c5447aa4a4a8c35994310de21a8c1b4818711a6370c291928f0b6216cc2c8921325ce0ba417d81512a5a074c25684b101be2fc40cf837f02420d7c121953106021e0c37b8599288d54c62cc8ac291a31a8c94486b319ae146c5f893f30d9a37e41fc8641025e525c06688d1234954be4499048aa5b1acca038558aa5708244fd5529841a518aa92d5250752005ca93c59318c9518e5f894631bf15496a9280170b26549aa8ac6b30d460da428d8bf125f204dca8a9212aa4f31bc52b85cd05a62b34106839f0f321f7c2f4859907be2fc461f5525802e164c5e554498b325122a4fc20d293e09c2a91c2092a25546ea8d925aaa43197456f40178d460da40c380170d66370c29185b10b22484ca03848f05f6008c1e694e517e204e40ae8558802f061c35183690d66234c6e185230b661644973848724260bcca6391eb0262005a909c6d9242651eaa8fc33d0da15476106931b04e2546e3bd87e4826304c4057819eaa3316642c98c38aa2f4fcca8ac3f9298d544ea0d889324b55446175820d260b4c1492d4d879b0e19da823d0470ced542616f8b9b177228644d082d100f6081c7614abf8b322afa630cc6114a617aca76c7e10739183e2e986af0cba08843074503804200cc09c44fb89f6140aa74c3df17e1494e0c39252a9a703dc0454a1b840e286a8d2d1a50aad52c62ff806104252fae2b68beaa9571c2c3ce540f81fe077c06d850ea55313949de51e385a219ca713c5250d4137f626d93bc8ff30b4475946c7a4821eb21d4c3a90d8e1bc4a5495090ff1305ea7286cf80b6067a363c3a929620da43639511030e370ca5592e723c61b3c71f869f0d26164404e8c171bf91b3e0c38369075252c497391e329da0bcc35a944b28f6534c29580210dc64aa4a72816b0d9d32ae92685fe982f1b8c36646c7875252c41b486c7182e061c6e18e2729da52ac71f869f0d260bec2c884e5091e008c1e694e51956181409c86e302d61b4260bcc170d8f0ea431d94b106d21a9432994a920761b1ca888187281e53b4a898cab0c0a0fec29194e8aa271eec9974e3fa3b638fc1ae55118ff252c49c4c5992711543e16b8672aa1b0b4c33953898b2630fa713c369030e53b41d494b105e6512c9c4947b0a560cf4713538986d2061ca5883a90c760bcc35a93890dc61b42a85c59918a953f620486029c4f008495447f9875252c471386f1295230a23ebc7d70ff1389ea588e27185330a46244dfda9da53f46fe54278cba31ea713c3a92952389c63f92e723c618d436582df0cc6297c63d82d10cba43aa8f1c65306d2509c200840f2076478a713c187286a389a885c6632215541e2cc859b15512ab655c859d15595416a839504aa1352c4a8155078b32541a8f5c39323d5541e2cd8c12aa0b311c2ce8c26aa0313942475389a3b60d7415d938887530ea4a5895012a07166460ac59b182954067138c298b3a30a2713d4b1189137f67138dfd0b2153fe40987e70c1d53be2ea94eea9fb534ca1382f905f64932a7dc665058208b2a7cc43308dd1dae0f286fd0ed635caa5ec1eb297953d62ea8602a9df10cc33254e5833e03c405a4aed82962bb2a59c37d29654e269c4825b29c7008401b8414986f151c3504c17a962302660b8c370b36164c60454d3a9da201430052338d4a48ca9bdcbe10b362fa28f1c36929da194c2ff860107f6478ca65534ba9c626d28b3c5610aca15a44d75027a04e1b02591c5950b322c8a7bed1dd0aa50ea61b483a929da194c7be84010c0a32ac057805d033d3df6a7783a903a652a48b38523253a164428884871efa4cbe32980af2695459e32983690752)))) (q (q (ReplayFast.packedGroup 6 0x38fa464c34b066505d602481749103173432648618b2a167460d40ab8a0a02ac464888110c2242e2ca8a5690c3173443094369193315452585cd10c22b0a440c5951592526c5294861841a3752282c65f002d02ae055850510c121ce00b869f0b86377a430c0170cbe315c2ca8c708a0b005c17981d70d261bbc42c86d083f32b0ca888b208157005c05581f90a0a197e2d48dc283f3005c1b486d90cb24f4a055c1f901560e760eb80168157315c05592110156315c32f859518ae02ac565820d1596005c0e889d7073a048c9d4465f8b2a2f220fcc01703ae02ac430885b1102197c00b92c9042a1bbc35986d906d21a8c2e381d5038e16b40fc93af032212f41ef859510e5220600b92c9042a0cf437786b30d46220432fc0170b82197a440c01706d21b642e381d5038e16b49d781f9031e064425e83df24e61f842ca88812942295a440ca1b1522268c0918fba83f321d41ae947b23b60c740fc94de90e720545e3486190c22ef452382d305be0854103906c90c3216c41dc6d9002e1bbc35986cd259202ac525833d0d46197c2d69199275e005c0ea821506d221d436c883b1b6e0e1c1ae835b0322095c25e83df16da04f493994d50fca100c3cf93652a1120ee46482071075197e00b81c703aa4b2410a833d0dde0da436c93d30d4621d49c185c7230a49e404583a90cbe12cc1c3835d06b6063c12b806329ba535242dc017259221660e88340907b074474f483ba9da496a40aca5318c2083456448058d621bbc40a46c386d221d400b818728f6075401480df090a16ac91145058a0a16542cb8c128a0b30f42ce8c1c8753141427e80de86071a7ca8b401786060ea463b8303075220ec00b869f0b361b0c2b7880523ea14f49fc83ff137920162cd85990d3e5464487890b181a27240c381310b211b0e2c9801705e60ba434f883b06060ea4402883d18322b1c592892512464fcc35686c2907b0bcc174869f06d2061c6e185910b6227c40908adb26da2cf2402c59906060ea462746c38d86531a00bc83d0606005c1d48859100a164c60c8a4f158e146c8fa8cd727e6274c10a864701122fbc102807b1da5216641e830307522014a8c483d86060ea441e91eb2a4d20f618183a90b2620f462c8c64907b0c0c1d480ab2a311b0e1fc86c290770c0c1d48017191117a62cd8c2a86070c0c63f83030bd20bec17c82e90d3e2184440883b0a7e14f40908133026e0f7c41e919710b2216c4b680390ae20fd4517483d90c217a434f883b0a7e04dc099853d11020c0c17c898110e615c41fa8aa2907720ec41e8881802e0c0c640487f87f214f2430c87f10c2525c18185e905e60ba4440820d12222c5c2988533232d24462e686ad230522061818a5e90ff2754a4b48619076525c41ec3030bd20bcc52f820d279a2cda41dcad5060717a417d82f90d3e005c181886110fe14fc29e8133026e2204a5a856f07ea20ec41e94c6910325544a989e5007215b41fa8c0290ff218418185e905e621fc44089110b262ca4a018a5292230bcc174869f06d2061c6ef859109ca27c40908b4520552206181801729260c0c00b895312aa21842f482fb05f21a7c1b481871bbe16442d889f1026e00e42cd8487186121fe18189110bd20c0c43f888110c20bec17c869f06d2061c6ef85910b6227c409b8039090e5362488c5931591218618185e90d3e525c430856f0ac2273448a89111876166c0c3859102623042430c5e905e6525c1818b4510c2166458e931f148d218655f83038bd20bcc17d82f90d260ba434f830314aa30546f391f5231e15ac2b792f70a7e14f4090813707be465c413886112c9465e1069415232d463e2c9918e9bcf29549c44c15860627562f482f313f629ec35689d494ab17a417c86930d3e0da40c38dc30b2216c452a89f1026e4bdc9fe4a55830e17a434f85911b86234c18186932a6229542b7856125e627440988c1494ab0bcc52a8b2b8b32292a52ac20d0b324f34590486187ea00e2181c861060617a4179801714aa08342c995131655218600b93b10607525c2f482fb05f20ba434f801706d242dc0c385910b6227c4090813715c6495418188610072121c2cd8a3a8607083418187830fc6379c8cb52918b362aca52ac59314a927c62a0819f095e4a422f4c5e918fe17a44f88a5ea87315c48d0945d205527c6a1c85cd13e208348c19441a91a1792a1cc5e9002e32028c8c6b70d42233e2ed88ce98b31a9c1b4851d030e484c35d8aaa815702ac55549f195aa17a62c985e893ab1734a1c45e998b217a4402944723ea146c4f891910ade37e429e896b13aa04841ef9482a32317a44028c6f13e231642e682091bab37542f2518f94ae2cb4356918e93e3511c2f491f5100a31644f88ac912fe15bc10388d0a31f083456245e986d2511c28d85e90d761a9c909818718b2463c36c8ebd0b9247d452b89d9041a15bca3c8cd717ea517ca3b518f86d2146c35d86a72426061c56640aba9920da40c385231b860d74a3d85910b6616c41c38021005200dc24780ab232131b6731947f29952aae1b481872a5a370a2f4d447155631b452b8c6d0a3631bc59685cd041a0bac17f87830fc6379c2f44aaba88e31648fa8c6d13e22a44539897f231e2aac4098cd70e16530c5504c6d86d254ca62cc593292e1a9c00b86d92882146c4028acb14aa) (q (ReplayFast.packedGroup 6 0x17fa002c0e500094e1e30386010bae105246fc0cf270d20ce419856b0ade20b2419c8330ae2237a9e1c6bb0ab14f0634e868f0661188e31186a09ac3162c2c88d610376037a9bdd37b0b3216745f14b038d7218ba564cb0315914ec643d813329994ebe2ec820f0c014ea6089819ea72b4f041305393a4d6020a9c4c0c927294e0e0d7870ea6db0614095819ea6bb0bdc387534b91a63eec01c4b47968e2f7a98fc03903065342713c6bb1c4d2bb6a458aeca5f306cc71f5249842607a45cf4c0b8ade302a907c24704d92dee0c987478b52370205fc751017e1d1a5b1cb6316f6165c5b24b638b26166c5b150c78a364fca860c6b7272541760d98c6d03bd414e04c809b23b52416860890520a530a6a818c289f1302749074f818dae49227bacf75218e3e24134906c9eeb3dd4132826b1f013dd67ba826720b94bde3a8808323d61d2a979ca190b32287296dc0c3019e0b72963c32f15da0d2a93fc37314f5492661d922292170614485523985620972911c52324fd484e23d858e8e9b0b3412040bfa47202fc133874c998f012466352118d3a07b4a5841b7836e04540a841b983721c3a6c0c0331b01483e1e68038a40f124c2eb83cd0c0926664cc8561132947ce15d8260a3d708749ae51af8c96092a8cbc03700661b5c387924901b6463ea2c808297870f642464b03978615ac5815187a5e646128c0c2bf045d43de71895010aa5433e2748438a16f0cdc1a14b47972e0dcc5a350359df243cc22090f69f7714ac0c28fbb205754042c84fbb8b1616342478185239106060c0858c9f270bc45454b0395fa2bfc2b08b029d8b1ae461d86a09c8300fc03e4e39840a47ca548ca911d8a4b6c8224e35840a08f26f9c2052659379e9c4943499bb07042ad4c6d8192031c1c84c61a1ce41cc13290ce98b30c6c2ac4c3d8d764e4a515ca2f0ac228aa61dc2f51875243e03980d5121d28c65188a5d0abe292260dd1f506952a4660d8a9098770bdc01c4c31858208ba5f4cc31135a15bc5f44c318ad215844d74c2b8a3a16440ca8e1897d706d4a6049b5a69626d45f58c46983b06142c84c1b847608d476b4c159e1243a45fec23921512fbe9268bc98d76149c17b86a0957f45e401c812f0a7d1c363868abe978f052c6f1855b0a4a10e25d2cac123e62dda5cfc6bb240d2d1605984be96534964592c6bb0d3e0cba564cbfd163d2b1e5638ba5177e157c5e84ac7a9ce15942b08b9e957f301c62b855f19012ac61b9899c9523423c96d8eee85fb0bf45b64a5580be04e2529c1810b2128e60a78e0c939b044408986a09347032c06d81de924b18d4358862e92230d3c81a490f80e2034c1c8832c921714ac2c6485b830a14ac6f9484786e632fa41dd3c3187d20561bf8cdc8d8727642b38bf4860750f4a2641f99bbe488c294848e8157005c0eb81f901561a9c1b489cc815707e418186c318aa20ec17980ab0a62165440a483b8b2a2f1a361c1f901561b0c41d8a4b0606242a41dc303107650dc29891ae90771734561820d230619ec98246c383f20c0c42d86c3015607e418185950a6249cc3f2879f26ca2f2a361c1f905e620ec62b4505841a2252181c2f306d2061c8ed947b108e095c36141f98156005c18181f9108a1414519857123ea25d2282c0ab060607e400b88450a0a30142b891f513cd21d628d946e8a0b005c4229529154e15c48fa898683f307e4282885b9216292a0fcc3030156005c0e880170cbe07e462a856913cd07e642d81f890bf14c48d0485b8ad216544ec430390b6323c1818ae2909f12a43764847838e005a422ce41134518ae35b862a904f38d417f40ab873a02aa181ca6d2a222d1a17cc4b317e102ae05589110d7a21d434f869305f20bec179853f0a7a04cc09b834504362114839820d06062494055891110ea1a7c29e853f0266211435e82f3068a0be409b821b20e6083418182fb07ea472424789d5121d0c0e17982e90d3e0ffc413884d0605209e4238827109e217c3569438924b105c1e588738ab233fc2a948458156244443a869f0a7a1af4179853f02660d1417c8137043641cc422892507be1a9c1b486d90cb21bb443986c5101a1f7c9398a54924b0ffc4358302908b026c04b8845219e09a47c9490f82422494182820d1472165c5294875922202ac43a890f0a860f7c362880d12cb1f7c10485ea921f02ac48783690d4e2592492c6c5101a1f7ca74927290eb24440558875124929565648597156121d643a8ae093e3203ca5048759bf21734a64836910ea1a9c36c81370a361aec29e92f707be241c2f1918127bd268e1ff8501241e150c28f89f10dc60664261492595c202ac4d1892513ad268e48886bd0156005c4d192c7101a1f7c93983df0a8604cc1a28a1b8c8e44c24d1c3ff1346150a4f8c5c70332470c25e49d7956a165c566484d80062132491c243124527560c38590939b0bcc6fc89658a361aec0c79212924b005c1b4851d030e51ec01b8924922324444b280aa93470da40e3818f1c7d25966478df90a36048429e8ae307be51841068a6c922302ac00b86ef12221a7c34982f31b6a461a488c0ab121e005c1b486d927a6196437786a71bf2146c97c8cd7026e244493c490f8156243c4a9c18f1bf1249685b8e390b21248e2398650922b0324063839292230da443a86d918d9243e00b8369038e) (ReplayFast.packedGroup 6 0x38c0748cf11bb20adca43930f0a2104a6357816502c632c401f81530e6a01f400a81070e261c5c6ad870324821e940c883f1025215dc6789403103155f635286a31c06117c3234fed8d4a1a8c7f6556b8d5e07340b28163196200fc709956302a61a9435185351fda4e3e709938f1c1603ac03e871124c2384c35286a32ad6191aabdc4c9084d4e3e701956708be4e3aab5d56b1c0a132421386090c7d558e0e886ae90d31ab4434553b959e081c4f955258412081452c54a38cfa0bfaa22c6a50d4618fa69dc4590c8d2e96a9d807c939f1a9435186468d5f273c35785690ade056c69d8ba5288a03dc04588c30d46075cabe834b1c2633c4232845d1c160ee470254458d4a1a9c620820915712e9607b808b2a4a2e9269dc9cf0d5e15a42b7815b0d461a9c658834b03ae3122626c1872831311e219863e8d5f056c0ab81210d4a1a8c35394452ac626d46238ac1189a082469d81d30d5e55ec1db8ba51972328410a8061043200dc0f5924f08352e9693791b500ae360a357c6a70d462b043528c4d04121ba4a928cb119420e9c1db8cb5174a06449be8c9d0d5e32a25d2c6a50d4e1a8c5608c4d0412328410a86e90dce067c14a81730486528c5d25525918646d46708d9308ca11746c583b91b0934ee351834b1a76549465854458d4a1a8c35381d72afa0d2c29a8cb1158231348da9444aafb1a8c0eb834b1c26380c65881d50279311e35186a72ac6311aabdce131c0632c40e9813c939f55ec35186a70a66273aabdc6a72af614cc4be557ba10e1a9435395798a66272207ac4ab01ea136c28655778dc24a5c06f55659c760184ab255758b6e143aab9d2610f4555c6257841a9ad7039c473849d1ad555be6688455197155b60d48f22aad7384c22a8e02aad303aca4b4dbb8d5a36eaab3c4ef26161a0c344889d01bd559635286a716fd558e351856302462b4a277c6830d1206d427752978b5a4a5a1c5c68b0dd20e2a985c6830d124c2a1c5d0530715558635c8336aabf0bb412383548c5718ac9e284330c8d409e2e9865d204d55763c48e34a8270dcc8b983990486504aa8dd51b241d556e353918aa8df0f642c29452a807083439343238d4218cc9048322a5c309541b04cbb804232ea191c2bf064608b2843c2090e4d41fe32a8600a09f500c01c504789da51ba814d0470bd53b4e2918bc295bb2b749708ed295bb2b7411c823720e12b76827823b21312a1e0d181a7205127de4fb8a87048e2b7283ed08720fe133483e50878992135c843555983d235b2aabc51b0d76052c2ac55558dae1bb2956c3c508fe4ab41f740ef80a203baaa9c27905bd55468c783cd0105378e28d8de2aa9f37e402f853caa9b1ab4360531389da4c4aaa5c6530c0d51de04d82bd28ed0f7624383dcaa9307a41948faaaa8f0af413046af848605cc1a7835f16ed0c4e35782210625551683a90e9046a42a2aa1c0ff0b8d2b66102820715b1250e4a18863041a2212800c239200155068e38d6caa7f13942c3874eaa7b13943a7553b8e2e1e942ba55398792133c2115537807a01f2a9ac4db297554b600f952c86a70bc41a95533812602447b14f97899a135c7cb552d806a105a17ec037006a0bf2a94c7a90e49549e02a8219042619542ff552581ee06c40ef551f83e20ae41165517a1660154a88c0c924dd04e60298138894b12941395509856e510c8d45441879a540218bc06900d60c5aa08c5ab2822162a3bfc3650b1a164427283cd102a5342393c7270cf25102393c77f0d81086e03087270435540e030821a92db1a6c2c6859107b654024b4c4e509191f4e3e9896d0ac225a2a76ca4914ba158c4b947d38ade15a452045a18b4205e493487d2a9cf45e429e53ad8a4e1562326d3ad0c993df68e18f7ca9bf01847c44e37895638daa6ec6ef0d9953663059122913b227426e8552a9ab195c16f54cba7221efa8abc61d1a1d34160d58f229237135495c48fb89924ae247ac09b0572037a473c4cf07921082471c44d093e341239ac03f0e690e8e1d783a30dd923660d5814491374294186911290fb101432a890890ef0da41ae4835804e20d2435c91b10d61acc49e88e719ae166c47d486b92361adc49e800310d6238c66b859b11e921ae34886b7123621ac29e800310ee24f443e859b11b121f61ef80030816009c47048778d76035c06991851bf216d40908dcb07be101443b82eb22ae508243bc027113521ae06b80d310fa46142da8dcb07be21ac202802710ed246e49e859912355326039807129871a74347833286270bc41b98312924b175403a8073124952d632a93670c0952c62028dca8013132400454a1816635729b5c65726d537d63298df4a39b03948e64e1188b238429d7c655275d465e36c9196a9371ad4377951e90430f64410529580d24a5268ec0f51a39003e034800ea5ff08dc97f50b58d6242d2a4bc44b008601f2928c09124a1524e3a1933aa91b0b6c16c80dea917479452a548380be1052a3bc0ff263136ee6dd86c0a8df0adc8e254619fa23c1c0aa9014a8bf0a6414b82d904c1517613a83a506bd4e5e0549396a89b015c0445447812e02742605439813202742c85437829a15648678556a86b05341995403987630f29fcc14b1bc64fce34f8e08a7bf1a4c8d2402586d2026404d80cd019e339c01240ef81de02d29e6c5d707fa))) (q (ReplayFast.packedGroup 6 0x34ac8d591cb076e0a1413a82811e8a037479f91a303ce077c288816508be3cdc7a3830d04464aec8b3473d8e7a06b47a295ab19e51cf622281a109ae01b415480930e7a1cc48e79385235e29443058f3d1f4a0c24ae28f372b062362528c0930552135c03681a114a146be03681a10e624e14a164e5b855246ba19dc6091cb63cf41598fa505ca0b841b595870caa18fc19d8f429cb718243058e5b1ea9068607581a099a710f466940118342004479e80d9047256c47a0539fa436098273dc4a70a19337607481a1903639f20a1c61d045d004640d8e7d2b96068406c8e7d00224834117922904663cec9cf8f3f061208ecade8f5501260aa47a08f37028634447a695bb01d606bc73d9294802300440d88f3680233d4c30b8f550c3a3d2426b8e7d002239f406380d9045a07a479d823b1e820b940a1ce7d1e8608ec1db8f4080233d247aa860903420c240a18745270a109c21480790022005494a82af0552568c7a241bd837a33729cfd39f1ea557363a29385084d169648d85a50f921ec2ae5c1b12329572613a82e0ab47568c79f542d8c1250b2ae3c1a92b7d57161599227046656f479d55ad898e0f1423f55a98792108a40dcf532b5a3d2440d8f552b525712ad6c45d2b5957167a18d571e8156b607b95aca48f088c9238a0486533cdc1948f44ab77336c66c84c909963d247ad8f509acf06ac0d38f371e72359cadd8e7c9dd3015c77455c388ba187472f8438ab8301bc07c80deab7f024c15392c0ab7b08dc7a183211e7939965b68e64ab7708ec7a055b98cde3d02ad5c3a51e8556a6ad48f3d1e861ed411a8f3aab53206c7aa82c10c2e08bc01095a89037196c40d8f372b763d04ad595b8ab7756ac6a98f4709ae3d3c95c87b30e0a0c4479d95bb056656c2addcf3d055a182c0f182231e860c341db8cf31e8956e607b808b08ca56de3378f4c903703dc0b1881b1e9a56d6232808a90373d5407b81b115123d04448801d103656ce06e95b1a6aa56be1db8f42903701bca4e8e491e7a206c79f55ad811656ae0b78f42ab5346ec7a155a788863d3aad2c4d7084d51be272946eab47547c18e8f42ab43115c9ff559f846a08e47a98f3b1cfa19bc3c88f4caa6b129ca9a559d8b0e4772411c8231e853e5e95e8426907b1cac0b28115107a3ce47a081a7034a3d447a283a71d3e2d2c8bf8a898cde3d5241ec1b71e7206947a280fd107a34fa40dcf532b3a10ec6a98f4708ba11947a48f970c160f0c544881aab3b03e4ace808a9037206c18485a2ab3b059c7a151678c160f0c26b8428912f115444b4be997d23c64222914a97d310f42208f2a936b26d45f491670ae215ac4e34bdb8ad215bc6204b9197b62e441b98b409eb715142a592089563264455889a89d4f29b452f856114953a5674a81571d4d3d5e7ab826904ca3d6a7abcf5704ce3fdaa76c7d329d9566e61d8e08a0c7053c9325055a0aa3f8c24f8f4ca0ab128c24c8f4aa0a3418c82882a120a9418e14e82a720c5566665c95711981565e0c6958dab1a383aacac6a50a2d564e0118438aacb024cab2559180c2106a44fc0e3113d55c602d86a50d4e55c2ac7c7c3256e11faab8c3cd2ae156360948d16ab1704a47385589999204a464a5587a452489c14b55858d460d2c6584e6f879a1062007ce6f001e560e00a8420ab0341d485482371e1155fe53a8a03041a2cbaabec5b52426037aa81c535087e26b2a2ecb2116f20dcc5e053ff80ae021a8f6c419006e540a8b9c51b27fd24861b58099067251743a048bb8ca622ea47cd17b23da45ca478c8a9048e23e245dc40b288d22ce45988a908ee22ea477c92111e2164c47749218b2e166c490556b880a2fc2909c6d701a2033404e80992425559e04b809b0dc61b9414b5565854e4a52ab1c36520a524662ce85971231462e32b918aa90f0864147503b8d4a19548eb4e838ca640ec2009446925322cc12389289cff0bcc829436181360264179836092573a0c4958e7f04ca3a12495c26704d23b0a48cc92b12313b0604d80991d813b9604d809906ce0d7a760c36506bd3a0e7418ec104d63b92495d2551255376e3298ddaa8db194c2ff536788164d9c6fa5373a4e646843f2867b26e54e6614b8299273239229c7d46d24e54da61b3936904aa53829b4c03903165342985c65508224da285bc5d9041e37d27f6c3e924e5311e6688c471ccd38a6222844b2aca393a623c4451c9d1abe34586e920a6215a094d30b0d5e0484341868902523fb462381711c26356e22e8558988f3fb409481210d061a2462384ef0ab210bc6ad4cf1885e1562623ccf11fda04a435286830d461a2462385589a9b03ac0748dec99e31abc0b78cf10252054c3518cd11a9a37dc01f810501d238a27f6c6af039a05bc4e78fed19a1356e37480fd10f6356a7f6c03f0d5e04a43519563039a33c40a98d4d020a3fb473380eb1c5301f4388928b2ada05047148309074e0d0a7f6c6830d12155c2ac84e9276d356e341868b0d4635bc1db949d216d33c609495630d5e1a0c344843b0ab2155c27481cd02de3fb4668844f276e399a1c5c1050281073635286a30c8e384a094c6af02960e2c357816502c632c401f8e132ac6054c0e6956b1fda33c470580eb02524e3a678c6af02ca058c7098cb11fda55ac0e681b12ac61a9434386830d46559c06e957d0252) (q (ReplayFast.packedGroup 6 0x2fa42258f208c5b1bfc17f45518caa181226cc6911b5913160858ca288531a9c37643d78cae2d1219dc86b230d089e26581ad0f7107c6257949083430684864826920e10686135826720bd01ae0798277237d003e0358f41001e45fc007866f1ab23d520a1c1e91cc901ae07e800e8023136c411400f80d6003c79e881b047239f2007c06b00220b047aa95b700220b047aa806b103639f40a1823b1e763d4c7a1845908be3d247a78f470c5a003a0a1cf5300d6336c66c81431e92187468d83d703423ae47138d631e85068640d8e7d04763cea0a1c81b1cfa050c00882c11eaa01ac11d8f3b001e3d0a0a1c01105823d540358227103639f411d8f3b1e8639b47a3862d1e9d0046039806b19ba206c73e80670022050c7a692831e9602540d08f49099e0f2411d935f1e763d0c7aa920d26e242cc19082a30c123d1479b81a90e0d06860a18f4d00e6004426e80df00623d4c30e84591a35050e7a9806b0286185c544414382863d2403582c7002256e411781f12525050e30e81430c3a0044275929280d73d047a9842906763d340358f3d056618742a8406b86763d347a0842900ea0044262806b099a131c7aa8f4b056e027406f406b8eaa131426c8f3f054a024c40d8e7d1e860cec7a681a11e8210a403a806b00ce0044960927d1c8e0c243988f55056e02f406f8741074a3b02398cf4100d6136479f82a506763d340d0881b1cfa019c3aa8093258249f472387310faa1314214807500221d647a5809d01be0ad47a2830d1e6e15347a791d51ea11d667a0806b09b23cfc152833b1e9a068440d8e7d00ce1d5404987310f2a192c330475589b23d0c7a08cdf19e5131626c8f3f03ce0a9440d8e7d1e860cec7a681a11e8210a403380dd098a13a427184eb1ea23d2c7aa8755107a06ac79b475581264d149c88c6689b3206c73e82371acd0cee7a080111ea610a426e87bf1e7a0cec03a8e491e7e079c22c851126be3d54708806b05ca0b7ca6a82b504c63d143e787550eb24b343e48e5b103e3d2c79c8f5523ba56742bc84d91ea11f3e16f881b1cfa336c11b8e471e760c241408f4327a60d0a3dfc2b30c3a4a4a19dcf53085213749af8f55002201d47248f3f0552384424b806b067612a42598f4b1e8e134c32583c508fe1efc3e78660885356bc2148f5a9047117c73d44299e92208c9af8f5509ae3d4cad9806b103639f40088cdb19b208dc65982df1e763d0c7a282850502468c28881df08be05947a78f471e6e0f0c18681a9085247448ec4f5ba6ae3cf2411cf491e9a132440d8e7d088a0684ad9806b00ce56bc4118f3f05ca3d0c15a8f4519e63e5cadf482380224b74724473daa3e4d8414b433b99b633641d88f4280d70cec79e86091ea656bc05e8f550c163d240358e310e7a3d34708919d1aba0b7a39ed5af26563d4cad780bd1eaa0cec79e860b1e9218240358e311e96206c73e8f3f0e7a3d1c68780dd05c91cf632584f109a6010c2259055255a1784320406b88760cec79e8f532b5e02f47aa82ad002201d422c84551e9a3d1c4118e4900d63cfc7a880930e7901ae00880751c923cfc40d8e7d00863d340d0833b1e7a13347ad809d01be153415a919500d601f27adcf4d099a068440d8e7d00223d2c82a9319078a192c2db847f0f7a077c38a8153292d208e27484e31ea23d2c04a873d88aa3d1c7a7843b103639f44118f5a86771824159922724523e9419d8f4d1a220b841b582970caa48048f0433b8c123d4c9148f3f0022198c7aa82b325264a1c7a4881b1cfa1cf419d8f50a50f0acc2a89286a85b4824117525d80ae49ba72fc0871cbe564a6b3cf411e760ac4ae44c6785c2098c72d4329899210f463341f1858e3d542738f4b09da3d44ad383c9012a01b40d084c503d207c479d8f3f053a49746b381ab035a0ca22a8d42d09d63d4c0a1c551028550b607e80112525003e26b82a319ba51d479f8093285a3d3c22393711d723d141908f37232a06a40075475a45250b6acf8f3ca6bf3d4c9af8f4109c2004440d80ff1cfa08e479e82c10c2e4a4a44bc3cb112d4d7e6ab8f4291b3040446c52bb8b0e4662943c4dd1e99001e03e80070445455e2bc9452996734ac7a146278c42189c3504a51828a474447346238c3e188a1b1d2c30fb60d8a41ec1ad107a0c7c7a2482380ea10ec2dc81a10356069c0d68f371e723d1404c8823292e1c643e38a5109c635bc7a084331965208e0a988229967138c3378cb31ea93d6e03385b9099606843dc87c1103a294424b91a70af20b3a2a8ccdb19b23d6c7a88f4f0b723d540f88f3f0552024c26681a1006e008495d843922ae10ec22e8f471cfa019c98c91dd0a4648242a88f37232a06ac9439496a63313342788f4b20aa294432583c52b1d4aee7aa80cb085e4aec0438e7ca577113c6a551e18c7e3d4a8d7c2f528ea51fa8b3c4cd055e4b02679cf45035a3d4407e8cf280d701ac79f80931e8a1c4438a87b923c23d447a18cf39e8a06a479b81a51e720454008883d02ca0edc18d81df03260d6c2d4870e94a306842788f4b20aa131c27c48d9856e4c62316c8d91e7a18b4acf8f4091b3010c1e184d7087e182421193850e324af4036935f1e8203a411d807d1e7646549b883211e8a547c41e95bf1e7d18b6304841f0cb6206c73e81010022336c66c8f3d0c5a0ab411b8f431e76) (ReplayFast.packedGroup 6 0x115c02a8cc30a2e18a424a86570d36176c6a34517a892145aa2fc0550431145e02a8516a893330c22b890882cf059c19095168203344406e8100a85b06d42e350278d56409a152c0590431092e0f382a5049550a634d93bb280e162a3a7c073007208bc116852b2465188e2738c310e9e14ac31152f78c6e330a946c4e7091d397e22e95c30c3a00dc72f80c9045d456e04d915a969f02445a74f73a0b63dcc133906a9b334a346cc864ea37b4bdc8de4a2f8aca158451753f9840e54aa9cecc570ac632029cbc5ab0b1d040608085108f131e2412053718376139490a803528b14d7e059865727f54c76104948526394d760fe932ca6af0824413534fa92a1a6c6fa534982e64d2267ec5cb11290c4e1b98cfd062521ae375886aa3f70dcc8fd4de38a36378a9a2c6ad2681378e29e95571bc60f2c867531f8a3637e4aab812d26330f2c29e52df8cf64b7a987c0f702f9418e31b934e8b5f16bc831439187224fe297bd0cf267d32ae9d78caaa4db033c61d926c972701842fd8b92859f02442c184d1059d49b635d926d2b354bbe07d95b4a4ff48ec6fc4a8ba4fe2a2a956c5991781047e08f88cea22f148c2ab511186e60d4a86ed11121ba19bc88b528f85da0824982528785da4c1293ec69d05ee32aa605c56918150aae0a4933e854f0aac153908ca4cf175432252498b5250447c5523b831e1d1a09ac6930d161a6434f939e825b04b409a8038a2e71a9c8b94d0b836a342a7ddc0331f7548c61b69396815717840554005834a001223ec4cf08f9488e24c95ac99bf0cf466f4cd38992334a0a1c5b7028530f635b8c3c817f499c05f521981c654da71bc4db1c6d34160ab8d0491eb01cc47a4025806200928ffc08f2a6547ae28d954ea3c34c3c32351d986d24c7a6b0c5231ac147561b5945e826302740984fbb803e3eea8e0c6d925ed009600e8024a32b1b5c91151878db247aa8a1c2f528fd0f561e583d50a8145069778f229e3f114c1464e7b80ba47fa1d6c4db1cf50e861d083ac9e27161c8e14eaf857a368a5f4c6911d5d1c1e3838be9088e110c21f8f168e0f1c1c789844d08923c7a789d141089e3c4a383c707228545fe37785c6a2ab04dc09788ce8977194c28084010975434623284632649432615f8232a1870b1c2788676a17f06fc446508b9b7a005a840c5e10c7d417e0f595468def1bdc1394223855a088a82bc4f72259101e2038540a00708a40fd4ff19fe21b027fac4330d6e3f7e28d85529f530b5c6c34dbd8cae36f27cbc1730e8d1c1e38391549f17550c28685c69f07323432e8c8e9eef194c24383fb09813d6635b85589eaf0cd40a845b382de022a0c0c5b303013cde79b8f571eb13d6e07e81de9eab156408688729ea750a472c4895841222527a8c33106660afca164ce385ae338a7a7c5f70c8133762e58cdc837f146c6fc853d00be105c01a83d1079a0f2c2a98559037e058497681510f8a020c75e4f4d86fa0bcc6f54f4b8b3628d27a4c5b7289124be0a59221125e30ec924423f8ebe08fa7a3c04907da54a40514f45841a3d0e3ef9203294617927a0c33d24613cfe5bc859917152e265bb85991711209e1768826868b1bcc37783449e7b1004aa5483d89ca20f279dcf17093a3c5279cc05f27c2106279bc09f1eae3fd413590029e6b027c13389049e431bcc9474eab8f5a1c4c21080b900f93a661b98ba69cfb136c2464e35820e1cd2240c4d10901385602e92189c23091c3274dad89ba156a248c6830d1a12422f3c2090bce0c1a6b3c0550111346e6e2860299e742fc84582371e69337e35a86d299bb0fa42f14cdb881a150241dc5d50c6e53f20a1c1430cf619e462f883b18ca2b34104952f05fd179e44985e6994714049924c678a4a10d42ac4c3d8bb610d4314492f80ba01540b8483b959a1aac63585d50d5220ec4ec8c3d0c5210cc4974c3d8d5631ac31b892f97ea15c4633483b99b61ab459686ab18d624bc41d8c66925f337466d86ab18d6175435286a90c52319c3558c6b08662fd421b843512661ab4596892f0d5215946518c3f00c230f428d8c3b1c2a189a66eccdb0d5a2cb43558c6b0baa1aa4633883b0c52180463791dd0caa295c3ed820520be422c32590809077187431b95571075336e3558c6b0baa1aa4319843317ea2b3463385710aca276466cd1f5187d328e2b28ca31967146c61f4ca38aca14f461f41438286317a61ec31904524dc4aa88c3d1cc92a2688a90d1069e40f20a1cacd0d5631ac3568b2d0cb6319c0a18c3f1bf20484544939d18c92a2628d853d0baa523c2028a89183e2fd491d8782828724cc3558c6b0d5a2cb4497867b0d5219e42b2856917ea2764219814b0ab24cfc34486970d3e149c651875f210e319431b92d30286087c52b82d11c69328e499892f0fbe480c82494af18ca295c0a1c63725a619549a781430bfd319e3558c6b0d5a2cb433c86c5101a1f7c901904918ca17545448c3f1fbe2d1609181d113b12a266fc947102424cec5c1486b898612fc41ec3cd28a5208e1b4835a9037297427a8a3a8fab027427291c08f9f1f3c133826920ca128c83547cf8f9e09ac86184a321891f3e82b84a320b506860d08f8b1eee09947c147c98dc61bac1df47bf8a02130a3acc2f326b91d56a3087551f52056c755475582b2055c74c4731937226ec2b089c08e0f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc1a542dd8006231212dc07300e24004806419d81ae235416b884102b2056c417875500e200a410b8fa717d235b206bc19d11aa213416680c501aa0b74037802901ae1fd40cc821704b624aa10bc84100e6085c0ac906d046e425210bc07300e23fdc11b8ffa833b235442682cd018a035416e8841000601c4037801b0052085c47082071d863fdc0ac906c81af031442680d505ba2104038806f0052245c06b8369033a0964333c92b1eea056479b40d7922e1d5442680c501aa0b74420882f071e035c038806f0056006c014834b124a4f4c32980b5091e096c33388e5192e24aa4aec02900362574039806f018a035416e821315b93b86a6e86910a7d2576417875512ba2fa61a5882f071e034c062883f03bd2576039806f01aa031417292cb15b921064178840929b1d5441792e70695251631d8e4c927b1974a86490f86d24c32246c579091923a603a807300de3b8426a8eda91071954aad483580e601bc11d82351dbd20be41a86bb0eaa20d419e895d110620bc4a648bf99c6205a443c6ab117d20be46a82d72842205c3cf883500e601c41cc8371105e0cda441c8e9106a1ae4441863725a9220e4a288d505ae1d5441a890f067a2354443888304120e647a18798910f421c443490f906a01cc03883712ac220be34f882e917f19747f848ad85d64d12450c36f0166195c14c483f86de19549e94835906a07449734839816e01f241ac3430ea920be03a807127851d5647488ad0eaa228445f883f105e2fc499e956b07be20d441c48bf83a20cea450c7550b3224f40e888408eab22b44ae8be901aa034c039807111420c241c987551137226c80a475581aa034c4508309072601c40378755031e066c46a807500e64bd43498e3f117e0564780830d1dad228645094c928e2243a5f4c15300e201bc5f448bf862a22fa5f4d2e50ea922b60398071115a2fa4a64944b121d22b606a80c505ca2354069807300e20e4c45082d711593ae62e594fe9cd308ec76f46cf80be1b3a722c63b080a1b343718e448faf183c3eb86729ca3330c1184d4f8d4a1b64a5c93a49a8f1a9c4e6853b1cf5330e2ec81e90c012fbe029808697875494a9d4b0f81324d8a578c6e10b8d2a1e1328f6e8233015408c8a0581ee021a496c4a3009210f41e183292ae60fba448c5870eb1208e04780951ed116162c284e517851d663ac88230e1d1d16ae692fa82cf0414543414786ce0d6a09dc497091d04660f481671d72015411780c9019e46040a3813b023256540378621161e1d12311c64b2445188635d8559267e1a5c34f83c0898f131c24e84f926a6029228bc093011e02547bf4495878618821e0ce27209d059e0f4805524e2145a0a3c11903d2059c1e08623092a07a402a806f1d7208bc0a38219019e3714a9346238782188c75c81e9230204643a2c7b52782549a311c3c10a2d188603684d7257d0fc6096854087830f0475c816702960f040f48c310b7e11943da9013201219bc80b404d8a6a01341f843c180aa0f0230fc52b0a5200e228bc11903d2125602a82190baa549a08fc69b023d0f060f4927082cf015493780c9241a04640f481670c2e187ca9341678782397c0b343c1aa2e015493780c9241a07a497b821882cf015493780c9241a04640f486212a4d0466231921d0a2e0464810921d02ce44ba08cc05503d2086424a82c1216607a4618861f00aa5654037811901364dd45f7411983d2125461886090e8a0f0421d84571626145c31184c90232025c4488faf203a403c8038f5d2b5203b4022826715e21eb2448c055018649bc160814b216504661fb8495058242cc0f48c310c3e0f0428b80552b2a01bc92688912a9204640418ec491234934618861f1a9e2f2224ac0552b2a07a40378891092a08bc8c080cf01ba554410c85f517dd22460f48eb908ae015410c85f50cc90f060f480550782224411680dd04321d3e1e6874e91230f340f48055092a08bc06e82190e9f1004247474580aa4d8491382b308ae252c1db83ab11224fcc7ac4623a032059c89145179626115c90e843b03d2145ca8f9361045a545c90f8eb90582054c31187b52245188e30480690c4613244968427257a1d147e38fcf0e9e3f5a3a2d56d0f6a4452311cfe9227e45b4ab684d72b99145e5898457243a10ec02a959503d201bc18485171fd245a48ac8e6902ae0e2c10c874507ee17f4200938511ce459404e8f8924fa188c6619281045d145e1848457087607a402a806f0a2e16fc914822f230230c406780c901ba49bc0a9821907ee1004926848f020628148b090fd21ae44e426680ed150f06a4ab24a0582821324034874525424e1447390d9220244ec3a7c0ed2b8d145e21d86090a2e1d3c496c745270a55ea3a7c4950c3e0c2458980552b2a07a40378a05236a054c10c838b1a5245047d94517892a187c115860906122c4c22b843b00aa56540f4806f1ca245747f080f70f6a055c10c83f70bfa10045439141207e1d3c0d1892d0e8a4e148a984c70a2d1d3e04e84e7091a49f43a74517820a45740ab806f22a6351c8af84ed262606d46c4851701ce3e626a3c1571a8d45061fb8099249a04747624a8788020fdc0ab8e510d7204ec04d928d24fa493476291530662047426382c3207e2a1c8af8d478b0616e48a04517aaf6435c89c9153098e559224ac6b91626) (q (ReplayFast.packedGroup 6 0x4814525515d830e38fa173c28305cd262e29185a9284526264c585610ade26228adca750ac229c28acd4ef116a0b04990501188664ebc2ea94fb116930e680881591e012ce61ff84c28b7b1ab43558b388a27144c2de4c0da87e30342cb8c38a2ab2dc42ce8b66a02f2f342cc8bb8962f1a6c80b8d6e9317262c2b48b16a2a731442b489e2a2832eec2b489a6966331442b08c7a95a32b4455e4b1b9662158458d4bdba40a2e2a4edcbdb13b544fe8fa9138a27728f42cd8a5ea2731adc219851b1eaa37e2556d50715592c2e616859d189d2c1e5838b0b0b3a2c5a893cb330b322c72583c59b0b322c1a88dd2ad17a544662928872a22f2cdc2b08b20916b1adc45a511586de19544508299015a4e1a516c1210a7d28a65148597145910a632b84289fbb175435b851b23d62fc41fe8d4e853f0a7c7ee51018a46399287ec0bf2aa123e612388f8a1b30ff44834a3f8b3a165c51f4f4986de3b1a526cf491499435e1fd946ca04348a48104ff39fe64b4a713c0391ade389a861c12f026e346a859c52720190d8e1fe83629fe3102ca364a518d4a46542ec8a509eeb1bcc8c44c439a86501c7ba4c239fe2308c2ce8c42a09f350ca08848ea08f1b5c763503f82262952655c6551955408611782b30521407606480dd0a1d0d8e2ea84111f41043e086810f06c5406628d85ae9f7b3ef40415017825e150280ac14d066d403635d9436a01323a475e43318d3a0cc2800c69d2001401e6b3944d0c0d0cc63478330a00348443004cc3a61e05c2198c33319860cc27fdc5d72379330e66191809fe704642364ff18b32166c6074fe5a3d22f226d5cdab121d276e4ed856113913f861fa89069faf146c5f88df9233a408a0c0c52303013f1e35386d70a3a1a827dec13f017d3ece55a8faf8b362b527d3d54f0071014e02985409f431a9c1cc8d889f334a7c2354389870e0e2406f4f918d3e0c9c2ae4f8d91863e261b78296881b147c1cc812d081a150a7c0c291054a0a527bfd1eb082e2fc2310c14d0c413dd62d49424960708a45814e6f8866555a57fc3d7264a01847374afd95fe166457e4f6f8a4a39927b4c34722613d769018e99a8ca37e2718c5a9222d15562ad8555086a38c25accc0717fe421c5534b5596b2166c5aa4af39eba2bcc7ae8e9916913d765af837316093cee90d825e86c70d8c19b4f378d4e4622778c3990a7d3a2e7788e8b093a12647c64e8ba232128c7c7407580ea4ccc24c84a31d153bc67c89127093e446a76ad383033d3b36a3592529d8b430c9924ebfa8363ad60fe8aa29d53486c10b4aa3a7a2228254ecaa30b362a72752c2c7114123464688ae0842f0dbc10b427b84f60a42751c2d31fe13a7e54e85971541351e3238e708007000c6a34e978006456a587c003161d188600186208c3f000c30f411f8006047a1e0c00307810fc600183f09a9f000c6a74e8780064c7a73dc0031cf504b6001812c9d0b000c9364cab800632aa497c003125d3a0600191549a37000c68d47d580061f52467c003119d399600191909c93000c9414ddf800639926edc00329bd236600188d89b8b000cabb4db780064da26c4c0031d8935be0018dc49ac3000cabe4d5d8006539a64bc00328ed30ee00194e097d3000ca46477f80061dfa44ec00311392afe001904694a3000c9a5495d800647624a6c0031ac124960018f88922f000c7c0481580062052483c003157d0ea600183a891d3000c61d4131800604c227dc00309f5239600194c691c3000ca6848d58006376a462c00327f922be0018906909b000c92648418006498a41ac0031c9120be00191c4903f000c7f247f5800635ba3aac0031b111c8e0018db68587000c1614507800622ba06fc00301bd0ece00185068073000c01c4399800645e21c7c00322f90dee1f489aa867736f405542dd87320b5612182c7249d0b2e1b98dba84b7195c9f842178cae02cc14b419da6ca52aca86414584aa02cc0a283cf07b235720a2c00306d2476401c83592751042e001920b1bbe095430f40d7863a547a06ac04704d207940508723103d034e01982552705031607e932a80eb3cec743407387860fb2038c2eb02424d02037c2351949019676e83b31d9d00ae32b848e8007000c19d401b9f7a3a5c11b8fb68007075c00d800300de00ac768883525ba3bea015c02b04724b7410b402b80060354039904d26aa20d484a40039082035400d93550006085c11c823b1d7d000e06a801b26aa01cc038806f00063aa4014cea5046a3a8a001c0d5003600a49aa8199031e253442088d500ea01cc037806500063b5476d8eb51d023afc16a82cb0122068c1bd871b0f72132447485c12611000e06a882f003600a49aa80c5031e1d54037802b046a3adc0018309061a3a7c77840038216068c03780751dea000c0a28a510e7e3b3493481790af24f2a015c0d500364d5446a806f05ae3b0a014c84101aa01c40378ff300564d540148235260100ae0ad8159046e3e82014c07100de4bf200dc0290056006c10c895d105e1d5431d834a805720bc06980c503be4b7406b8841105e23541c7807500e201bc015801b033a561412d836f05ae3aa477a81571d2e46140cc85c10b863a1477c86ed23160ee432a84171de5096e037819d11aa0b5c77d419d81ae21044178755071e00a40ce825b02aa0b7410b8fcd1ada) (ReplayFast.packedGroup 6 0x80e0bd89e7053e15a40bd8c5502f61ab428d853f00e22b820bdc20302f62642101c29f0ad205ec590829f02f615c4101956b1609080e0bd8df902422fc41ef8b3d26e629ea0bdc2cb040605ec356829f062a1b04406881724061e7c1e389d112ea14cc2ca91f109762ac4a5f44bb8cbe25fa1e3c6ad0d8220343c586bd29da005c9028998862b26a4165c29f0ad215c41018bed078e0a7c0bd82030ad215bc165857d0a2a1ab4360880d24060a7c16583150cbe0c0c32984010a0212ec3df91dd118611a228ac29f02f6080c2b4856f078e0b2c2be85150afe0a7c2b482cb0d5a1b044069203062a02ac62743158ad20c522bfc57f28062aa454085970cbe2ada2bec01716dd14563e98a43141602ac32f8a3f14690f1e14f8569040605ec1bbc6ad14321b04406920329322a3a101c377040605ec356829f078e21d4360880d1026480c3858515291e37e409091f112c225ec51589788a2b381c20288450242372c8f8897f0b2e25ea1e3c6ad0fce25da1bbc2030d5a1b0440687df2406146c6fc853d02420f7c8f8887c84071ab414f85710a2a1b0440692031bf204848f8956b154d05ee2be8987053e0ddc2be887b0d5a1b0440b879f10161e1c406878b24060dbc175941b23e20c5c0fe81092af21954a09817b0a6626520bdc29f06ee15f443d86ad0d82203490191f1102e1e7c75f89810cbe14cc4dc85971389042602586c1101a1fbc2e68d9d2342080c4038109078e05ec6574981932625f64be85611301264e35686c1102e1e7c40692030d7a47c475f87310a66166c4e3487b8d5a1b0440b879f10161e1c406878b24061f7c4c3836f05d6506c8f88ebf03fa048443d853f0a8638641ef9273133e1954208941313a6264c2cb899693a70e6434f8fbb04aa087c9ed8146933f26f42cb89d290eb1ab4360880d0fbe21d44c0856b0a3625e429e840507be21f6939898290eb1ab43f3cb670d8115f635683770d822034901829f0ad215f41658315053e0ddc2be87e70ad2197c56186ad0d82205c3cf880d24063afc18147e78ade15a46244315950215a48f88157062a2de22bec29f0ae21ab41bb86c1101a480c28a857d2ad62bcc6dd457d8ae200942be8df9024247c4553457d880a381c29e81370d36357410785508a2b1ab4360880d24061f7c6fc8bf102420f7c8f8927315b50dde4d4829f0ad22f0414f857106ee55ac5d3437786ee15f435685148afb0bac53e4377853e15a4356857d151e267c36088130fce0ddc5dc887d0c1e45022bec29f0ae21ab42be86c110261f9c012956b0c1e3f745d0457d8d5a14541758875152914565eb86c1101a17348d0880707be145214fc57d053e404457c429f8afa0a7c4f347098e125264509429f8afa2b8435686bf101a480c2be93d5053e31528aac209283542fe3cf93648afb15f4808c8bf0d8915f62be8afa9ebb17548b9457da2f615f44d44e998bf64c92384c6ad28361c2411a94f28afb45ec54d857d0d5a1afc406920327aa2f025bec8a1018a085a43ec637202115f635e83491eba0b5c2be82df21cd15f635e83490d5a1afc40692030afa3a6440987e70c1e2b7c43e8b7d154d3d7614f8a9a96fb01ec8aa4b679eba2032546c645226115f68bd857c94372d9c2cb8b7c8afb1ab435f88130fce2a343078bd50afa1af41a4913914352a3635686bf101a1f7c93983df24b607f42e687ef240642fc4918209151a16745f88a8ea33b0a5c9f48298a2f71ab445f86be8afb15f45dc51559bf249ec7835111a6ce37d486bc137025e35ba606d325124a0f5a2bfcc0d0cbe455200cc6ad0d7e20343ef925b24e61fbc40587870f16480ca0f857f003142fe85f8a1f29322a5285fd25b13d7082410389ea9d8b3b144504d738b3255fa634cc110b3631125edc4f7146d2eee00b8bdb14bd2d3650c8bbb1c222d325d5c663226529f61788a7c8e0316645d5457fa2f6202c35682eb0a5d15f635686bf101a480c4d293d5152914665dc8a19283e2a3a00cc04f1b3a173435682eb23e2080c6348317078e042400c8701272214642be857f1102365c88882a91ae52c665388b19280627fa562cac50b9a4e3c81fc1fd1ff70f7c49145158a2a14f27ddc39904aa4b1216ad02705aa221a44ec0dd1139238e07188e29f2317547fd48718d263e42085c871021538a621d8e2891ab208c46a4f358c6e53ba45ac63711693b9629d903e9c6b03e42d94d0b81fe342a6dbc0351f75208e2eb90d68dbf024441141c98dbe1b7414c81c9052d1dfea1c877e904300d44104c5b8d6642fa44ec0d11139238e02488e28b43069c2d04c3b858e3cd2518c15b1c69169626a85a48e6b056c39a49a1934228c25cdcee51b6d28bea678c3a9247085c49194a094270dcc5094a2b89e645d24d0ca2b145e15ac520499f934215a42b2899e934326842b88b9a9843316c9398c19184146465b6918580be106a8bec3e707ca26e28bcc6a116da14eca41516d8aca15c44e84681815e018a297c5cd234214bc340502582aa4092880c6d711a644028b2d50b18fd3e5e627859918ed0d566278a65171a321c2ca824705e231947cb8354907b020c8ee883d0ab9458658c8599165d44668fe8a58964700d421a9118962b2c8c58a4c41aa3231022edc83506b510b658e8a7113fe557c57343dd8bb610b41f9852907b9457e62a8b791782))) (q (ReplayFast.packedGroup 6 0x2cee3228602962f10441fe8ebd0e1217bc06692db162d2c76379904e96373cc485e823922112c660668b178186033c068929324de2b7258ac4fb09852c26308933e9603026c04b80c3019e48fa57ec02f0062177a57cc755156d092e967824a95ef015c8dd4af590a63b6c11a8ef495930b5c564426d84da5454a5f4af387f60c521f9c3f323612ba68e38d3894833d2c52042e780b20b9a4e0cc271826158c4e04ac985a2289208fc69d023d2b162808e7c816b3b5405a8c16956f0ea425f4ab182322ac4042499f818602124cbc99f132d2ac6636832e95572d345de4aa994b2543452547018e022ea205ac05b01692a0e2cc8b84950316745b7447798062f9423b8bf286f726b41bd89b0816b3b5405a80c70e1d29f606e93f694e729642cc942722c929c65c58bd306e62cda52cd38d18a9293e4318247117913d68b784f4947f30e48894a358dde1b42515c1b717ba0d72511c561189d277e2b489de943b19746424a19a73a27a2244c18109122532509c647142525ee36b86dd010655444bd4a13936a44c24ddc66313fd10e686784391376155a4ffcd4b226d233e35b88cf0c6527ce26f850c93ab3fbc8128f3093a7477443980351ef9271e8608f6f0071271674882351d250c8e35b83230ab924ae49589c508961114878823b20f12716495903504763dca4ddc0db172926e601a841889eb2f9427a8bfa83f707ec74b8632932f26ac27a89ae910322044cb499f89ee13cc4dd44898912037a4cac9951dad266685281591ff9265e890911f1e0d265684f84452145264e4c993071da208e48364993a12a39a4826498d80be10624c0c5fb23d925fe8228f7904d242324bdc4c3277925e613a94bc92ef00fc01e800e92d73bb4799864b1e51259e7738f1b0c963c5247ccf2f1e4e192c77548ef97d20a3a440c8811e0a110c7814881888e3a6a43ec40b0a1121ee07d808a90eb3c2489784452245217e06e92ea86474c4c191484581fe143a403cf8317551f9e3af82408fa7146c6fc86b317e211547aa471d8d76052c71847099ade402232fc411026e387a297c8bb08162c5a216c96b0b2e259a1e3c57113c10dde0c393970e450dd628e8203079a16421aace63119e36221a8c6ab16610b56450821705624e7a0bdc185007104ce450924f264a0f5c0f5809b00c20f346ed895d12164f9a00cc807003204cc0bd91f5224d0b2e28093d6841716a46a185230fcd04ce0bd81d106ea1f4c00c817b0d7a04cc8fa8ac906aa4ee458d82d5110e0b4c4ff8599140504ce1ba87d3003205ec362880d240604cc1bb801704160b2c2cc852e859729c49968ae6841700643e98375026605ec1bb8017162a15e4362880d0f16480c0a9820b0b3229d41028a02841727fc57a8a7115ce10b410582ed2676091c1a8810705950dde58a836f01663a0c7bb83770422083c9b6803886ef1b1440b879f10261c2c4508ec5058e10047598afd09ee0e7c57b413380321b14406920302f60f1c2058133002e4d9c70f81fd06ee164c297ca75265a2baa1bbca73265a2ba21bac01902f60ddc1ba91f522c2456c58c8d730e4d0dd61bb801902f647d48b08b190b9a35cc6ea42cb824e0dd416543778fa600640bd837723ea4584843915a86ef47d4362880d0fde1f7c8b085cd1baa40fc939435595ee158457a41099612529a00cc80706aa00640848ae10d5a1b04406920310161e1c384949914450d560848016826331a42ce8130862f026c14fc097246d042600c86ad02121b04406881724061e7c14f8ebf15c10a7e4038019053e05ec8fa813118210a7e0bd91f50032166c2ce8c4482631664612410982f6074400c817b23ea2ef42cc8bce8033201c4228019291e0a7c08486ad0d8220343c583170b322eea00cc17b23ea0a7c35681090d82202c406878b00320ddc09883550a5e0bac7c9413182120a7c42283770b2a05ec09880ab0cbe293a1bbc17b02120a7c42291f50d5a1b04406878b06ee02ac8af43778cbe290a00cc6ad0d8220343c5801700320c5e00b86ad0d8220343c5915e853f0424422817b053e523c18b81d106de1b5c76386bd0de90c5e35686c1102e1e7c40692031d7e317214fc84502121ab436088170f3e20349018ebf053e2b6a178c09b012e0a5a00cc59900322e149028a5880331ab442f801905e10a7e360880d0fde1f7c43d410982f607440bd91f502121ab4360880d24060ddc2cc8a9329322872084c17b03a21af44228109291e0a7c38e89dc853f1ab4360880d24062a3ca0d81fd16f904260bd81d102f647d442286ad02a61b0440687ef021221d442f8ac482132a3c17586ad0d82202c3c38317101a480c5478bb9176e4d04a0d8109053d21ee2e691a1207e496a43ac599179904c629189d502622aaa422c7d3100f07440bd47e7a80e4f1a3e9c17b23ea30a238ec65506de1a9436b871c82ff3104a8c817e8ed736744408d9705521daa35fd25511dd197e35689f10d8115fe4f7859913e515f694d8d53053114662cd8b608a2b19149d744bb84863662178c6ad0d8220343f7880b155a2b14055840d05e223e429789ee881b2a042cc8a82878f22ec85b840d29290c56329934d2a950b2e6678732853f1ab435f880d0fde480c56285990a31080e28e902b127105ee14f817b040626342b8856916022c745f891392ad60f7c59f80271675) (q (ReplayFast.packedGroup 6 0x4fc1a886bd069626dc16f8b848d7f1874438435183a230a2171c13f05c60d4435f836f0eb210149d883948d7f0d44ab5813f05c61c0435f475985c630a2380c13118460b4444346bf8262308c5a692f28ce305347a8435185c651e4171807106a236dc35f851d0dae0e9429e43518d7a0b8c09f86f506a20dbc8238c0886a3005c1a88aa90d8a204c539859d26f61c2c338870086a31af44d08ac70eb20d4475142e3906655ac35e8071106647d409f82e316020e541fe84110a3637e4806885285c71af4038883323ea04fc35d8bf1203237e48f58c4307fa5244097883b0e1e214c017809b0186033c9558ce7010a0b8c97a8083162e0c6c1938a9090a70ff435d86a511d235bc555483b8db20094384483380e2310c181427b84f64082263c0e7098d1f6e0e889b687e3146c1f8475994b215946a542c590a62bd4765413f827e55ac16243318d36435c2a043239e6a2cfc41d8d5924dd04fe19180710d7a0cc41b681d70eb219549f589fd10de10441fe813f012e09dc483803312551d6619183310d7a075c03886a5002e48e43ac81cf10662fc435d8df908220ff409788e9120e35bc12f8aaa8eb31af44fe43b18a360ff480683a588220ff4384433186620db41d28655053206646fc43a5864601c40e781d710662fc435d8df908220ff409788e91ade1c247e386dd240e51348e043a18fb614f2198c3230d7a075c4fe432386da0c8c03886bd058a0e9432a82db10de4fac9ff841107fa1d64903813f012e09dc474892b029a0cc41d08f5c86631a94322847907620cc2495ca37007241fc12f8644827f19549f582db27fe0b6414b813f0c8a4e523acc65527d60ff4208886f0d4a1b5c6db92550a3a28dc6c48a40874b0b14191807129120e949de83b727de522491786a5077a074c1d58379231252745928a6f0a790e9691783a50a3a0ff429e43a58cbe23a452843a181060e9433642c583ae30a209fc65506d60a5c04d85d50aa21ae4352930b07fa0b1447493291f8e481c09f83a086730ce47a6455d8b2251042c6432380e21a943ac85d50d720db4191865505220a642a88937015a4a6c1e783fd11d23f1ca48855d0cda3af22aec3bb074e020c44143cf8d72538c20a83cf0796502499495470c650c8e03887590aba075c2ea86a50d7a24ac4e393eb0dba1f241c1838503a61afc06f851b086e0cac19149c780e21d642ae81d7002e073c35f87da925701c43ac855d03ae005c35e85090baa1a9419c86c5101a480c35f87db27d61b740fb81d30116146c8b98bc90a820ba409081370e1210d4180913b154e066449547dba89a10441fe86b90baa1a944748fc7292247041b181f704bd15762ae81d3039e022c5c2455d80e21d642ae81d70a1253d419c81d30116264c30e870726f515762ae81d327fe2e122aec6a500e2075c1b68339289a0eec60495550bee3cc4844823b22110b1636c82551f41097e17a9002843b271c01c869f086a15720fbc6b9043a1f6c12f82c51e7607dc8d785492ac11d6603886bd0eb20db452d865505220a64056809b072a0ff4474886f2652191483f93af0d1e28dc8f9901494b729d435e80710eb20db43228a5b0dc64fac30083310822073c58c812f022a305a52dc6bd0eb20db4322807103ae275435f8a6f14b529d635e80710eb2075c1b686450d7e296c53783bb13a929be36e83fd082217cc8044a5b96761a6c86185409483191483f49d58d4a180434a86ec8eb31af43ac864522291d6635e8a8d03ae005c1b680710d7a0ce4284864522d2265c32291092112290492b8a5b04be1d6459d8f91064208d485e47598d4a4794a4585f3289a275460b831f0636053c8ca875894b7008401994e31a3529063228601200e3e441908b1a94070df48f94331866218021d0c3a107620cba4fec1cf1369042635d8c371c1101c600c807103ae04240388a41003227f40eb8a5b10de484c1ca840514de29d4406920328ae4cea437c65506da1a9436c886e93fb01c45d5810900e229045d58a5b0cbe55ac00b801906da29bc53a880d24061e2c99d812129ca05cc501859b1622557c4fe4a039666557c5014a758d8a2cdc2b58b0494df2b942cd8aea94b729bc2cd8a74948301c45d58b0690df556cab3839507fa1044483825505220e84517480ba61643623c3c45f0b8d01c60388bab28f10e562a890d7296901c61ca8bb90d5a01c470c439597721ab4352886f0caa0e5400c920724621b04405878714823dd46044a418d2a020c2a8907f06e23544a79866d26064d443a84a378caa17646b780ad23a90e56437836f208e28dc32a80190d7a0e541b783bd039e0a6414888c3265229021cac65524620dbc8239567030e0e549f594e30d9e187c3bf4a41877a0eec5484a378dae195435291d7003121be5dc86ad10de2eac520859d0b3228da523ca470b32296a5dccab500322ede0eb8fae973710145d443959b6e484c0c3896d0aa210241fb884d02162e6c472825503820dfc1ca4bab83ae00625d4c63729e92e8607c82988def1bdc3c14b85a0e63c1c11d90e696df2a9c2798ab496cf081443446718ce254345ed49df8ac2277a13dd229044a09ea5b0c6bb0d42156418f8082969b0b5c4434b3f8c6e4564a7c4aab8c8a49ec23c917895531b14409870b101a1fbc5548aaa963317bc58c8d6e936f45b45f68569136d) (ReplayFast.packedGroup 6 0x1df60fe879f15450b764fe812126761df490192f10f320b7466549fd81660dbc9a4819e89f7195c27d89fd18191bde1689499040a1bda6ccc63f226d35ce2539193075a32ec209952d254a38626aec6a50c0a1b7435045b381ee16ca6a9c5530ab6149c3954d4fa172440c11c8f2a9a73185c160920c94772acc1028a3a92d3161c4b44d25878a127c2409339014533be3558eb92841333e0498cee990335bca364ad9820e160c2d0481ba25e3e54874907504d6206a531ca6315b208244fc4a6395b2298a579c6bd15e601c2634c6a51c4d317636b8d430b522dec42785c698ab146c359843997e214fc1fe84391ea9310616882212aba526250fc2cd143d30e61688a1e8eef0824a7b87770f021f84a57867d2091287e10286ffa41e1bfc6f9499f85ae0b4450f401d803a267a61bd53d2326171a612c0f71aa1308e108820f0071263e1a086b5069526264c78989163e158c59a4a199362286260dc91702a11e9e0368095099e4b0221ec4a307df10f438f87a7257a0f0c19483ef0c124202608c6e3098527ae4f58a95040a287a605c4632899290e31a907e8a43290c1028aba816b386429f85430a4202d2468c72711a1302604b809d097d28062a28a0098072c7c2cc8b3497f7194c9c04bf38a360ff42088d4e9673140459c4ad38a3614f41ef948f1bf231d40908ad30412392a4c2c98515a6158c560498f9312263a2a5c54b0a8a471a4b1c2d105ae258a5f2c15b25fe05647d14bdb850a0b7a0aacfc51dda0554802426d859a09b25e9c0dd28852f469cd8f5a979f4be496149b9803e26e25e6c9a3276d2f26205954a80a7021409e8052949f10cc0a58f5892ab293c4aa4bbf81ee49ba5ded22705292eee12a825e9773198c3bc4ae588120fdc572884c8ba7174c3264bb7a45246041ad46718d4a1a6c34a85d70ce123569d7803904222352338c6bb11d219c401c4ae5829a2b94742822e87331a6c9858398976b4a6c25e4b07960e451212dc6d704b504b6aab842b02592b9635d8ae4872b102c1ca4b9b916a08a431b84330d4a50c4a02862110992e1694b80de946b1ad451a4b3f8a3a2cfa5a6cb071bc52cfe36b86a728a2529259dc5ef0661100e201874a965718fc8384b1b85be191c8384b1998a6166463e4391a936034406780cd013a02647a086db0dca11ec73f8390962f085c45083df056234449924b11840e08242bf4b078a36450c7434af58d3e0bd45204961840e08244b04ae585ee50d2568c14f036a4fcc7064ac7a54e124a501c295053207ac5014a41880e290255cc1370d9e1502203c137080d2abe640859918ad2aae26c90c7120d2aa6569859915812a7e5df859917a12a36279902894bf1af454f848315a127765958a5e939327744e44a75aa622b52039d57300e529be04d80970529296e94d817d01f703ec261432fa3e64ca41974a518d3e0f02520cfe11ab928de02b841894530b8c00c4a13815e4de24fec0af26ed277e0c191da93934f745da49b193be53aa438d3f50e1d214e104863085c7075c42982e310e20f7c40687df24e6266e05e85ea8807461c3a842e397e2214c1b682e30166100c1d783ab24d6493c450918b1b2207ac70a8d6888070db442981cf24ae074c0e282e30cae02cc0eb86bd0bc20d1c5098871101a266c1de82d90e7a2fa48f388d9162a13ec20183d724de138c33689b1231618fc709499ba4ae02cc2f0924f1142090c0fe8f11125207ac1278039033e100c0b9935f1aca266a438c6c50d821ab4438499b8fbe1e2c92d8ae10c62369c4cd8b74938f24a473d49bda7c229549fd48d9a76a2364a1583d685c7075c419859905c6292a4d8d3a10d1a020c271863293431af4a76940312fb25f42b4856f1571214e4d088530859268621681fd25c624ae8c185cd15c124a601b93a28e631af46058730906720cc56a48f1836e054417d887690ff08542164871966e445c2b58cd7160921be28083ff0b8e14f42a1946f033212f2429c1fd0e4d20ee1108ad68ed711cc3b54833a806297a3fbc9bd13920f8c4d8437ba2fa0dea244c0310911147e01a90b284bf177412f44d98a3e21fa1bcc4d91c8902fe36b919901060de405f81910fed1d6636b91dd06f11c0631b8ff2859f069c167457d9fea3f5a087c2fb021d051604d8144885b10b4038857d210e51522bec42d210e01c4616857d0b2e49fc632457d80e22c2a216cbb715690f3e557859b159d0e8651e859d14950c8e449931a85cb2cf45b38a6485c7500c561413f894203ac7a340c59b2636e411b8cd0817b082457040a986da5552038c6bd00e204fc171832301521754985855107fa195458088e920c641fc7ae836f0afa306c33640a9818a0b8c2ea83230aa21954831813f00e21a941b794e30d72467402d83cf082a0a441e580a905ca02f4115863286a30dbc82340c585c6175419185510caa418c03886b9027e1a9436c82f306ce349402d8297018a0a62191c2e306462e6c09f807105c60c8c1a886bd06961c04a56836305be146c1d0809b012e10b448289290b2e23c2216ca290ae210b2380c13f0d7a0c8c1a8834b05be2fc4a268b8486c71a9436b92550a3a372c8a1836286a347d4191c2e30e020d441914701827e1af417183510baa01c435282df06960c0c38094f5185246546a185a9280e1afc9e28d5901162a42380c351289a)))) (q (q (ReplayFast.packedGroup 6 0x98c00b820d1cb21f743f287d90f0a45940c1920102fd060ea4c80a882ff02a4708817b95ce1664575417385a2081ca8d40a982f6060c552817318522774054857b02fd060e16e8173189a30a44ee8657015205ec90981850dc21a0c343832f076e493c4508183265207ac10c8a1306a647845398e7886a71a1c315432f8166195c1b681c5065e4a745f4432f94060efa0c2c2dd02e6313436b8c2913ba195c1b695550776061434d869d0d1e0b548e3832f077a493a0c2cc29253a05cc4ee8c290cae0b7436b836d2aaa0eec9098c4d030a02a40bd8353090e148c35d8181122e0b545f48a13249e4ca431591e114e644da1a9d21305ba2774614817306a61a4434f852b06e622840c08be886e730a44ee94a10dae05cc6ef81eb03022fa49274353a9420f5c9098c4d0dae162c5298be90d76465492788a1243604d403080c907e60d4a16ec17318522774054817b1f2e0b8c557425b95062dc20bdc25b185205cc37886a306da293436b87392232422c0bd8a470afe0bb4588930484b730a40b9825b1bcd05ce0b98c288387067c12193e282e705cc4ee83a306e616640e18aa5153e0e5458f8aa905ba2ddc6b2851918a50e560b981c306e616644ee8a9f07462aa41ca8b8905da0e8c104930518a5070e1b989dd074628a40e183fb03fa1c9ca1788d10ac625f21fdc3a30b320fec8438a8e87f7228416383fa83872724848872703860fea1b9c17313ba0e8c2898a29153e300c1b98c03153e2a941d18d65155231f428cc1212a2647c40fe920311421e649e8451382e62abc4ee85190a26446a28cc3a306c214640fe88a11bce243c94e87f48af7421c84845198e4e2b52289c9dd0746144c843840c8a2705cc4ee83a31bce312428c880d240615ec2898ad48af7379c50c85330a624cec01385638a46052c52f45198d8a508450c870d1662148c527451385da1b149d9877d102d0fee6c385bb1c350e8e0698f96873722841639492872b54145528d65121e04841b8839b10a61e621b9cb8915520b761b982dc86a7187c60e803882e727740b982d7223505ce6f38c2924262df40698f11125205cc01c8657142613c46c3911a82e730a4069921316fa3c4449481fd02e61a8c01081eb03de07b492782c706a629cc48b9161171e449a1a9c6a3220105ce6148b7d0612484c1d1839514e2034c1b789291e222e2c1fd80391c2a05cc1a9878d0f0247ec80b915515250fee909830907460e540fe8b8b03d6493c163911b108e29d21d1c0d306de061c5be8bcf1252385447243958b320c24a2e8a7522360b745bc43939642166459b43518bca178c0fe8b16866b0cd45408b64866b166428c42cb815a0a620e1c1fd1d4906160c182b711b1060e450905f249d02be057840f098105ee5058599141d051620789168267085416f9070821742fc401410991d20cd2069c0a901660dbc32a80d3038604249979325097e30241fd810b033e2df41078c23030606140bd93e701ba4d54927410b81a61954084932507f6302409583948213034c0e88e8301520424099810901a6074474193af11aa034c08480b306de1954095819f022a060c0c2919d26be100466180d303a23a0c05480b306de19540b5819f16fa308c085818503064d7c20093b7020203749ca924e82672df4085c0b306de17ec611936d26bd042606981d1015202cc1b786a5006a208c1fd85d71eee52842a884db0f22042439c83a30de9042636c8ed502d619b2069c0b306de1954352810901a600dc01a802307f63ddc60694a123460f6436c856281a70424059836f0caa1a9406984fd234649ac8c740d38166195425f8109265e302408584e309ca139c24280dd059607540429325038e1a9405480d306a217ec2fa8bd3249e15ec09993e7107e0e4c0a2834b1b121fcc4ff435181522df2069c0b30caa12fc084932f1812042c242932508160dbc61191c9137a085c069819e821707540e3836f0caa1a946bb95550b86242c0858c232731042605489a30a2602cc1b786a502121bd4845918b06a2463482e945929e2554401a8563a56a3b52084c0a91346144c1d188230211144e1eb80ff13f9042674183950152268ca29945902110e8e054863b276e3a645be43958152308c5be4109815202cc1b786a5030a14ac485819f1a1606d408886b3264a3d6c35085f5114102a6059836f19960e8c1ca8211041e17eca50932509b6073c0e981c517d2037c927825302f6067c054803507b24ad2054c36f0166332c1ca8211041e0e8c2fd94a1264a136c0e28be9249e074c06f825302f6067c09082bd05720aec0eb81cf09e217c40fe86a50caa00e49af94590222043409780a91216096c4e690c10776167c08486a910e2144c2b189b12265158e99284f1294211cc2e98c8c8a2731fc2898b4313ca314c2b1889a8a2726c428948719f0629643608599101a509c9018ae127b22cca0bdc8711eee05ea1d7c6d9277e48521cacccb016622841ca836f0caa1a940e78d1f0d2e1a3434a86990392465c6ae803314aa067a1d1cccb01660dbc32a93af104623541d1801f23aa27541d7895c9997027406180d103ae27f21d1c1cf0d4a19548da83a3249e11e468f43a3839e46d4059882304224ebc352836f0caa09d41d180dd05760ae48c78739077630524fec3d72942100428843a38d4a15ec9ca83a312b9) (q (ReplayFast.packedGroup 6 0x63c81781df0e5204340708f79007a038c00690a30706392446690a12332429c2be8d2514aa427206ac13f1dae26640d8800d2146031c06a850109fe20d467a800d2146170485385b7027e3b5c4cc90a502b63efc39480e11ef2038c033909b164a2ca41538145828a16348d3902f059e428206ac13f1dae2664852815b1f7e1ca435d810d036203847bc80e3001a428c0a980c71a7e063c84d8b25205e227441a8845211a335c06a824f208904fe00690a304da045623290a881c3122c070400d801a054c461800d01c305ec0cc8fbe801b038400689991dad038608a909d02a6031c92e400d8362045484e8153018e00340a88b95003e3efc07090a502b63b5c22b808481c33de40d88153001a04fc0a8802d03b2039c84f806d0362054c5ca8fbf008a06dc8178151020600cc197909b034a34b484682b111e20382197c1b102a200b41d58a7d0fe9003600690a8856f0adc273872c801b045484e800d1f7e054c063813d02f705ec76b400d827e045484e8f7902a6031c854813d05ba0b2404c809b013a40bc84690a11dae00f407384f11b1a003438f90ab257a225c84f899511cd0b7676b803d09e20f341e590a1213e26546b542c980be33d4084413f822a42747bc8153018e497476b803d214a113c0ad8fbf04b204fc854425990420f2c8508d6b213d04fe0638153022a427492e8ed7214a056c7df89990e521aec086844f1ef200f409f8455213e35ac8508ee5030b02746cf8da1030904fe6cf8da1027e263429d8a91044f432c4e3413f8bf62a4208acf7909460f7c2788259027e04540678cf505924d5208ac1d91dae019c251815319ea0b741318d410e4a1f1c40e85b717a20b641da83bd04c6350438d909b03b2367c6d081c517d2045415382790dd9045684d80e7011e054c06387b9044e06a40d290a71ffa40bc2728115036e25347ab82f327050b760a98cf52136076476b806701ce023c0638cc70e361e8417093ef05360ac415b87b9044e423485581a9034a429c3118ffd205e428408a8891036d0b2684d809901360274760902f211a12f41a788a8827f096476b908f1ef20b24251871f10024734337826304ce411409f90aa85933b5c1ef8153257a2a440bd8fbf00ba0b24669909f1332152495a42c99f7e04344cc42599ef20964854426d82a605fa12cc153018e022c22e90a50772427a0ecc4cd099642ac55f90a68307128c7a3417f818e022a070c08f04b2551c13190ab01420abc9bf40c7818e03820bdc15b2149051616490a4818f03fc8518183213a031c07b8ed72ad21c44930928b19a6427c2a68ffd028a0a4c84d902f2ada09b2063c0f70306427407f90a31dae05fc84f8cd30f5a4b6406580c701921d547bc84a302f505fe2a68998828b05140bf80cb018e03243aa8f7924321c4494581d91ffa0a4c817835703a64f920ecc145064a045c67f81d91229060e06580c9018603dc41781828593056c136c18f1f7d060e76b908f028a2ff454881ed1cd905160a280f11ef1051607b8ed7214a038407f90a304da42740c18999077205120c1c1830186032c07080c9105e423c07b8ed702fe227c131826b04ce41146d1908c84db060c06180cb01c20324417908f01ee3b5c0bf826d113e098c1358267208a42340308b270bf642a2136c0c301960384064882f01ee3b5c8528d9f1b4226640ad8fbf021a153c2a38b6d030b39ec5484183892e038407f90a3093a42842519441213905ee06180cb019220bc84782d11001038607f90a3214e03842dc90a481c303fc85190a702fe03c47bc80f701fa3b5c847803d01c242840c182c9098d038607b8ed701fa423c0bd80ff2146132c0bf80e1030a13e43e18a9125b220041318267027d061607f90a30196125c25194bb213905ee855817b0309096e95e95a4830b03f484741839dae00f4033908f011e03fc85184cb02fe0384064849d098e13e413182670f822a448468b4f044e46dc8178359213505fe07f90a3214a113c22484431dae427484f90a901f2225c847866f215505ee07f866f214505ce593908c828b153484f413f9d5e4232057cd291a4e1bb2054c0af0152098c00b80a922ca446c53a8a1f1e7d04c61b482f3030e243c8ed8371048609b2057cc29015e05cc09840af82f604fc9dc85d51bce1a9490980a904c6051491080af090a245c9db932e815f02a413192210baa194c3529213015e245a0a2cde7027e17549dc86530d4a05ec90981310c0a2bcc0a2417b872602a40988b6714e905ce7cb908714e904fe53981310152478c3fe880f0d8a5084598413182622aa40988aad06da379c36b8e570ca604fc09880a915c205ec2cc8173159d05ee0b98aba827f04c40548263002e1032098cde70dae0db40548263027e1a94098817b0de21ce400b833482f702a41318017171104c609f8131163230e405441319bce1b5c352836d01521bc439c8c39026104fe09f817b0152098c00b8c3904b505ee6258c72827f02a41068263027e005c5c49287163104fe0548263002e05fc900813f01520834a9182d12a3605ea09fc0a9041a060c893813f0b3231e4a4c82d10f06209c3b1870b07be0f9c120867717f201dc278863908e104fe0c180a9041a3114a4c82d10dee1e0c41387e30ec61c2c2f282410cee173c27b813e830702a4131801716ea16645c3417f8152) (ReplayFast.packedGroup 6 0x3efc00680c702c6021402b909d0a86540a093c115001503d668291d11235028e6d08d9f018e028c25484e30a222dec8d140e79dae038c00a40a389c61432050c0f5008b11648544015a14a42840048fbf1dae00fc00680152146113c03e87170f4a16e40048fbf001a14cc2ba4015a14a3b5c06384db002a143c0048fbf007e00340224015a14a00247df8ed7007e003400a8045892e12ac2538f79213a113409e40159dae031c00a8011075a3054ac0845305ce427c7bc80a104b240ba00ac5b7214a00247df803f001a427422685351749002e10d800b182a002c847821b1dae00540c18061001a17ec0ae881904c6099c0b9400b8436057410d812704c63b5c00a818300c200247df80a3020e40bc04c81051ffa002c08190a301ce011400680c7027a486424b849d0e2a42841e6892512d207ac853908d09960adc68a90ab213606b4667421b802a060c06388492151060e8548183002a031c6a84183859e049e76b800d02ba2062051c01500123efc022800d03060f340d380a31dae04f490c8819092e1c4c1319241024e14b416e82cf00c2086c20a85fb08dd0b760048fbf008a003400a8183034e028c76b813d092e501a167c263013e031c54891bf12fd028e00a80c72b42028a153c3cd1e1a469a051d0a3002a42940c181a700123efc022800d0146125c15381270e761f44a2090a70b7215d2153c183002a0f34051849700ae14b416784148147428c00a818301ce00247df8045001a028c38f8737024e14b415382cf88c642a20c1d0a5002a428c0048fbf008a003406390a1093a060c76b82cf08764ffa167c015001a00247df804521464294850849d03063b5c0638d6b2b42427a0c1c44f02790056851909d002a11248524015a146427400680091f7e4294663871f0e6e039c29a8caf002a060a164c09d00123efc022800d243204f424b91a712d215e401e902e83e30b240f8852303221632164c4af28810a9e7158f7901ce0f3484f84c9018e015c0428163001a031c7fe855b0faa0a6c9288f13205d069e21d83cd018e069c15383ad21450a9e278843b00123ba40ae41a78876031c25393ff02b900f60048fbf020e1c4438980c125b205e406381a7034a429c84d84e510821fd401e429d879a015c2308f1c84db15e48c940a189b616dc04e80091f7e031c0228b0f053a02dc0d6909b05761fd4846908f04ce0284852871f257a246c136429da14a1694136d535213909662db90a503b300247df810709aa00342d08579232642740dbc91b0d8e32ba0c2c4b90825057e24b849d082a016c7bc4067889a4292004c009036d012622390a4807b4234506908e80132c4c76b803d00924274004800d031e40bc3a3806721460b740ae813d092e127424990a082bb428c0ae8ed680cf074407180670b6e00342e09193214e429485080e1059e160c84f829b10621374391415d889e4292024c04901c62c4c76b40498092429209fc4dd14f10126063813f1ffa063c0ae804900120034226813d1a0e238c24b90a32142136c2e087290d763b4c3a391a70aa505760c68ed6827f0024024800d02ba1ec4390813f0146427c24b849f2142469c2bc818f205e068c262415d801a09b209fc8fb1236428c2e090a6827b48640718d02810f49849458421002a4bea039c4552151002600480a880a741644d94009827e428c0398ed7214a04f40048ffd00a600340c7902f0526473c38b9219036d01ce09e80c717dd014e0638449089e427476b805f010d002609e90a5027e428c06380090892113c84e90a91dae14ec0af80528013429409f90a30012427c09e800d0a9a429c2dc815d135d002609e90a5027e428c296800d0886146c004810d03b216e485391d303320574394854f1dae3de44168073007a038484e825921420b240c24009827e428c09e8ffd0012474c76b4009801a0024136d1cf0526063c81741d9a14a04fc8518443027a14b400689af0aea057c3d280091dad04f6854843b214a04fc851852d001a031c6cf851b19ae076484f8db5026e04bc5f8813d07ea3b5c00491cf0f4a15d42dc90a7033206d40c78f79205e038414990a11ffa0274249896d183501ce6698049094601ca0ecc45517e105eeab48499078a4ba4389413f97e204fc063817b09b6143a0bdc17b08c23b5c09f80c71e3e427c85290a1001a03840dbc1991ef105ee284813f818e04fc84f84dd296d04fe852800d17e212d41ff84a71ef242848e98ed701c3111c06ac3c9099e4c5c90c400d818e054c00690a3027e3b5c852899902b606c47df87290d76035407081df240226d428d889d276d03866d0800d214604fc76b8999214a056c7df87290d7603540a9810d0336367c8d18145031e1d1c2e090a70b8a40bc0708f79007a038c9f08a55213a3494850884f1cf905162e285c117e2146c259889d1f15035609f8ed7214a056c7df818f01aa423c09f8ed7133206c400690a302f613fc0638145103e423414e85c1214e16dc852815b1f7e03847bc80e300ce054c8178747059e42844108ac4828b0034851817b0b82429c28085b701aa423c09f8ed7133242940ad8fbf0e5203847bc80e300ce426c5928b29054205120bdc153001a428c09f8ed7133242940ad8fbf01aa1ca435d810d02f62c9444e884519ae093c548417b827e3b5c852815b1f7e031c0a989990362))) (q (ReplayFast.packedGroup 6 0x76c054405385be00641a18ac921d1012e8da8119116a014c331804a80a7015408c802f013649141b78655126e0a7ca9389210d3a2e7cab18856809746d401a8119116a01540068d6f190232acab5804b01524884a05845b0232350c0299199279d014e0ed801906860134646404b8d4a015401a8d6f0bfe55ac233842b0dc61b7402a80390a96171c05440358d4a003408c88b5006a012c029845700aa014433183430099014e02a845700a20064646404b8d4a00d42fe8405009646d2028c02d00661882026c0490079012e22b8149275a1a346c091d701510126a6c9136806b46d401a8033005a0fc408c87b5116a198c89b9131223a296429a81691fa501167c18ac921d5005618b88e8801b1acc005ce4500133934054400180160004004807321390026852800b087600247df803d1dae00fc00080152142003429a817b008a428a005c03d1dae002c84e8067001642740008015214200247df800d018e42942a18535135a012424b81d109320a348514049801a00240058fbf213a429429a803d002a428402490a7078a3b5c01f83ed0f461ea43d0871909024864026902e8093002c84e803d1dae00040048fbf001a15342a28171214a150429a844d1359002e025800b0092428c00a90a100020f2c01e8ed7001a42942278051214e16e45f189af23ea057a028c049214600f476b90a5089e012c00083cb002a4284004800d0a9a15140b889ab0a7e057a025c03d1dae012485180eb002a428400090a9112e42ac26980091f7e00fc00680c7092e4294227807d0e321f1c33784f9211e16e485381b50a9a13a40b8883500a5002e024804b00163de2025c009009616dc00a90a1000242a444b90ab09a63efc6cf8da1097235240c885c3205e2b64853404b8092428c00090a90796005485080091bf24b240af8b93082601c461a40498002031c26e850d1b42367c063800109ba005485090a9112e42ac26980091f7e125c25980491ffa153485385110b6e468c56c8193205d0126063800100923de40ae803d1dae038c0048fbf007e00340d58f2320361cfa024c4b5237100f60008127000200f422e90a8807b00247df909d002a428401e90a30932429429a844900922ed45f040498012150a01ec001007a07443e5403d8002116c0bf4001a13e000401e8049022a04f2024d09f1dae01240048fbf007e00f400a90a1213e0f240368095001a367c6d080d511ce3aac7bc93852482064438c902f1c82041c07486f9024a423c0ff8d1d208a0164144403d807a000484f843b027a265201ec00b1ef2428c000804b01d600f2025c0152142427c47393850e32002c7bc800100123efc0068e41007b1cbc76b4001a13e00548508ffd0002021c028873f256e11f4473843b007a031c0be904500961604817404b80da0054850809500123efc08283c900961be40048fbf0096490496c800d032204947bc8201014d02861ac91f280a30054850909f1ffa000404388e708760f24267803d00123efc082806d012a0034063838b16a60a4cab68309214e40bc84d817d208a012c028847f0f7a1bf40f28d9121190146063809905860054028408780123efc082801521420f24267800d018e1eb43d892b7239e11fc1c58b53052655b418490a7205e426c04c82c300a3364482c403d9ffa427c00a90a100123efc0068ed7007e00f402888e6807b3b5c024909e80033ff400a90a1213e000484e849f007a3de2028c7b1270a473c38c88391e4500f60048fbf020a005485084cf001a064481790a5034610fc65780870e6500067fe80012146125c84f80c7007a3de40288ed708c227cc2ad4051802a428400680e1214900f67fe800121460054850909f099e00247df800d1b3e36840c8902f034600f4847921d1dae00fc07490a5088e01f40438710807b016c1448d1c8003125c0048fbf020a0054850909f079201b404a800d018e127424c8f79213a48940c8902f034600f4076908f04ee0a0c852908d208a00040f2850a807b068c0048fbf020a427c00a90a1007a1cfc95092690f4e05e414d8583214e06d43aa84ed21560a8c154908f04ee423201ec1a300123efc0068f22802b002401e8f79002a014405080a3213a12bc22b82a681470054051902f0182429c0048fbf020e00f47bc90a5001a32bc399928b1a0a1cbc7fe40a18182429c852909f00123efc051902f020e00f47bc800d036e07c484e40158182429c051902f007a3de48528473018e005485184db0956028484f957503b10306004803d1ef2030425785430962367c6d08d490b8602a2060c0e7213a161427280091f7e028c8178107214a00346cf8da1195e1ccc06093bd1b6e25b42bc8179016e068c0d287351ffa426c76b832b0c19039e01e81f11ef1005676b80eb0029028e01e804d83223de201ed0a5013a00247df800d01463b5c07180f5213e111c90c804d205e28c401e800b04da4272026c0a31dae003485280f5213e111c90c87170f4a1c4c381871124c211cc07390a700123efc2c3800b2326427429a83c325723a3c2bb804d09ae33ba07ac4730146039c8538ed7214a03d481792bb001503d61e980e300123efc51882c9034e4272051c0f50016116c05191dc824f031cad040f5801203d484e829d001503d684f90a5024e04f47fe80091f7e03d4005815d8f76429a09ed0a50012) (q (ReplayFast.packedGroup 6 0xcbe35b8b2281f33f4463080f8864703e41914233846208cc010951080af150c02b8ef0864753b47e842e7803e0d1a16ec43d1a810a960f482a4858720541ae408b928a194c04542b78646507a14fc893266905462fc86408067513414f401fa4560b9c1d3920124560cfc3598b230de2223c1b6832f0d9a18d416e81c503ae0544019801f0a4e2aac20c82b682a3054416180a8865f1bc444781d70d661b3431a8c5b0151045e39581172181006e00d899285cf0b9c900922b067e1bc435986cd0c82315402642cb8caa14942938c23059600e2173d20124560cfc49d87d300990b76a678740859f230c64982988593534c3b742c38d661a8c5f8851b1bf246940c781052aa90b06788824e856f14f405442aba3a603dc66d808482af421c570402985ae269200dc01b17ca0aac0ab80288037006c4e2823b04723ed2155cbe525f90aa628d8f54854f302c14fd27b0a850a769968b8a851b496c57042898ea2034c16f427787ca2a32136c209130d08060c3820084b316dc05442258a3a063c2ae422386f22fc40d38c54843b07f4090936700e1086e9a78070840304146e54051803e01420ffc6d7075d07ee0d98ad083e70cf41c841f18bba2c0a0f2c5d5148507661e984e328b2255a0e1c6b7043906de02a8ab0835717740fd41a7880a0ec20d1c52316390686a238b14833b1cc44e0418b80c226020c4c7011751060e29186a30dde3174924417f8b5a36b48bf417d8db62d320bdd33b03fa048402d417981a601c20b9c36f27a505c610a907082d310ec03d90071dc5057e1fb890882bb146c52041498712176a07dcbd319ed022e958808b289a03ea0a0c2d1027b08143c494ae82570824a0a85ea824f082416b82411e861d7a092c209059a3d143f34115a4064552083d5210ce5041628e8591095a0dd207cc97313f2048c52440f59bea01c2077c9e70cba278a076c2fd28cd02d61b6839d0169003631d800c81cf1b641b493d3002d038635d92c681ab095ca2d40c78d4a5002060d3f914ca081456d40b994c635f203fc96100fd02de531907481631bb4345835a814f13647d340a38b62370a043cff1081622ec198408186ca094c1bf835e80d31b5c17994191cba062c0c4825504a631a43298023081e02c49b588d5162a499a02dc36f0166070c10b404b96ba2d0201fc44d089e40a201ec65d05ae1f5a003c2df042a016c03482d120c20d2c16f821500b601a401e803f05a241841a18309163610ec8388b2b285e054c02585eb20ca327c81487e508aa118c266876520ce3b0c21380eb047a1ecc9c282ad0e0a1c64003404ba8060b4402585d10bca1f943b2877b047a079ca7b404b82a641841a1830920e224ac33c85e50fca1f7c3b287fb0ce619dc025824080d300f401f805b0e4e27ea02dd3f9007d014e02d8b7e8097182426680eb12b655a483387110c3a1d4c1119042807f00f410a82df133e012c029863f0c8e18240348153010e0d0c184808126de05940b78fb71fee3b0c082803f08760e2c8e7871700fa02dc05c91df0e8a11648334081807a012c029864705be267c31f860900d227ac1cf87990f36203c360867b010214cc8fa85208103480c0404087933e085416f906113d60e7c3cc879b2406203c360867b010e04840404087842a41840e88bc30ac2148472a8e19183101a610a834b20c227ac03f839f0f321e6c901880f0d8219ec0348eef02b602061808ada80d310ec23192ef08ba01a203fc96f040a260a034d06121be4394870804f125a0ca41e18f850f5a32dc077405385be267c874834b02ca403c1a1821520e227ac184816f1dfe054c1cf936f1f9e04140a0823721320c7487781a9254201a43ce870b14ca08140ce917510f203ac8b3404b933e00f40258e1b13d5012e4cf821500930b7c836403d85be08545648a6316362cac644803d13f22894022cf43262900f656482df20c20d0c184834b02a610ec304803d15323d14022875f0ff61d4c12086770e2203acab48e411d4101167a287770ebe391c11e403d806a41b48388d7b1af222148fa8ac10b2a1674299853115962acc7db9065193e0f7402f812b08aa196c8d78038806b3d143cc93648027003401a8f3d00e2004c04d8097007a19547c4403d812e026c91781a110c5004e009800d007a0d2c0b78012807b55ac0264013806a011403f80130c0e180422b82ab1add004e022807f006a3cf4038800d0caa03bc00986031a361a6c34785d7029233c49d6848f08b63a2c51d90748027003401a8f3d00e2004c45a8c8d007a115c3318048802700d479e865501de1b74022808100fe01c400686a50df6012c230845707ee17cc02986b70cca2e6c16080130a46124c05187c9010d028e16185a30ab5014e01a804500fe012c22b84610caa1bec79e80ef0dc60204038800d00a607cc0518deb044a06f45c2881a814719540388233219203743e4874f010f2b2483090e31f0a439424e8a3a80a72b94118404b8c062ea42ec8052808b00d479e8071001a012c03986030c0e2ea496b85d9186216fc8c087c9008901ce07b925c80a719c4118404b806a012c92e92d72ad6551416f804d83ae02a2025c0f92a8900d608c88b500aa46d402584570bfa00d404d80cf01a24914335836f126e0a7c490804d12a100d602583f7080a46d401a800d184605bc497805300cf) (ReplayFast.packedGroup 6 0x1435d86a7029e15340ae921b0d760dbc1a592c70312476c06a8195051e18fc4a58507253d0626636935924ba2a420aec6d903be020c636818c80e702145f883f50a36101c6fc812f000a120c7fa814f02ba00e4114807282bb2c0409acdf9026a031c00281891d7a2bf40428cd70d76146c353815d243606e40c0896d285206542d888ee8373146c35386bb031204d406380051d7a2bf4042815d243639740fa8fe519ae2b1c0f783370ab249941c281b9085e075c23d41ef831202140028135018e3af457e815d03ea04240e9818d0c7e335c21681f08313021466b86bb06de146c36e86db0dae0bc429f853d2922020c0979231070a0e0c5c291a5031a077a09ac08519ae146c2418ff5029a04d436b853f2552062407b818c826b021428d8483029a001435381352a9e0d5209ac0850a36120c0a78ff501a2495495740859bf2031c00286bb0a361a9c04286dd1d7a04d490481ef0bbe2db45f84135826a07be0428657018e146c00286dd0d4e398c7bf4135818e042431e813524f62b7209ac0c7010a042432b81ef0c7a49ec0f8842d069603ec43a813483e3198c7c18cf283df1a9c28d86bb000a031c04286dd0cae34cca33853c810b47ac0f7836f010a2fc41b782f1018e001435d851b0ab249941e5859f09d2433c20b81f10dae1d648c787ed05220aec74481c115f107c67408ebc83df0dbc17880c7000a1aec28d86a7029a2fc402f808503be2db420b8ea90071077e36b8189079a3df20c4c66d25da020a063c0c72ad61a5498580d30dae1954002836f0a361a9c29e83fd2922020c0c481c316c20c7c18e843724ca1d647448a6f0e46202c128820f2989070e502866c8313146c3538de3028a0224336414581061a540c44109800a146c3538bf10212102c1fe8405028a1b6c34a86d7111a42d4a48808303132d8418f8810828b0424063c65517e200141b7851b1d7a031c2fa82f1034d042600f80050d76146c353810902963d040f9833d06661b6c9048e868213146c5f880050d76042436d86950dae2234366814507f202cc7be9392828b1aec28d86a7037e524422a8b60821337e45f8851b2a9e0014097812107be007c35d86a71d7a2db42e481092a822c041aa89072436085ca3381450dc61b3422a85590f26051c0c4927f03320a3c16381c315b6286ca498bad0b2e2f120e1c5e30fbe1fec2f3810715c10626002851b0d4e1aec5f8954f1bf22db4084801f2a822c04483921b042e519c0a286e30d9a11542ac8793028e3af49dd9441024206241478c2b07be2d8ca6b933b0f061f8c6104189803e2f420a2c36f0d4e146c35d8df92a822fc4aa7800516da007c580890724364f4c5e882908213001435d86a717e22db475e8df90a36553c1b7812f003e4b2444681ab299a1b8c0f7921b03ea04241488f8929860ad40ca814f19cd03669488ad48137190440440158bd231d2002d1eb05ee0bd417986990d760dbc28d86a7002a10a404d803901b237e45f8923b1d0e208457a8121031e06648e983a507961bb462d8145037e15642a98881064e0c945ff8135119e551c55f828f000a07f423b83051d3d04d631e89ba81b30bd404d80d903123a1c0ae86550d320dbc00a8429271204d462d834a826b005444680d903120bd404d8e8702ba1a641b78429281e268c32a81350cd2070c31e912f226e13d44cb8d4b0ae244c20e1c2f505ee00e421a8c3d0d7e233a09ac1890caa0bd4179813501b2026c74389a3036a1d54417948683131a6400a955a81b31a6400a955b03120364900809b0d320dbc00a842905ea057428481c3050a10b432381f08387026c17a81d30d320dbc00a81c503120bdc01c869d0d76146c35383bf06560e0c24491a48313480406c82f505ee026c01c8319076e46ec494815d0c8e2b7206cc699002a220a04dc0150d32220c34c836f002a10a406c93b12402495417981890c8e24dc1d583b70135062692a80d1019a0bcc28d8bf10b6a499492c83250636115404d40d98d320dbc00a8df91d8e075c17b86990d76146c3538227160100561b7851b0dc603645f886f30b8649641e5801481b31b8c1b780d911d229bc1de93b081b3146c29f86a70dc61a6406c8d1f038a0bd417986bb06de146c0cc818f052a4e7c06e81891fbe231423d41898a364c6206cc2f500623a1c11986e305ee0bcc34e869906de1a9c17381df0332062406c814f036a06cc09a832d03862ef20efc2f500623a1c11986e305e60dbc28d83d5045a07ec0c8818983be3d6c064818885cf0bd40188e870dc60bcc1b7851b05cd08ce17b82f506de0eec9d8823300710b9e8ce819903220f54116423385ea00c40ae82f70d321aec5f883f9074a06fa116cbeb14725302042d2b1174202120f8c4f5225d06aea668038800b433488790e31f1e001481c419d846e41ea0c4c1350529026e04e809b01322a24459912880271aec3528433031218dc9dc805107ee10240f8801323922134a7c80c30a1d03e6030805508d101ce35b8433004206ac6ac88ce80af015c0398233229e0b9c1b694d3118603dc2d1926f00423eac1df8c1125de116c1c7848280af2c4c07c819d045a033c02b40f981f206760108bbe81f3007c08c914f05ce2c4ca8f88c3051e10b407c836d045a3eac06483bf24ba1bcc1918989033a261480e87cf0ded0cd668b8d190dd9))))) (q (q (q (ReplayFast.packedGroup 6 0x2866aa91970dae1b64059818d0142098404180dd277906366aa922d012a024c69a8dc90b4e4dc46e84183811e024c0c18d55264e0c3a0c1c18d0dde060c0dc81c903ca07442e381df031e066436f85852882540429e93e083bf075437785c703de150c0ef859d0b2e16a448141ef8dd602540478c17244a54fc0078f9d0a6607bc47685971a86240a0f7c3790cb107960dc8183100a1bbc27f85c103ca07bc2a187871dc107be0dc81df0b3a24720f2c18f03321b7c0f781f9277907260dc8183100a07940e441ef929e024404780931ec61b7c3d782491ec23db43058f6708b23daa0f2c4ff011a4f4c37786a30122023c0498d4903261c8c7b182b11eca219416988d683934f4c1b4894f0dde1a8c048808f0126171ca1681d51a92064c7b186df1d2e1ebc7b68f610c163d9c5bd91a6837322240c181d1092e1bbc35181c90dd6194c43781b903ca0cec4a341e583ca07c20dcc6eb037221520e4c8890dde060c0e886a3011e4f4c9448d49033607c459c800f024624720c1c8890dde07bc9e98e4d0392373c85a85f70306253c5f881f50b3a165c48141c98dde023c04981c9092e167462d890d10aa23741f2951c83931bbc0e48c5b03f5072637786a3128e0cec0e4886483f7023c04988f311da214446d83e72a3907d6047809310a2231c47b8db10ee6193a0e4c1f5114a072470e41ef83a20da40f881ef024606dc2ca8183116107be1b4808f012607ec465885503de22aa0fdc19b1bf107d604880931c7107c604780931056209441481efa2ee388c3c741e5824606dc42588a71b9e023c0498123293e06dc45b41df811e024c46388511b620726a8a936483874f9c0ff41bd8d4620fc8c581bd11ba244c48688ed1b3a0f949f641bd812a024c2ce88db11e649d447b41b99b9e244c486808f012636743b990fa836f37bc8bb418d803e257a0c0c6171861042601880a8804f02a4084940315aa009c1ef85931b962b32013ca292806222c353802715be164c56686d70a3a450c5554109a8063eca082c6bd000d03b62688ad88063146c29f8031002a47d48e980d9000a03b41a4801913d20e345a38729147d03b6018851b0a7a00548e9818101b2001435380ed09b20bf41fe83cb0d6e2d6431e87f303ae1422076c0050062215c4a9851b0a7a060409780d9002a1a9c0828e7b05aa03b41ba903b00e25202082c181002a041481d84911efd04160028729038a146c1b78953157204bc002803110ae00e429e810904064a7408280b317d20212084c6b70a360dbc4a98ab9025e00140188857007214f400a80d9031a467c2aa8108831b146c1b78953157204bc002803110ae00e40e9853d002a03648e191b102130f5c28a8cba8063146c29e812f01b20dbc4a98ab923ea0054002818d03a61dfc01888e1003a2f741c081d727be414a018c51b0a7a47d48e9812f00620ff41e588730d261adc51582c30c7a156c26f8108831b0dbc012801d079621cc3498877037a38fa0c0d1f5000a146c36b868d0db2274c0418bdd071a217c2ab81d71d1103668fa8015000a146c35386b31bf2007c7aa80d90db21b6c34c838d0fd6076404140d997e247d46fc80050a361acc7aa83cb025e007c1b789531572005435380d90dde53340d5801d1cf6486c10b80ed03ca088a09ad1f5000a0d1a084c7f316b103661b78429002a3b1c62d4073a0263c140ac912c806f0d1c8974015800a47d489c8037000a005403982e317e210148fa8f830cc60d1c6cc40739bf201cc01b8bf1080a042406c8c6282132fc466b822481b32fc420280050b7a01cc66b83df0d8220343ef8c20810b4e2c14c407383ae005600a8df9006e47d4002834917e2335c28d852d0b6e10ec00c88071f06198c2b987cd24c201cca48912b11ce449422a913680e7350c2d49407204500560028019002a00dc5f883df000a0dbc66b8c8d01b2335c99a94810fca37e40c0878502424cec18091f105d245745774015806e2fc42028cd7000a146c00a83cf00e6166c2de8b2f05d628b49a04073961a28b4456403797e247d4002851b003e1acc6fc8f5508aa0d04369402d805e00b40d5401d8072239497040058a360014084807323ea007466b8bf107ea00dc36b8493010604d436b86bb0ffe02142ab83330ab213a40e085b503ae0d2a042c0610d76021209ac0610d76120c042c14d177e077a00ed1f50d4e146c35d8005018e01cc00e8109026a02120c4c6d9036e19b209ac64301ab359c23c408592522ba200ec01d006f1a9c35d80730a36471c063944f0431007603991f5003a001408480c7010a00dc6b68df8810b146ca2786950d4e2fc4042945916c2070a042c6d70d2a1aec06591b30cda021418e832110790216323862e803b146c21a84370a7a463c28d8073289e1b748fa80c706de105c042801d181229bc695866c810b146c039944f018e105c8c786d723ba0214744851b23ea1aec29f8557029a2c4c0ef40858a361b742d78af9056a0aec9274073a3ea031c00286bb0a361a9c0398085005e025c57e81c90d410216039808517e20fd428d84071bf204bc09a81090d761a9c01c80d5245248241a586dd1f1a19b206ac51b010a2fc409a810901aa496422a8457069656020aec199051d035609a8109000a1aec464808519ae2fc4a20851b080e0fd46fc812f007201cc09a80c70212) (q (ReplayFast.packedGroup 6 0xc1a080c145266e381a04dd08718ca00fc5fa8c5f0b3255ac61f408b811631940698303007e00545fa408b841202844348c3f000a2cb201fc03f18e2022c0bc8c64811700fc63881250d8a2034901809b011607f4a0d8acc8117026c01f8c71024a1b14406920300e22b34a4c808a813700fc638810100e2026c63581250d8a204c38580d314ae4b448f14101959a026c6358b2d007e31c409286c5101a480c0fe932d1706040472e84bb18dd040601f8c71024a1b14409876303fa04044ec807b04820b5c5e54101959a07f404d8c6b039e2f2c16b803f18e2049436288130ec608f410f8b2d101a480c9968b8305e61aac576409b965a026c56689d900f600fc63881250d8a204c3b1880d240604040fe8241265a2e0c36c82f324660b1c49982d705a22f2c52b8365041e0b2a080c5d5007e31c409286c5101a10ec03880f5062a30fc1ef81230a724b7c33f409b839e2f2c01f8c71024a4042045c0d314ad00fe045803f0c6a3934080403f807e276403d8c65003e049a01fc08b0d46007c5e582d701362cb408086ef216a3194566803f0412211c13b8b831b7a307a080cc5f09ee007c7d48bca8137007c5e582d7024a10eca4d833d21ce317c0809056811710ec045811500f627640958b2d067a026a095c08b025504560458c6518d610ec320811518ca2264093cbcb024e2b3208acb2d159a088408a8209047d022e6358125031a276403d81690116194c2f68655183e31bc52b84f30cba0b4433a87fb0ffa1fbc3db87e91c2211443078b8307c62cb4659944a8117007c5668bcb05ae06344ec807b0d4604940d88c5f0dde06e427884f3183e022c14486ed1df60b7c5e9828710d506e609289d917960b5c0d88c5f00f619dc3fe87610f6e090422881fd040a0f7c52b85510d2a20fa0dbc36927a506c627b8d8682d306344ec807b024a10ec0b48b2d113206c48038f3083632f2c16b8c6b0caa31bc33182df0cba44320b4c9d918d605a432a8a5718822b320b4c221061239440b4418d98d6063462f949b003e2cb40d88bca831b049421d85b709ee063452b82d125460b7c8818509291e02a20c6c4f70b6e31ac092843b25462f2c16b818d22064e6c5e985b5178e2cb47d291f6831b16dc21d80d30a11051603894f10a5e03d2092c125028a31c42b28cd8828b04940a28b2d031a04ae63280a1187e2b341758df917e204841ef812a831b007c5e58125028a2cb40c68c3f0abe317c37790b518d606c601e8c6e831b47d409241458d4624cca4d86b5067a0632092c43b12662764361807b0ae215b461f8c7118be007c35386ef0d66146c72692c923d62fc45e5812518ca42d4a4785ef07fa31ac61b8bf305ae2e0c1898b2d11d205140d34125a5922f2c1a08005159a049452b418d99be317c368855f0db62c1c61f403f959a0bac1cb85e114ae083416f821505a2050401f906c814302846388179a10e2b32050cacd014214b41048179015214dc4028f5318d502862968bf507ce02840fe820d14ae50f432b836f042e2284121859918be4f4c63787ab24e902863518827014105e6351935701432e0c05483030dde0cea04ac09504d209ac6df40959aea099c6bc4093920a30ec1349060812306c464b408f97f601c2046cce30fc901a6046809100d20e5c00c89591b3a1fc440787e10d821b1493983df17e202a448e85950ad2050c38e8842811b2564048808d0fe2203c36086c5128e1aac4a7808f1202165c498859b041624fa047c0912772523c4758565123902360488069012a023c04989470ca219e433e86c1101a1dd49018db110ca222417f81fd02f101a604880690d82222404886ad1146028404886ab129e01a446b86c511821b641798339011a210c4a385691eba24720c1c005015102860db809100d21b1409085331bf22472046c9590412060a034c8d700d202341b5809105c6251c05086f3127e166c069890081430284763408d901a480c43288892932228a034c80d0eea023c049826f101a1fbc46b80691b3a21740468c4d124e16540188912811b203403487ef1b3a1e2c0dc8ae080d320344a3818d00d220340c68ae080d320344a386a503761b640de894110ba01a47ba893480d3024435e808d0b36164c47b8069124d06f64068775011e024c13741bb8f1606e68bb88b8831b1fbc3c592030122023404a8093204e19444a7867d111245dca5788c110ca1b641798e5d06fa09549198399123a165448789308307496c20e8d9c812302444af40d984a6516a048c18301b2005c06c8865118202440498e391111036606c80a88307024404a809303060dbc05093d3031a09fc0dc8191206106e605086a30dde462c0dd85a90dde0284351918b0322077a0c6c6a30dde02848c5818d23fe145ca0381b90a2e06ee37781c2831b063404a808f06de02849e9827d1ee209e47c386ef011a06ec2e381c7046a3dec15c83b301b206f20ddc08f012a063436f836f01424f4c13c8f87037607542e08e971f3619bc7cf418d86de02849e9827d04f20244047818d1eca3d7c0e49329046a3d820efc5c71bfa502c294858c839307540e386ef04a61f5472485c6831b028435186ef231606340c381c3a55237f42e3418d8d461bbc050918b280e06340dcc5890b0e4eaa0c6d3bf27ce1c3a050c095011e024c36c86d71aaa028467581c319f1) (ReplayFast.packedGroup 6 0x19c35286e90d4e1b9c10a89291ad2106c25a80848003019c35286a31bb232c470986470c7e11643048e051c1e02c411c800082971c449308e8e8163019c6ec80e90dd21b843738d390162385c19a84d702b6256a07ec44d1c75036e02180411b0502c602e959480d7068421640678162019c345806b0d064d6c1d580b080d701ac34480db0c3a3d640a5815300ce1a9c190814d01fa35f4127958c81fb036c35286a303fa191c03386e9064203f40a7814b02a60acc35186a70dce0b841788dc51432383a0a5c0db00d6019c11482b3043e02c416386a50d4606340a5814f029a27a44c38183041207f403f8837085a13ec323418d80d6036c30e86891eb1060e4f48d310015036e0c180b081731a9435182150171019e06d80b10d4e019a06dc6a501b6085405886a30d4e0d1c6be8a6300fe0b8c29085691c1d036e0c680b105b60b6435786a70362036c6e280a8836302c435781c517d1063605886a50d46191c0c1c3b71c2503164348ada816302c40c1818d17a61b9c374831727361a8c03586a50d0e1a2415a95c11a22091439e862b018a2d2ca1140b183062f4c03586a3068637fc35286870dd21a1437086e700322d1c058951f283a18aa0c6c6a306861a9410a80c11af9060e341868b0d464d5415a82b3258d031635186a5006a191c7338cd11c520312035c6a50d4618fc03541318d4a1a9c4d089da80d701ac35186631f0639e2035c6a50cc639e409889791b2601ac0b9865d017905ce32e8c8680d7198c73c86a500d6051650e8c8280d725e46c982430d4e198c73c8a590dce28a4005880d0fbe1fbc05e92731fda365c1ef8c2f08e601ac26041318cc639e46e9813119161a9450e86a714b228a4005880d0fbe3fb461786491452002c40687df0bca07f493983df0fde248c0558a67280627da098c65d0d4a321c2e58a29001620343ef904915c1039e5318d0880b7048402d4035828a007c0738035007e16540188bec806b00d40a286d702e60422073cba702622d7c01a80e7028904c65198aa7143e3012045c6d9036d00d655381830dd61b8c36e803517fe3b1c0458a17174604c461c8b48826300d45ff86530306022c5cc85970b3a2e741008bc081171bac36e803517fe1b8c7638a33040a04c437586dd006a2ffc3718ec714660b4c3298be7180a1bfc5af808b0b2e06260c3803e82631bac36e803517fe1b8c7638a330ca62f9c5828205031204c42cb803e806b06345198183006a2e9a0c6c6570bc230145f3818d251e2d7c2cb8ecd007d06362ce8bec831330145538b5f187228ca0c1c01f028905e6a6d8ad4828b301c0a281d700322e9c45f800a828b04240a28bff180e05e4005880d2406060c0548017031a22ec20581890662164c6fa935d17150636038935d16a9062645d840b066237d40fe932d1b962d5a0c1cc0702f2002c4068775015205145ff86a510da2b544f68ae1153a164c00b840b154229fc198865f048e37d40fe891704e2027c7bb4179828a2ffc0548c07160a2a9c0b4c869043a22b20a2cc07028a060c5144081830e02040e98d6082bf074492b4093920a024c5438f84816f085405b414383ba072c1d48ab70faa380209ec29d15a904b6270843082171af47b440518496391a009c0130baa0bcc1b086d90d4a01441e0408f8d6a5372013c69f1c7d004e1078bba80171b043558013000a2fc4005895114ce2b7ca018c852ad6086c0d38de30bf60352005c01317e20f7c6fc8121000a1b0433d8679011e002c53285e30fca1e14002830113f5002e04780130d8a002c66b91f5004e500c1e38bfe804f261c2b88aa68017004c013808f0216002c4eb94030b2e30b2085cd43131651aa047c013291e55ac1b1800b011e165c5f3408f80261b142b8859723ea270a013c013000a023c013810b0285009e0478013000a1b142b5856f025a05a47378975004e2782096c08f0026042ea47836328f1023e00980050a361a9c36286c10d561aa44a88a6718f6009c2b5856f190a30044f1821b242e381c8e3812c80271b0435586c5002605e459840138d8a02a400987da80a308449b58070802702a40c4800b0b2a10cc009891f02161a9432a85d5011e01440af8c22821701345e080a90312004c3608679189e0c0c32b80b30f7e0f7c2f187e50f3e2b0c75a872680271b1436086ab0d7a004c02686c10cf61b1435e81790312002c18185951782292c1698ac3000e04f408593b90cee113c5f641898d8a1c744c589b682f31b0435586c522a6314438e85950015004e3868b311d4e004c0138a23028505a65ff8145804e28ca0a1c83318ed04ce636897a82571a9c8e38c9b23de1502093c699031235fa034c06909290496034929482030b4495940a18d2a5544a0b80828137237c117408b85d60b4c65f94730115016e02d87971545022e3169170807f022c638803f17ea026c1bc8c65159a002c59682eb04124c14637409b811631c401f8bf5187e0284080400b811631c4005801f1795002e566809b18d6002c63285cb011a4122005c08b18e21ad401f8bf50c76002a08ad4dd0151026e0458c71007e2fd404d8101801a319204dc03f17ea022c63888050c722b341cb85e105ae4c4410487990266361c4b284f1279251e2045cacd0136022c1028a56813700fc5fa908718ca026c0a186c1101a480c0808c3f168a))) (q (ReplayFast.packedGroup 6 0x13c000816f01ee019c35286e90d461b9c0238061059e230c92e834b10fe130c2328e7080c3013c2d98000808f011c027800102de01a4578806110f501a6023804f00021ed40b780670d061ba43738689026213bc2a98299052213ac15e875480c300043418689247a2bc2023c0670dd21b9c02780010f6a03dc0da8e97052205bc353806100d22824023406992ea15a4525406180c200045898d2280c3013c00087b501ee06d474b816f00ce1ba437382910d4e04a46f88d8f1b9a09944ba8a4b024627ea027c1cd0002384c22e800101ee1a0c34495970ab1010622480348003018403486090082000403386a50dd21a8c373804f042a0a54036806f198a32946588ca919a2191c21d806b010a02542198cbc812b0f7c20f8468810b10ec65c956f2ae232f46648cc1079202140b28c9880d7182435183470612391c3ae93850cde335430a806a80df1b9c03386e90d4a085414a89290d461a9c11c8daf1b72191c0378153058234340ad8db280df18240378da52ad21c449308329086636a2037c6a50d4e01ba036c0610dce019c37486a50082013c10a8295125201a400086a30d4e37b46568dbf1b3637646a68df70c8e01b46f0806f81665642036c60900ce1a8c2198de509920ca44ad87b302a61c141a383091c8d018600080670d4a01b410a81eb26fa098c6b4806100ba01bc6f68cad19da378468984a30896227c0ad8df080df01b40f58d6900ba018401d86a5042a098c9be806900820004351806f047236bc6728da51a1a36e46a084a308960fbc44f8da902b619bc30a8e7280df0004036937d03d635a4030803b0d4a085413180690d4633146488cb90cde35042518cd119aa0fbc30a8cbc80db0104027406b997a54e41949598809f013c036806b194101b611d806e809f019c656804f1af101a600086a30d4a18fc73380671bee19bc3318e788083019c35286a3008218fc9148cd11bee02c403386a50dd21b9c0f4818280830104000806d014a01a402080010d4a085404a86170161025635282150129029602080010c3a1894733866f1cf101a6020800100d201b6668861719aa19bc6624069808200040348e431c9e185c3378e5280d3010400080690c2e311c01a846b00da02c2034c2630082182400086a50d0e1a0c35186290c8e10ec052806901ae38f419487ad25b2350411d8d01054a365206bc66f008101a60338d4d0d4639ac71982a309ae256c03481531c160d1c18e83211c4206a46a240a580da025604a823b1b150256337823b1b290106304800100ce1ba43738df71bda32b430e861701d637946fd844501ca010467680950522547c6ec80d70642377469b82af035201a412680db1bc1025603380011bee18746f28ded01ca35e435280c08083019c6fb8ded01d603946bc8041088a1a9437486a30d4e1b9c04f8299000e298c21684971812029404a82b9028602a2052c0a504b61c7a072c0670d4a1a8c0369595054a08546f0803b19da098c16e40dbaae237a2036c0612b29011e033809519da33841328ce880031a0c344889d0002011c0728d8e808f036c0008067008e01b411d804e80db019c6bc806b847235c2027c2371b35011e000806d008e036c07e814d0362117c027806b01fe2102035c2bf08be10ec03386e90dce0a440a5871102ee1a9435186e703661d54531806b000d052e22f9261029610ec6c28e8f1b05052e930843b00ce08ec6f28e8f1bc103f606d800100ce053c304944481b7011c35186a519a218fc03686892b12120c3c98cb080db000435286a30c8e33446c98e7101fa06f2023c0db0c1200040a68047087601b46508d931b0a363c22f804f1b06052c0bbc0671af203a4351823900fa35c40a981591afa0d1c1908d2e80db011c21d814d01b6182403386830d1206346568cd1196a32f422f806d19720f0c11a8ca50c2e335426b8423257a154c0338cad0d12137c0d08177192206d43aa958904561ca424141a189be1b9c0d28c9d01fe46642e085870a1e56240cc84c0831b053403381bb008e019c0c6845f0341063606d814d008e0394033846d031a08ec6f0418d88761824033823b1bba08dc6ec8d9b0c2e37ec0c682af09ae019c034895b0352056c69b8d13021a11d2072c067199208ec6f84047829a000435286a3006a06e46a3803500ce1a9435381bd195a32d465e82a100da10fc65c8413094e12d424b8cc11922133c02380e504d6126c0d687bb199906f601a8067088e06ee11d8de4837332846c284471b1d053606d814d0d4a1a8c69d414d99a239c421980fd8dd21b84373803501fa053402f81b7825202ba0d8cd9300ce068611d8df6831b06340cc81291a25063603380e901c633b206dc00100ce51140c6404f81b632e40278ca0831b33440a7cdf7016308ec6c940018162053c03386a50dd21b84373800108b233446fb818d015e556411c8db8831b053c00084592b1500060a7800108d9060e7c08214812305ac16040018d461a94000863f042a053c03386870d061ba4373868903060d1c0c683210c66024414a94230b82466471b819111990636344848283071a8c35280010c7e053c344816509050216352821500ce1ba435386e70252109464a87b1058235b48e78153010a0a4c0ca8c9c829f273c01a8cd101fa39c2000c0010162380a0a6c6a50d4e114c5bf40b180c2) (q (ReplayFast.packedGroup 6 0x175435c80188043008405241dd840a28420ecca9717aa2d449478bd8820f0adc08340c785da0bac06341d385f6277a0e7c0f70b3a0382005c00b191102de00580b6839b002c4f441cb801632320e2c00b12a906e60058ad28367002c27a41a380163e0a0c3c00b168d05ce005891882af002c4a1414d801623f20a2c00b1109050e0058c12827b002c55941358016309a099c00b14b9045e0058862820f002c59a40fd80162f7a07bc00b186903d60058b9681c3002c62b40c780162bba055c00b1179028e0058c8e8103002c05594a9191101c60058a6c80df002c571406d921600fa030c1730289006636c82f30149004e16882d71441002e040807100c200642ea80f503fa038400980c70d72002c4069203167e01bc09e401980e201b401f80e100c201c410d81fd01020064005880d2406028a00cc07101c2020435e8017026a0062070c06102ae01c2062cd5f007d004e009801680e30204054401980320db40408061002e0bcc0d98bb729650066040801900c201c406380a88147164c09e407185be020400c86bd00c20404038865301523a0c66b840b062a296c2a186bb0a3648846c08751029901c603881fd003244eca3c80fd0189027e06586d9026502065d580610146194c04084010f7e027c9dc81170016203440987750e16041c07081d7020103860c3820504e502060518061022e194c040932f29e213c436b808f003204040058e2d102502060518061291e045c3298bab0016203490180e115e6020401f859514962b0c07b8df302862de2040c8d310b6020207bc00b007e165452589f11781038600588170f3e028c030948f022e1af492592211b02084c6b788e903d203dc01f81d701c216541b88a4b297e2f02083c9fb15c20b4408341178146034c03040a38146310c08b418794d6221c53340fd801620343ba88130e16129433b40c580162034901807103fa28f455a80c5295e175417480fc822f028c03086d7003240ec038922103460062051c0a317550316005880d0fde480c6198ab5185e4cb4443864f16d60b5c1218e5d1765028e03080a3018e0c0a051c03f1756028c2cb8a3c8147002c01f859713e2075c5d9408191d235bc07e406d810201840518cd700da1aec59f821a8147335c051408180c255ac03080810147031c036408180c201c4a2892550dae02040368d8124421c22040d4b100c3072c03081d718ee01bc0308c8715b6072c2db8081001631344068b8d24061e2c0dc811728a902062db806115b6072c59e82e52a9a2034901878b0146045c5c68187038a02046e040a380c2072c21681fd0189020605180808397006400588170f3e01849888bd682bf00140034157aad601b2030c157006201820abca290396165401f800b101a1f7c0ab81cd039e074c2f18537015201842f2836f07c20fac2ce87ef2406057c1318b6b186623fc55a890f06020e1c177876b06ed074e2ce81570016205c3cf85cd16d22ec46d58860839f072c2ce8157085a055c005880d0fbe072c0e681fd24b62da42ca8c4d007d07360ab81cb039a167461941cd82ae002c40687df0396480c9398fed0a6e4cec55a41cba10e2b0a0abd08702ad07268658b0082af28a4005880d0fbe0a340fe87ef15c201842e68ffb24e5018603082e3001620343ef815727f2496a0e1c58b007d06f649c803e8377298461c8ad683732b6c61c8a64836f0f8c01a40c5818a2cf20dac1d7021106ce32a836705e6083c12a94c51cba09ea0b3c4d3061a059a0d8c6130c3602920d6c0fb003e191a0d2c16d24f505ee38384690069045e0bd932c8003000408b41a180020a2a0bec00102f9063600081d8830700045004177800207da0b7c00116c105a6000919082c7000430c414f80020cea0a6c0011cf5052e000908a8287000479041318002189a094c0011b1104660009540821700048c541058002352207ec001232903de000891681d700044e640e78002450a072c001115d036e000920881af00048cd40b98002347a05ac00116d902c600091a2815f000437640a580021a82011c0010d362942010c0210046177a04ac0010d763164350408f80023dd2042c0012496084c32281ed1cc901b601891f5011e00d403689870ae227ec5b787f880db01b40b4808f006a021400c81fd012a048405a4095a74e15c44c8408fa91e01b2042c06d00e2021407a8bc911762cea042cbab015101b6036801880df164c01f406d839e075c17186bd17ee191c085404584120112035c1d1015101a62b6803480b7016c1cd406787ce00d2030c5e10209015e31d808e809f00046de4047840e1d32000c06900021ba437086e7162606dc000804700c21a0c3448d5a808f00040b180010d0e011c030806b08ba1a0c35186a500ce1b9c232863f0c66046402786e91186130c14c800700ae21fc19080b880d701a400086e90dc21b9c58981b6809f0184023800100ce118c230804e80d31a943518d47008e39cc0338df1000239c4232866f1cc1013e73c8df70cde399a023c001009e1ed40348129008e013c00080670d4a1ba435186e71b1e298c504829880d30184023804f00021a0c344806908ba29a400080670d4a1ba435186e711862c4c14c80e680d3000458986e700ce1ba40348299008e1a9435180e680d301a4461800080d3013c00086e90dc21b9c0b680ae808f) (ReplayFast.packedGroup 6 0xd240c3927b147d005e0188017000600945f885f7002a47d40028069868e088a01fc0050e510056002913f00060054ab5863f000600148fa806c8007000c6fc402fa0d600b61058ec28007001435991f5055200b4001801f0a36553c1a080890cda202408c86410c3a00c416f8a90805b47d4359801f000a0aa45f8845506822022001c00323ea0de435980050a3610e2001d1f50d66007c00290b50c6a175419786e30db61bbc6fc92990bfe18040168002800b00fc03480850c6a45145f88069010a00fc1bc82a70c6a147c002801f05be523c35d851b08220ff42f785fb21ee4704384802f2556025451a802c810b00fc034801f0d76001428d8e4d19be1b3437186db20024f345f8954f005a48cc0d34069a3ea00fc002851b039a02145f88405289a021c0eb8068810f102c1fe8405044a06cc3b6808703be175407381771f42084c0a28117038a081482d40878366191403d8f2c810b00fc28d84111b8d01a60348137007e01a4208854280d337e409791f500d200fc002851b013222ec888808703fa0d2c0938084813300fc0348bf107fa027404c8708813b060c0cc91d304063ef204cc173029901a6ab5803f8132252404c8005007e27d4058801f152a01a41668bf125922bdc6fc805f0a360b7c3a880c3013901a604c80b1003e00fc54a800513ea4d943ce870b1bf2005c5708a8500d224f474081ba807f02646fc80b1003e048400280a1002e00fc16f899f019a05c201fcdf901622fc405380050142005c04c801f024200fc10a8c0b019a1d2a01fc0a1007e1aec28d8005025637e40588bf100be005c04c801f02420b7c4cf80cd20c21b2c04e80af1d0202dc7a740cd933e27aca4981dc807f1aec28d8005025637e40588bf100be028404c801f0dca065c446809d1d020f443208cd7007e0b7c4cf81fb019a164c5e140cda05a160483440a19bf202c4050869501873a040cd86bb29ba00149e98641016f335c32c40a1800a02c410a8bf125922bdc6fc805f0a360274060874a813b1aec05040998132173404e8ae0814f07bc05340a1814a02541e588e8813b026433e8df902420c043c187e30b9a2fc41ef899a8133001410a80a11bf202c45f883df003e1aec28d82df0132029c04e80690d2a3a041e885df01b602dc93d864115b902de050809d19ae3eca034c0b117e2146c35d806919ae0fd457a80a50db6060c44687eb040611540b7406981622fc4053898715aa37e402f86bb0a3649ec034876f014a0bd44748aab045a05e40df912c814f3d04aab8cdf08aa05f204ecdf90242225204cc121013202740fd85e728f902866fc80b117e2017c1ef801f02421aec002851b0dde526ca6e92c92032302c09780a1037e06641fa878708aa0b7c0cd81f70b5a156424690fd0f8a05bc05780a70465028600280b10dde08546fc949b025e2fc435d94dd1816017c1ef801f0242146c66b927905be0284053c5e7111502861fc8cd7014e23a407282292382100c0c680a0816302c40af40b382663a8456a40b197e237e40eb851b031e02c405980c307ea540405b40c3816637e40eb818f0a3651a405bc13503f502ce6fc8027000a04bc0eb80b107be02ac8fa81cd0a36335c05381b903e601a43b780e70c7a1eec10891688163063c0de81350b2606e2055c00b0156055c4138144811f15140bd403f8406540401f4025811e03842ca8024811f0094047859701ed023ea47802680db0d1c05b4027804e005c0368081016101b636c808f00d902c601380b10cb20092058c597027a02c40058597014608342ca9463028502063718027010102c60138070804b062436c80b1013a030c06680cf01a200940ff808f1ac102c605886d906d202bc05985c3007d02ce05880b3004e0da434f91db28f6095c39140b383f2037a058c027002d01b600380278062009c0c4859501c1009e01881090db201b40058369004e195c05980b1033e074426184bf07be295423981d30486028c9f68d96804f009c2cb823e804f009c06fc1f5007d009e08481d7004a0da40d181c703aa07e406f8389004e07ea0d1c36906be0d74129869f0e4607e401f40df88e604240eb802500da06d4005836903f2540498981c10146501c1c483db01be173471f82bf0d2603dc31981a30c9a128471741b5847a0422036c06d01a6165c2ca8031028501b60da83690db201b476385c30de908fe2ca814280db06241b481ff00da00fc04e869b07b2195400e8c230d9e18120ffc18903fd08f602786d901660dbc32b8189033e07442e180b1007e3b9499240c7818e0c020f2c1e50fed08ce6b78658845b0fd41fc8508844f3cdc1a44225880a21f2111c6d5039a088c1858f092262056c2e08fd3226a14eca9a818f2252070c2c1903c844744bca268f09041644c209ac5930b2e04d200cc6bb003101f621d807c806b110c01a4221888200d210fc44700690876225803480f301e401a421b889a00d203dc07b0069085e2b38034842313dc01a420f887e00d2105c44f0069081e2af8034840715e424942018af21c3a01fc58d007d07fe2c7803e83f7164401f41f98b5600fa0fbc5a9007d07d6291803e83071b5c01f40d781ae060a093c68d024d0526179814880471a5c01140a18d1a02820f9ccd7055507c635b8c6683df4a8c0f941d386d2074a0a4d053029107962f0837a83bf)))) (q (q (ReplayFast.packedGroup 6 0x2a050c6ef0015027635a800a81371ac40054099803e2f0204ac01f175d024e00f8bac8123007c1c64089803e26a2043c01f1535021600f89a6810718d400540818c72002a03ec01f05bd01de00f834080e318ec005405f803e289a02cc01f15f5015600f8bd6807f007c5a8403b801a55647678ef91e5a020c005863924520572010c04d000605ac160806d210900260058021001100e6238800b003e0acc12282df04521ad4a6e805f1dca02d40d5923302623c440878f9929aa4672010c00b0076003c026863b0c72015402c833d004255649148d6306420c7401f906b218a43b401c807f028e0a3c4ce8195122100fe159803f045d00e6881815920150086005801f009a016419e86390c761b2405d9093217248d403b807102b2000c7ff93e10a06043418d8021007101de005804d067a01dc772817b0a9233d43ab40718016007c0268059067a261c31d86c90176046482582091b0e269202cc01f009a05ac1a040558076003c02c800b046e18e431d805500e219dc3fd87df051901c641d8a7680ab002c00f863b009a0cf44c38003058201545e8906a80b308dc01d863124bd00ee11c803a8013000c0044057822a002a02ac00b009a0cf403b86ef00ae0b042e3908302b23fe4086854d14aa05ea021c01f009a216400b403b8006003c02a800b001e010c02f803b01d20b1c05d804d0476421482586c90c7211540c092852452358c118908320fa41dc82880b506120c8404d8ff9020605640d48124808700ec02c804280d705ac0264043801603a4026823b210a412c83d86392302010c841823120ee0c241908ff902b206a4921807c80b3003c02ac06b0a0500ee007804d001a0242015c00b0d921b2c9a1863b023207b4038400f80160204034863b0c72021404480931f96003c7f1803b00aa3a74494821901f2138c1b782391f8248a40158f8080ab002c01d8089010201a431d945e80770224026803b0f6a3a7201dc08903d23f0404982391f95003e0498fcb0112015474e800f03d208e47e0400f80160204034863b0112015474e8f1101263f2c0748473010a098c0268fe7043239b401d80591fb2003c82a88010e3e1c5403e823902b23f0423a8fac80ab002c044808100d218ec02a821900160204034845d1fb6133c04a92cd01120214131863903c207ac7e18e5b010d0256040806908ba3f6c2318fd928663f9a049c00b003e022404080690c72489c7e08085050209d431d804d2a123fac49480931d3a11744a5805506223f6c15a8a2f067a182c5c88fd48127007c0058089010a0a0c007828101022f6c690897701c6024c03e815327a62f42049c01f00160204034863b011224a431c95091fd6489c7e0808504ea3f0c0f38283001e2f4c13187110e261d9c96c8e5b100204ec7f140899f720224005801f1f96021404080690c72000c049820915862b7c2e586770ff61f7c66e83511569024e00f800b010201a431c95091fd618ec030408980160b1c7dc8085010201a431c804d047608d474e8fc12452282414740878cc63faa042c01f00160204034863b05be3f2c10a8fb90107007c16b89ea80d3000c03480a881033fa47f380811fb6087c74e8c250105020600f80831fd2021474e80870102000c5c98fb904762f4c7e540878006002c7f4861d1f8218d404180851d3a0f2ca1d9330810b002c1e58d510196343c31a8003146d020e0268fe71fb2086c74e91bb01063f2c7f48fe71fb2086c74e820f1fb6397c7e08055046a3ee2041cfd9009a3f9c10d8e351d390036006800a81033f9c10d821f1fb2343c7ed4073803e3ea45e040718bf605a48c6821480df007c69e406da176013411b82351e5a33ec88240699c9a002a02dc4b9020900be00f82150182040416f802f0093007c10a80c10202012201ac0350589013600592c9002d00fe0018502803f007c005403781d62952019c2d7135100c60468fb0804b020c272918e8017000c02681cf004a028c018806f01a60bb4005930503fa016c07e4031804a01c40518c3900dd009607a80810049009e0018258802f000c05440158ede1a5431a86390d621da401a876d1ae6020c93b93230c65001e0fa81f70aaa070a002c1f503ee4992001c031002e08540188003002a001c0028017004e00dc034803f0016146c01983df0a82048428285cd014501a61088132807f084456a403783b6191c0364027a3ea00c40138df88067084401b4027a9d20014001834917e2005c01380ab000e13c400580150a36048402f82110166088c0c3838d0c7a444c35b832f04163d544838f0116b6225c86e4007807e00cc0018017002a001428d8031004e001c17c8bf103ae12d425393b70f76037442f81c304ba020c79b80b90776164c0498132800f000c00b8031000d00fe001806f0006005c5f883df1bf2048400a8f7f001600148fa8027065e031c14f81ca806747d40018005068e00cc897403795aa041c09940338006005c00a8646802f37e4a478bf1000647d400b8015000a17ec2fe8033006e0894111834501aa089a019c003002a001403481b2802f4d3c00191f5039a005401f8005010a005c1a48509269e06cc0394017800600540428017000a215c88881b30a1247d401f803280e7404c896815923a63c12019c1cd00660d1c039408583ae000c00a803f23ea005c0e68005071a) (q (ReplayFast.packedGroup 6 0x3c04080070082002429a807280171dbc3b680410eb500160268007001e02042d980830006001434b86990ede1db40058041031a1d6c0298fbc800b010c0268003001e020404180210146042c0c5807d000e16cc04d80ab006e006c00f8005064200ca00fc04d015601f4068807f007200b4836401b809a026c00780810156008400180370146020c02d89b9000e10dc00f84bf0046006c0a582f301ae032a00dc1af0402006c062401f809a00841e58003001e028c25680af032610dc00f4021809a003c051810b00fa000c00380810b66020c0bd861d00ee00aa00fd15723f2006e0fb80a8800f000c026800f0106020400380ff027e16cc0d684130096004421884db0a121eec0e8801b0102008400f821704da261c413899d0b2a07fa00fcf1900f6007a010c081010600a403d82171e31004616b8020800f00bc26e8025009a003c8e5808109e216cc04180070022085402b906d04363b0a008c04d000e003c8e584f10106085402b804d001e02042d9875101fe1eec051906f20ca00442599069015e03142c181932059015e6c380c2800f003c017808300360854026800f0102472c26e93b70c3a16cc02b80d102ca16540034057842e264a017c04d001e02043dd85b30136354c2ad855327760c840fa93c51aae015c017804a80af013400780810f76026c6a980ab277616cc005855b06424f1404180a3021608542a9852503ea038427e91571aae16dc01b84b3015e064c017805700c601ac2c18efd212e08dc837406b842a41a47e48ef702b601fa031ceb7043e40ca02bcfcd220e43fc0769036805f165400d400b809a02043b7800b0eb6083c3b44025809a003c04085b30106028c08580cd030602fc494945880471bac0c2819e801f000c007401b85ae0262007c09b00ad00160078083000a020434f802f009a0014041821500fa008c18e801a8047013401280810156038427e81c701fe018c0418005042a01f404e8337045623d4391866710cd003e002804d00fa020c10a8023001e006a031c04d0106008c0518005004a085404b819101e2016c3408105023e12dc0bd861d00c610d40944063809a02ac3ab808f0b8e01ba012cdf90102020c20980050152085403e80e9086205ec30e801a800b013405180050216008e3b793470e9100660408615025a05ea002c023002e37e404080830826071c1b780f904c6027400285590aae07c458482030c3a185400c806b01660094058812904fa09fc031406b8102020c209807b01021824184806d042e3a54039804100d6014476c406d82aa25ac0288ede8047005c1b7808301f2008c07480d90e45008e34d809d0d2e0dbc00b8023033e01b404081c70402001a011c04d002e0dbc34b80b10106028c07c81a1015a09fc12f8022813f19748f140938216104a03bcaff042901d6001809880db047408d80a480d70104105896680cb2a2c043401d80060072025c04b00ca3bec11090f880cb083c10d8ef480973bcc878821f21e900ae4c9802b0082082c7648ef3046a3b62015c00900e614d4015403581460132019c033006a264a019cd4f058a087c032400f863206c2004c017001201ac0078033009a06943b6800301c60694025817b01424f8486785c68097028405380379e7217bc01b40338006028404d80a701ea182402681a50eda0b0479c817b00ea185430e806d0b8e00cc0478f2f1dba01dc0b182ad00960c240c7831b1d76491c01d4075809a028407a82c10136029c0d2876d02f6187401580331dba3b3c11a8ef900fa0dbc058406d9e2e42b4015823901b643ca035c06b001d01760e88016809707840f18d6d1d9d00ee758821b203d00ce10d90b08043008404c402b9e2e0674856402180ce06dc049401d814202a2004c003001e2c4c01d8033001e00240108edd0db20d34006804d1e5a3be411a8ecf00ba35b44948f1121960854015801d03c207ac78b81951dd605d4746402180761b64019800f0012003402680210146020406780d500fa46a41b38f2f00960b0403b93e11d9e052408580f3230a123c030807504122ad2025c00901aa02048d48f2f019e00cc76e800f009a02ac0b080e51d623c3c186804a80430034010403b8066003c004804d007605ac00682c11d9e01b4040804d05823b3c9f0876d00da028c76e82351df201f408580df01aa46a4797807d06de1db4058848f00c202e447c80bc807700cc007804d02da01dc026816d194e027409c810d022202d419b403981a201fc8354033801e0134019816d194e230c064809f000604e42818113022208bc098810d1eb100ce00780090006003401d804d0066020404d82b32ab200e4a8f80a70dc61b9403e80dd052d00e60268033056602dc1b7804d063a0c6405580810eda00e2019c2b31f4a08bc0558502803f007c0194015803e0762005c01f002a002a04fc01f013d03e600f81c88027007c009408b8116002a07bc01f246903d685a800a8053007c01440eb803e0402074c17f0015039e00f80fa81cb007c73b40e3803e263a070c01f1799037e00f8bd081bb007c12240db803e2f6a06ac01f17a5034600f8962819f007c9cd40cd803e2df2065d17f0015031e41f800a8187007c4f540bb803e542205cc01f2aa502de00f91ac816b007c63640b3803e375a058d3d3001502ae19e800a814f1b3400540a38d96) (ReplayFast.packedGroup 5 0x84054800d29a61824063866301de1de2010c003004200140068609042e02a4a6980c714b22ee2010c005000602a4006801fa9a61dbc0634005800600840028019001e01f4075801f14ca292c4ba800d0246085c003cfcd23a6001a00fc003004203ac0028019001e081401189e1189e0154091801e8047000c0078021000a03ac10280230f061e74183802502464d9404c40258006003c075807d00d227440058088804700343b1870b048201ec04f89e6804300740018019001e03ac0108023140e017c1898a1529520e82011c003001e03ac034807d040a3104590800b00b100865328c411679007e3a183068033003c00c800301321824a0687df0ff62964a874019801e00640218123003a001498e899d029e16744e1401999fa003e00c8069001e020c56f401980d2003c038801f00d2021c16b860900321904885801f004e2b54304801900fa02ec73a80c6803f1974570401b8c8201a2007c00f15b50066034800f15b6000c043807101062b0c56f8217130e001453d803d15c1003e0438069001e006404089fb00622b7a00cc01b00ce021c00782d70bc2012406089fb2052082c00c401b8006003c04389ef0062000455e400f803601a40078081010e2b7c04693348037000c00783df15860fa455a8003194602a2007c003001e019c561400f8bc2003c00d898700060014561801f040e074456a401f80d200d400f804f021601940488e24803f000c2098b6f2296039c87a401b80062b0c03480350bc2054c03d821729a60b240498f1880334104792804680230204034400f85ae021a005c743060e14cc29b906d170243d2004c59d0129001e03d8efa800b02ac0264001800601340028007001e02042d980830c12104c00c817b0c3a184400580090036008400f802300fa46ac07b80d50fea0ac4131829b280e00447858ee712ce0144184830d00023ab2008c20b229a434c8a381e71cb6192c269801080473bcc10590f2804342b41058ed8803f0134004800f010216cc0038083000a104c00c82391e2e19bc78d401b809a002400780810b66001c0418005082605ec30e8f19215e006c11c90f48037013400780810b6600140418413003200248a8800702f6187485782ad2296133430482c700fa46ac86a826303ce501c8a48e5b0c9600463b887950cc10026026800f010216cc0038083000a104c0bd861d0032004400d8009043a3bec76f8f3300fa46ac15882631dda501c0f38f290c46532c72d4009809a006c00780830102001400885b3000e104c0bd861d003200248818f2b217245ac8d580f701aa1fd403d807921b644f40f2940702ca458c0b3803a8037))) (q (ReplayFast.packedGroup 3 0x1f44b882050015000e0008069010600140018075003e004c00340038002003c03d801700d2020c00282d7000e534c001807d0032050410282ed1d8600540a8808a800700040348083000a034c00e80030b2e060a003c00f0246085c00f807d000d007e10b8017003e000200ec01d1e91000e0018c0e8037000c4e540198006291200ac00316e50026001801d00d201540048099000a00640338081029e005200cc01d001e01540348009000a4d5c0008081029e00fa000c00100350026000801b000601a404c800501020022002c05d0042001400c80030c1201a400d866300c22c2c00e810b21a21de2010c003000a) (q (ReplayFast.packedGroup 1 0x3c022800880070034000c01703a200040348083000a000c003800b01a626fa005c005000201a404180030b3a006a003c005001e021416b801b00d2) (ReplayFast.packedGroup 0 0x1002200140018c850006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40468 : (runProg 6 (evenMask 217) (s40468,get4 s40468 0) p40468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s40468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7223 u108 108),(R u1 Z3 1)⟩,⟨Z869,Z5214,Z869,Z869⟩,⟨Z1750,(R (R Z5701 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2608,(R Z6536 u28 28),Z2608,Z2608⟩⟩,⟨⟨Z185,(R (R Z4300 u90 90) u117 117),(R Z7555 u52 52),Z185⟩,⟨Z1113,(R Z5330 u90 90),Z1113,Z1113⟩,⟨Z1895,(R (R Z5852 u63 63) u127 127),Z1895,Z1895⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6718,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4551 u63 63) u127 127),(R Z7721 u52 52),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5450 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z6098,Z2067,Z2067⟩,⟨Z3323,(R Z6839 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z629 78),(R Z4792 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1582,(R Z5562 u117 117),Z1582,Z1582⟩,⟨(R u46 Z2304 46),Z6368,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3566,(R Z6978 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3895,(R Z7285 u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z5242,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1787 u43 43),Z5732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,Z6582,Z2655,Z2655⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4366 u63 63) u127 127),(R Z7591 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z5355 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1935 46),Z5974,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2964 121),Z6745,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,Z4624,(R (R Z7750 u28 28) u108 108),Z440⟩,⟨Z1375,(R (R Z5472 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6152,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z6865 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4828,Z705,Z705⟩,⟨Z1634,Z5593,Z1634,Z1634⟩,⟨(R Z2423 u43 43),(R Z6412 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,Z7039,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4046 u63 63) u127 127),Z7489,(R u1 Z38 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5270,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1822,Z5768,Z1822,Z1822⟩,⟨(R (R Z2715 u84 84) u120 120),Z6632,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4419 u63 63) u127 127),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5380 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1975 u110 110),Z6006,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6794,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4679 u117 117),Z7798,(R Z517 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5502 u63 63) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2187 u110 110),Z6208,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4857,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5616 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u80 Z2489 80),Z6452,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3689,Z7102,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4246,(R Z7512 u28 28),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),Z5298,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1857,(R Z5824 u117 117),Z1857,Z1857⟩,⟨(R Z2851 u63 63),(R Z6674 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z334,Z4490,(R Z7690 u28 28),Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z6046,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),Z6815,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z575,(R Z4768 u90 90),(R Z7832 u52 52),Z575⟩,⟨Z1498,Z5532,Z1498,Z1498⟩,⟨Z2254,Z6264,Z2254,Z2254⟩,⟨Z3510,Z6919,Z3510,Z3510⟩⟩,⟨⟨Z811,(R (R Z4893 u63 63) u127 127),Z811,Z811⟩,⟨Z1720,Z5653,Z1720,Z1720⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3778,(R Z7156 u52 52),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7238 u28 28),(R u1 Z7 1)⟩,⟨(R u20 Z879 20),Z5224,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨Z2613,(R Z6548 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7562 u52 52) u108 108),(R Z191 u84 84)⟩,⟨Z1118,(R (R Z5336 u90 90) u117 117),Z1118,Z1118⟩,⟨Z1908,(R (R Z5862 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u121 Z2952 121),Z6724,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4564,(R (R Z7728 u52 52) u108 108),(R u1 Z396 1)⟩,⟨Z1341,Z5456,Z1341,Z1341⟩,⟨(R Z2077 u120 120),Z6114,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3333,(R (R Z6846 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z641,Z4803,Z641,Z641⟩,⟨Z1591,Z5570,Z1591,Z1591⟩,⟨Z2339,Z6380,Z2339,Z2339⟩,⟨Z3589,(R Z6988 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3995,(R Z7290 u52 52),(R u65 Z26 65)⟩,⟨Z958,Z5247,Z958,Z958⟩,⟨(R Z1791 u43 43),(R (R Z5737 u63 63) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2660,(R Z6594 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z287 78),Z4380,(R (R Z7595 u28 28) u52 52),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R Z5363 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,Z5982,Z1953,Z1953⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨(R Z466 u14 14),(R Z4636 u117 117),(R (R Z7757 u28 28) u52 52),(R Z466 u14 14)⟩,⟨Z1384,(R Z5484 u117 117),Z1384,Z1384⟩,⟨(R u121 Z2126 121),(R Z6164 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,(R Z6870 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4837 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,Z5598,Z1639,Z1639⟩,⟨(R u107 Z2428 107),Z6422,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3641,(R Z7043 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4197,Z7494,(R u1 Z42 1)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨Z1829,(R (R Z5773 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2732,(R Z6640 u108 108),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z321 71),Z4430,(R Z7641 u52 52),(R u71 Z321 71)⟩,⟨(R u20 Z1183 20),(R (R Z5393 u90 90) u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1984 7),(R Z6014 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3106,Z6798,Z3106,Z3106⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4692 u63 63) u127 127),(R Z7804 u108 108),(R u107 Z523 107)⟩,⟨(R Z1445 u84 84),Z5509,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2230 107),(R Z6220 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3443,Z6894,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z790 80),Z4862,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6472,Z2507,Z2507⟩,⟨Z3703,Z7122,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4260 u90 90),Z7516,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R Z1866 u108 108),Z5830,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6684 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4510 u63 63) u127 127),(R (R Z7695 u28 28) u52 52),(R u7 Z340 7)⟩,⟨Z1235,Z5423,Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6054,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z6822,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z583 80),Z4774,(R (R Z7844 u52 52) u108 108),(R u80 Z583 80)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5538 u117 117),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2258,(R Z6280 u108 108),Z2258,Z2258⟩,⟨Z3519,Z6926,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4903 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5665,Z1729,Z1729⟩,⟨(R (R Z2585 u54 54) u58 58),Z6510,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3787,(R Z7165 u52 52),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨Z909,Z5229,Z909,Z909⟩,⟨Z1758,(R Z5713 u117 117),Z1758,Z1758⟩,⟨Z2642,(R Z6560 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4328,Z7581,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R Z5344 u90 90),Z1124,Z1124⟩,⟨(R Z1921 u117 117),Z5954,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2956 121),Z6734,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4574 u117 117),(R Z7736 u28 28),(R u65 Z421 65)⟩,⟨Z1360,(R Z5460 u117 117),Z1360,Z1360⟩,⟨(R Z2081 u120 120),Z6124,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3351,(R Z6852 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4812 u63 63) u127 127),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R Z1603 u127 127),(R (R Z5580 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2346 u110 110),Z6392,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3608,(R Z6996 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4020,Z7337,(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5256,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1797,(R Z5748 u117 117),Z1797,Z1797⟩,⟨Z2664,Z6608,Z2664,Z2664⟩⟩,⟨⟨Z292,Z4391,Z7613,Z292⟩,⟨(R u71 Z1158 71),(R (R Z5369 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,(R Z5990 u28 28),Z1960,Z1960⟩,⟨(R u121 Z3046 121),Z6759,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4647 u63 63) u127 127),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u78 Z477 78)⟩,⟨Z1390,Z5489,Z1390,Z1390⟩,⟨(R u46 Z2147 46),Z6180,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3390,(R (R Z6879 u52 52) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4843,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1643,(R Z5604 u117 117),Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6432,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3647,Z7052,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,Z7501,(R u65 Z62 65)⟩,⟨Z1050,Z5287,Z1050,Z1050⟩,⟨(R Z1844 u52 52),(R (R Z5782 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6648 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4444,(R (R Z7650 u28 28) u52 52),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5398 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1992 7),(R Z6022 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u108 108),(R Z6802 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z540,(R (R Z4708 u63 63) u127 127),(R Z7814 u108 108),Z540⟩,⟨(R (R Z1469 u30 30) u61 61),Z5516,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),Z6232,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3449,Z6898,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z4867 u63 63) u127 127),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2516 57),Z6484,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3732,(R (R Z7133 u28 28) u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4284 u90 90),(R Z7520 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5317 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1870 u108 108),(R (R Z5837 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6694 u52 52) u108 108),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4528,Z7705,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1248 57),(R (R Z5430 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R Z6062 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z6830,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4779,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨Z2262,Z6350,Z2262,Z2262⟩,⟨Z3525,Z6953,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),(R Z5200 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,(R Z5683 u117 117),Z1736,Z1736⟩,⟨Z2590,(R Z6518 u108 108),Z2590,Z2590⟩,⟨Z3805,(R Z7169 u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7276 u52 52),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5237,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1762,Z5726,Z1762,Z1762⟩,⟨Z2647,(R Z6568 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4344,(R Z7586 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R Z5350 u90 90),Z1128,Z1128⟩,⟨Z1925,Z5962,Z1925,Z1925⟩,⟨(R u121 Z2960 121),(R Z6738 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R Z7742 u28 28),(R u65 Z428 65)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨(R Z2105 u43 43),(R Z6132 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3359,(R Z6859 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4819,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5587,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6404,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3615,(R Z7020 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R Z7356 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z5264 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨Z2700,Z6620,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z306 7),(R Z4407 u117 117),(R Z7623 u108 108),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5375 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1969,Z5998,Z1969,Z1969⟩,⟨(R u121 Z3059 121),Z6772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4666,(R Z7780 u52 52),(R Z490 u90 90)⟩,⟨Z1426,Z5494,Z1426,Z1426⟩,⟨(R Z2160 u58 58),Z6192,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3417,Z6885,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),Z4849,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,Z5611,Z1650,Z1650⟩,⟨Z2459,(R Z6442 u52 52),Z2459,Z2459⟩,⟨Z3661,Z7090,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4226,Z7506,(R u65 Z67 65)⟩,⟨Z1070,Z5292,Z1070,Z1070⟩,⟨Z1850,Z5817,Z1850,Z1850⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6660 u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4470,(R Z7676 u52 52),(R u71 Z330 71)⟩,⟨Z1210,(R Z5406 u90 90),Z1210,Z1210⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6810,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z555,(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7825 u52 52),Z555⟩,⟨Z1487,Z5525,Z1487,Z1487⟩,⟨(R (R u107 Z2239 107) u108 108),Z6252,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4882 u63 63) u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1703 65),(R Z5643 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2542 121),(R Z6494 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,Z7147,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4291 u90 90),Z7539,(R u20 Z160 20)⟩,⟨Z1106,(R (R Z5323 u90 90) u117 117),Z1106,Z1106⟩,⟨Z1885,(R Z5843 u117 117),Z1885,Z1885⟩,⟨(R u57 Z2939 57),(R Z6710 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4540 u117 117),(R Z7714 u108 108),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5439 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2052,Z6080,Z2052,Z2052⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩,⟨⟨(R Z621 u14 14),(R Z4787 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1577 u63 63),(R (R Z5550 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3531,(R Z6961 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),(R Z5206 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R Z5689 u117 117),Z1743,Z1743⟩,⟨Z2599,(R Z6528 u52 52),Z2599,Z2599⟩,⟨Z3826,Z7210,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z7227,(R u1 Z4 1)⟩,⟨Z873,Z5215,Z873,Z873⟩,⟨Z1751,(R Z5703 u117 117),Z1751,Z1751⟩,⟨Z2610,(R Z6538 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R Z188 u84 84),(R Z4306 u90 90),(R Z7557 u108 108),(R Z188 u84 84)⟩,⟨Z1114,(R Z5333 u90 90),Z1114,Z1114⟩,⟨Z1897,(R Z5853 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6719,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,Z4559,(R Z7723 u108 108),Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z5452,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2069,Z6100,Z2069,Z2069⟩,⟨Z3325,(R Z6841 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z631 78),(R Z4793 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1584,(R (R Z5565 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2310,Z6370,Z2310,Z2310⟩,⟨Z3568,(R Z6980 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,(R Z7287 u108 108),(R u65 Z23 65)⟩,⟨Z943,(R Z5243 u117 117),Z943,Z943⟩,⟨Z1788,Z5733,Z1788,Z1788⟩,⟨Z2657,Z6584,Z2657,Z2657⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4367 u63 63) u127 127),(R Z7592 u28 28),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5356 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1937,Z5976,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6750,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z456,Z4626,(R (R Z7752 u28 28) u52 52),Z456⟩,⟨Z1378,Z5481,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6154 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3378,Z6866,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4830,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1635 80),(R Z5594 u117 117),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2425 u63 63),Z6416,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3632,Z7040,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4047 u63 63) u127 127),Z7490,(R u1 Z39 1)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z1823,Z5769,Z1823,Z1823⟩,⟨(R Z2716 u84 84),Z6634,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4420 u63 63) u127 127),Z7635,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1976 u110 110),Z6008,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6795,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),Z4688,(R Z7799 u108 108),(R Z518 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5504 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2188 u108 108) u110 110),Z6212,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R Z4858 u63 63) u127 127),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u1 Z1663 1),Z5625,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u80 Z2490 80),(R Z6456 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3690,Z7113,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z87,Z4248,Z7513,Z87⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z1860,Z5826,Z1860,Z1860⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6676 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4494,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5417 u63 63) u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2016 71),Z6048,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R Z6816 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4771,(R Z7833 u108 108),(R u80 Z577 80)⟩,⟨Z1499,Z5534,Z1499,Z1499⟩,⟨Z2255,Z6268,Z2255,Z2255⟩,⟨Z3512,Z6920,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4897 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5656,Z1723,Z1723⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6504,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,Z7158,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,Z7243,(R u1 Z9 1)⟩,⟨Z881,Z5225,Z881,Z881⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨Z2632,(R Z6550 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7566 u52 52),(R Z192 u84 84)⟩,⟨Z1119,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R Z1918 u117 117),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2953 121),Z6725,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4566,(R Z7729 u108 108),(R u1 Z398 1)⟩,⟨Z1352,Z5457,Z1352,Z1352⟩,⟨Z2078,Z6116,Z2078,Z2078⟩,⟨Z3335,Z6848,Z3335,Z3335⟩⟩,⟨⟨Z644,Z4806,Z644,Z644⟩,⟨Z1600,(R (R Z5571 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2342 u110 110),Z6382,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3591,(R Z6990 u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3999,Z7308,(R u65 Z27 65)⟩,⟨Z961,Z5248,Z961,Z961⟩,⟨(R u107 Z1793 107),Z5741,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2661,(R Z6596 u52 52),Z2661,Z2661⟩⟩,⟨⟨(R u78 Z288 78),Z4383,(R Z7596 u28 28),(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),(R Z5365 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5984,Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4644,(R Z7758 u28 28),(R u78 Z467 78)⟩,⟨Z1386,Z5486,Z1386,Z1386⟩,⟨(R u121 Z2128 121),Z6168,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,(R Z6874 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4838,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),Z5601,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2429,Z6424,Z2429,Z2429⟩,⟨Z3642,Z7047,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4199,Z7496,(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5276 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1831,(R Z5775 u117 117),Z1831,Z1831⟩,⟨Z2735,Z6642,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z322 71),Z4431,(R Z7643 u28 28),(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R Z5395 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1986 7),(R Z6016 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3115,Z6799,Z3115,Z3115⟩⟩,⟨⟨(R u107 Z529 107),Z4702,(R Z7808 u108 108),(R u107 Z529 107)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5510,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2232 107),Z6224,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3445,Z6895,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z794 80),Z4863,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z6476,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,Z7123,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u90 90),Z7517,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨Z1867,(R (R Z5831 u63 63) u127 127),Z1867,Z1867⟩,⟨(R (R Z2876 u120 120) u127 127),Z6686,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4511 u63 63) u127 127),(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5424,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),Z6056,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),Z6824,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4776,(R Z7845 u108 108),(R u80 Z584 80)⟩,⟨(R u126 Z1541 126),(R (R Z5541 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2259,Z6284,Z2259,Z2259⟩,⟨Z3521,(R Z6930 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R Z5195 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1732,Z5670,Z1732,Z1732⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6512,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3789,Z7166,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7252 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5231 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨Z2643,(R (R Z6562 u28 28) u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,Z7583,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R Z5345 u90 90),Z1125,Z1125⟩,⟨(R Z1922 u117 117),Z5956,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2957 121),Z6735,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4575 u117 117),(R (R Z7737 u28 28) u108 108),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R (R Z5463 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),Z6126,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3352,Z6856,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4815,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R Z1604 u127 127),(R Z5582 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6394 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3610,(R (R Z6997 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4024,Z7346,(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z5257 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1799 107),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2665,Z6610,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z293 78),Z4392,(R Z7614 u108 108),(R u78 Z293 78)⟩,⟨(R u71 Z1161 71),(R Z5371 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1962,(R Z5992 u28 28),Z1962,Z1962⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4648 u63 63) u127 127),(R (R Z7765 u28 28) u108 108),(R u78 Z479 78)⟩,⟨Z1391,(R Z5490 u117 117),Z1391,Z1391⟩,⟨(R u46 Z2149 46),Z6184,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3412,(R Z6880 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4845 u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5607 u63 63) u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u107 Z2440 107),(R Z6434 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3649,(R Z7066 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4214,(R Z7502 u28 28),(R u65 Z63 65)⟩,⟨Z1051,(R Z5288 u117 117),Z1051,Z1051⟩,⟨Z1845,(R Z5784 u117 117),Z1845,Z1845⟩,⟨(R u126 Z2815 126),Z6650,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4464,Z7662,(R u71 Z327 71)⟩,⟨(R u56 Z1197 56),(R Z5401 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1993 7),(R Z6024 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u108 108),(R Z6804 u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z546,(R Z4714 u117 117),(R Z7821 u52 52),Z546⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5517 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6240,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3498,(R Z6899 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4877,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u65 Z1698 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2518 57),(R Z6486 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3752,(R (R Z7135 u28 28) u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4286 u90 90),(R (R Z7527 u28 28) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5319 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R Z5839 u117 117),Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6698 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4531,Z7707,(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5431,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2042 56),(R Z6064 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3306 126),Z6831,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z599,Z4782,Z599,Z599⟩,⟨Z1554,Z5546,Z1554,Z1554⟩,⟨(R Z2263 u43 43),Z6352,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3527,Z6954,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z851 65),(R Z5201 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,Z5685,Z1739,Z1739⟩,⟨Z2592,(R Z6520 u108 108),Z2592,Z2592⟩,⟨Z3823,Z7202,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7279 u108 108),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z5239,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1763,(R Z5728 u117 117),Z1763,Z1763⟩,⟨Z2648,Z6572,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4346,(R Z7588 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1129,Z1129⟩,⟨(R u46 Z1926 46),Z5964,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2961 121),Z6741,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4586 u63 63) u127 127),(R Z7743 u28 28),(R u65 Z430 65)⟩,⟨Z1370,Z5468,Z1370,Z1370⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6136,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3372,Z6862,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4822 u117 117),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5588,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6406,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3616,Z7022,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,(R Z4034 u117 117),(R (R Z7358 u28 28) u108 108),Z35⟩,⟨(R u20 Z982 20),Z5266,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1818,(R Z5764 u117 117),Z1818,Z1818⟩,⟨Z2706,(R Z6622 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z308 7),(R Z4408 u117 117),(R Z7625 u52 52),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5376 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1971 u110 110),Z6000,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6774,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z493,Z4668,(R Z7785 u52 52),Z493⟩,⟨Z1427,(R Z5495 u117 117),Z1427,Z1427⟩,⟨Z2171,(R Z6194 u28 28),Z2171,Z2171⟩,⟨Z3420,Z6887,Z3420,Z3420⟩⟩,⟨⟨(R u71 Z746 71),Z4852,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1651 80),Z5612,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u46 Z2465 46),(R Z6444 u52 52),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3663,(R Z7091 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,Z7507,(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5294 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1851,(R Z5819 u117 117),Z1851,Z1851⟩,⟨Z2825,Z6664,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4471,(R Z7678 u108 108),(R u71 Z331 71)⟩,⟨Z1222,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z6032,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),Z6811,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z561,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7827 u108 108),Z561⟩,⟨Z1495,Z5527,Z1495,Z1495⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6254 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3505,Z6906,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z803 80),Z4883,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1704 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6496 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,Z7153,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4292 u90 90),Z7541,(R u20 Z161 20)⟩,⟨Z1108,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1108,Z1108⟩,⟨Z1888,(R (R Z5846 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2941 57),(R Z6712 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4546,Z7715,(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R Z5442 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2057,Z6084,Z2057,Z2057⟩,⟨Z3320,(R Z6835 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z623 u14 14),(R Z4788 u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1579 u63 63),Z5559,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2299 46),Z6360,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3534,Z6965,Z3534,Z3534⟩⟩,⟨⟨Z859,(R (R (R Z5207 u63 63) u90 90) u127 127),Z859,Z859⟩,⟨Z1744,Z5691,Z1744,Z1744⟩,⟨Z2602,Z6530,Z2602,Z2602⟩,⟨Z3827,Z7216,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3833,(R Z7234 u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z875 20),Z5217,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1752,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1752,Z1752⟩,⟨Z2611,(R Z6542 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z189,(R Z4308 u90 90),(R Z7559 u52 52),Z189⟩,⟨Z1115,(R Z5334 u90 90),Z1115,Z1115⟩,⟨Z1899,(R (R Z5856 u63 63) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2950 121),Z6720,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4560,(R Z7725 u52 52),(R u1 Z389 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5453 u63 63) u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2071,Z6104,Z2071,Z2071⟩,⟨Z3326,(R Z6843 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z632 78),(R Z4797 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1585,Z5566,Z1585,Z1585⟩,⟨Z2332,Z6374,Z2332,Z2332⟩,⟨Z3570,(R Z6982 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3983,(R (R Z7288 u52 52) u108 108),(R u65 Z24 65)⟩,⟨Z954,Z5245,Z954,Z954⟩,⟨(R Z1789 u43 43),(R Z5734 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,(R Z6588 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z270,Z4371,(R (R Z7593 u28 28) u108 108),Z270⟩,⟨(R u7 Z1141 7),(R Z5361 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1939 46),Z5978,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6751,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4628,(R Z7753 u28 28),(R Z461 u14 14)⟩,⟨Z1379,Z5482,Z1379,Z1379⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6160,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3380,(R Z6867 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4832,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z5596,Z1637,Z1637⟩,⟨(R (R Z2426 u43 43) u63 63),Z6418,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3633,Z7041,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4192 u90 90),(R Z7491 u28 28),(R u1 Z40 1)⟩,⟨Z1027,Z5272,Z1027,Z1027⟩,⟨Z1825,(R Z5770 u117 117),Z1825,Z1825⟩,⟨(R (R Z2717 u84 84) u120 120),Z6636,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,Z7638,(R u71 Z319 71)⟩,⟨Z1177,(R Z5390 u90 90),Z1177,Z1177⟩,⟨Z1977,Z6010,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6796 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4690 u63 63) u127 127),Z7800,(R Z519 u43 43)⟩,⟨(R Z1443 u90 90),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2226 107),Z6214,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3430,Z6892,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4860,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2500 80),Z6460,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3691,(R Z7114 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4251 u63 63) u127 127),Z7514,Z88⟩,⟨Z1077,(R (R Z5302 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1863,(R (R Z5827 u63 63) u127 127),Z1863,Z1863⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6680,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4498 u117 117),(R Z7692 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5420,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z6050,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z6818,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4772,(R Z7835 u52 52),(R u80 Z578 80)⟩,⟨(R u126 Z1530 126),Z5535,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2256,Z6272,Z2256,Z2256⟩,⟨Z3515,Z6921,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z817 1),(R Z4899 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6506,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z7159 u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R Z7244 u108 108),(R u1 Z11 1)⟩,⟨Z882,Z5227,Z882,Z882⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R Z2634 u52 52),(R Z6552 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z194,Z4313,(R Z7568 u28 28),Z194⟩,⟨Z1121,(R Z5341 u90 90),Z1121,Z1121⟩,⟨Z1919,(R (R Z5868 u63 63) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2954 121),Z6726,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R Z7732 u52 52),(R u65 Z415 65)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R Z2079 u120 120),Z6118,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3337,Z6849,Z3337,Z3337⟩⟩,⟨⟨Z651,(R Z4809 u117 117),Z651,Z651⟩,⟨(R Z1601 u127 127),(R (R Z5576 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2344 u110 110),Z6384,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3593,(R Z6993 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4004,Z7309,(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z5250,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1794,(R (R Z5742 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2662,Z6600,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z290 78),Z4384,Z7607,(R u78 Z290 78)⟩,⟨(R u7 Z1148 7),(R Z5366 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1956,Z5986,Z1956,Z1956⟩,⟨(R u57 Z3022 57),Z6756,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z470,(R (R Z4645 u63 63) u127 127),(R (R Z7759 u28 28) u108 108),Z470⟩,⟨Z1388,(R (R Z5487 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3386,(R Z6876 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4839,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,Z5602,Z1641,Z1641⟩,⟨(R u107 Z2432 107),Z6428,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4206,(R Z7497 u108 108),(R u1 Z44 1)⟩,⟨Z1047,Z5285,Z1047,Z1047⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z6644,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4432,(R Z7646 u28 28),(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1987 7),Z6018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3118 u108 108),Z6800,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4706 u63 63) u127 127),Z7811,(R u107 Z535 107)⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨(R u107 Z2233 107),(R Z6226 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3446,Z6896,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4864 u117 117),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),(R Z6478 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,(R Z7124 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4268 u90 90),(R Z7518 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5312 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1868 u108 108),(R Z5833 u117 117),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6688,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4515,Z7700,(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5427 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),Z6058,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6825 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z586,Z4777,(R Z7848 u52 52),Z586⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5543,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2260,(R Z6288 u52 52),Z2260,Z2260⟩,⟨Z3522,Z6931,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),(R Z5196 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1734,(R (R Z5671 u63 63) u127 127),Z1734,Z1734⟩,⟨Z2587,Z6514,Z2587,Z2587⟩,⟨Z3801,(R Z7167 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R (R Z7253 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5234 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1760,(R (R Z5716 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2645,(R (R Z6564 u28 28) u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,(R Z7584 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5346 u90 90),Z1126,Z1126⟩,⟨(R Z1923 u117 117),Z5958,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2958 121),Z6736,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4576 u117 117),(R (R Z7739 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5465,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨Z3353,Z6857,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z683 78),Z4816,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1605 u127 127),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6398,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3613,(R (R Z6999 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4026,Z7348,(R u65 Z32 65)⟩,⟨(R u20 Z971 20),Z5258,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u107 Z1805 107),(R (R Z5752 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2694,(R Z6614 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z296,Z4396,Z7615,Z296⟩,⟨(R u71 Z1163 71),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R u121 Z3048 121),Z6766,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z481,(R Z4659 u117 117),(R (R Z7766 u28 28) u52 52),Z481⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2151,Z6188,Z2151,Z2151⟩,⟨Z3413,(R Z6883 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4847,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1646 80),Z5609,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2451 u127 127),(R Z6436 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3651,Z7082,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,Z7503,(R u65 Z64 65)⟩,⟨Z1054,Z5290,Z1054,Z1054⟩,⟨Z1847,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1847,Z1847⟩,⟨(R u126 Z2816 126),Z6652,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4466 u63 63) u127 127),(R Z7663 u108 108),(R u71 Z328 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u7 Z1995 7),Z6026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3123 u108 108),Z6807,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z548,(R Z4716 u117 117),(R Z7823 u108 108),Z548⟩,⟨(R (R Z1472 u30 30) u61 61),Z5521,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6244,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3500,Z6900,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4879 u117 117),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u65 Z1700 65),Z5638,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6488 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,Z7140,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4288 u90 90),(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z5320 u90 90),Z1103,Z1103⟩,⟨Z1873,Z5841,Z1873,Z1873⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6700 u108 108),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4534,(R Z7708 u108 108),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z5433,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2044 56),Z6068,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6832,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z615,(R (R Z4783 u63 63) u127 127),Z615,Z615⟩,⟨Z1556,(R Z5547 u117 117),Z1556,Z1556⟩,⟨(R Z2264 u43 43),Z6354,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3528,(R Z6955 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z853 65),(R Z5202 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1740,(R (R Z5686 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2596,Z6524,Z2596,Z2596⟩,⟨Z3824,Z7203,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7281 u52 52),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5240,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1764,Z5730,Z1764,Z1764⟩,⟨Z2649,Z6576,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u117 117),(R Z7589 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5352 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z5966,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6743,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4587 u63 63) u127 127),(R (R Z7746 u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1372,(R Z5469 u117 117),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6144,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3373,Z6863,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z4825 u63 63) u127 127),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5590,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6408,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3617,(R Z7023 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4036 u117 117),(R (R Z7360 u28 28) u52 52),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5267 u63 63) u127 127),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R Z2713 u120 120),Z6626,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4416,(R (R Z7628 u52 52) u108 108),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5377 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1972 u110 110),Z6002,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,(R Z6775 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z514,(R (R Z4670 u63 63) u127 127),(R Z7787 u108 108),Z514⟩,⟨Z1430,(R (R Z5498 u63 63) u127 127),Z1430,Z1430⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6196 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),Z4853,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1652 80),(R Z5613 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6448,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3665,Z7096,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4239 u117 117),(R Z7508 u108 108),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1854,Z5821,Z1854,Z1854⟩,⟨(R u56 Z2826 56),(R Z6668 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4475,(R Z7688 u28 28),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5408 u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2010 71),Z6036,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3197 126),Z6813,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4730 u63 63) u127 127),(R (R Z7828 u52 52) u108 108),(R u80 Z573 80)⟩,⟨Z1496,(R Z5528 u117 117),Z1496,Z1496⟩,⟨(R u107 Z2241 107),(R Z6256 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3506,(R Z6915 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z804 80),Z4887,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1706,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1706,Z1706⟩,⟨(R u121 Z2548 121),Z6498,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,(R Z7154 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z163,(R Z4294 u90 90),Z7547,Z163⟩,⟨Z1109,(R Z5327 u90 90),Z1109,Z1109⟩,⟨Z1893,(R Z5848 u117 117),Z1893,Z1893⟩,⟨(R u57 Z2946 57),Z6713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4548,(R Z7716 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1282 u90 90),Z5444,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2058,(R Z6088 u108 108),Z2058,Z2058⟩,⟨Z3321,Z6836,Z3321,Z3321⟩⟩,⟨⟨Z625,(R Z4789 u90 90),Z625,Z625⟩,⟨Z1580,Z5560,Z1580,Z1580⟩,⟨(R u46 Z2300 46),(R Z6362 u28 28),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3563,(R Z6972 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z864,Z5211,Z864,Z864⟩,⟨Z1746,(R (R Z5692 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2605,Z6532,Z2605,Z2605⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3835,(R Z7236 u52 52),(R u1 Z6 1)⟩,⟨(R u20 Z877 20),(R (R Z5221 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1753,(R (R Z5707 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2612,(R Z6544 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7560,(R Z190 u84 84)⟩,⟨Z1116,(R Z5335 u90 90),Z1116,Z1116⟩,⟨Z1902,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2951 121),Z6723,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4562,(R Z7727 u108 108),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5454,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z6108,Z2074,Z2074⟩,⟨Z3328,(R (R Z6844 u28 28) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1590,(R Z5568 u117 117),Z1590,Z1590⟩,⟨Z2336,Z6376,Z2336,Z2336⟩,⟨Z3572,Z6986,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3984,(R Z7289 u108 108),(R u65 Z25 65)⟩,⟨Z956,(R (R Z5246 u63 63) u127 127),Z956,Z956⟩,⟨(R Z1790 u43 43),Z5736,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,Z6592,Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),Z4379,(R Z7594 u28 28),(R Z272 u14 14)⟩,⟨(R u7 Z1143 7),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,Z5980,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6752,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4635 u117 117),(R Z7754 u28 28),(R Z462 u14 14)⟩,⟨Z1381,Z5483,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6162 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3382,Z6869,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4833,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),(R (R Z5597 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6420,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3635,Z7042,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4196,Z7492,(R u1 Z41 1)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨Z1827,Z5772,Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6638 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4427,(R Z7639 u108 108),(R u71 Z320 71)⟩,⟨Z1182,(R Z5391 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6012,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3102,Z6797,Z3102,Z3102⟩⟩,⟨⟨Z522,(R (R Z4691 u63 63) u127 127),Z7803,Z522⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5508 u63 63) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2228 107),Z6216,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3441,Z6893,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4861,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u1 Z1668 1),(R Z5628 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6468,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3696,(R Z7116 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4252 u63 63) u127 127),Z7515,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5306 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z1865 u108 108),(R Z5828 u117 117),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6682 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R (R Z7693 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5421,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z6821,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z580,Z4773,(R Z7843 u108 108),Z580⟩,⟨(R u126 Z1535 126),Z5536,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2257,Z6276,Z2257,Z2257⟩,⟨Z3517,Z6925,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R (R Z5662 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z6508,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3784,(R Z7163 u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7246 u52 52),(R u1 Z12 1)⟩,⟨Z897,Z5228,Z897,Z897⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R Z2635 u52 52),(R (R Z6554 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4316,(R Z7578 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5342 u90 90),Z1123,Z1123⟩,⟨(R Z1920 u117 117),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),(R Z6727 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4568,(R Z7735 u28 28),(R u65 Z418 65)⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨(R Z2080 u120 120),Z6120,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3341,Z6851,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4811,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1602 u127 127),(R Z5577 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2345 u110 110),(R Z6386 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3594,(R Z6995 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4010,(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z5251,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1796 107),(R (R Z5746 u63 63) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2663,Z6604,Z2663,Z2663⟩⟩,⟨⟨(R u78 Z291 78),Z4390,(R Z7608 u108 108),(R u78 Z291 78)⟩,⟨(R u7 Z1149 7),(R Z5367 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6757,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4646 u63 63) u127 127),(R (R Z7761 u28 28) u52 52),(R u78 Z473 78)⟩,⟨Z1389,Z5488,Z1389,Z1389⟩,⟨(R u46 Z2141 46),Z6178,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3388,Z6877,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4842,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1642 80),Z5603,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u107 Z2434 107),Z6430,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3645,(R Z7051 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4208,(R Z7499 u52 52),(R u1 Z45 1)⟩,⟨Z1049,Z5286,Z1049,Z1049⟩,⟨Z1836,(R (R Z5778 u63 63) u127 127),Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6646 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4442,(R (R Z7648 u28 28) u108 108),(R u71 Z325 71)⟩,⟨(R u20 Z1194 20),(R Z5397 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1990 7),Z6020,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3119,Z6801,Z3119,Z3119⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4707 u63 63) u127 127),(R Z7812 u108 108),(R u107 Z538 107)⟩,⟨Z1461,Z5513,Z1461,Z1461⟩,⟨(R u107 Z2234 107),(R Z6228 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3447,(R Z6897 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4866,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u65 Z1694 65),(R Z5634 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),(R Z6480 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3729,(R Z7126 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4272 u90 90),Z7519,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5316 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u108 108),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2888 56),(R Z6692 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4524,(R Z7703 u52 52),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),Z5429,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2024,Z6060,Z2024,Z2024⟩,⟨(R u126 Z3302 126),(R Z6829 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4778,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5544,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2261,Z6292,Z2261,Z2261⟩,⟨Z3524,(R Z6949 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),(R Z5198 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z5681,Z1735,Z1735⟩,⟨Z2589,Z6516,Z2589,Z2589⟩,⟨Z3803,(R (R Z7168 u52 52) u108 108),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7256 u28 28),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5235,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,Z5725,Z1761,Z1761⟩,⟨Z2646,(R Z6566 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,Z7585,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R Z5347 u90 90),Z1127,Z1127⟩,⟨Z1924,Z5960,Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z6737,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4582,(R Z7740 u28 28),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2093 57),(R Z6130 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z684 78),Z4818,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1606,(R (R Z5586 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6400,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3614,Z7017,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4028,(R Z7349 u108 108),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),Z5261,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u107 Z1808 107),Z5761,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2695,(R Z6616 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z304 7),Z4399,(R Z7616 u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5374 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1966,Z5996,Z1966,Z1966⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6768,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4660 u117 117),(R (R Z7768 u28 28) u52 52),(R u78 Z484 78)⟩,⟨Z1393,(R (R Z5493 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u46 Z2154 46),Z6190,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3415,Z6884,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4848 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1649 80),Z5610,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨Z3654,Z7084,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,Z7504,(R u65 Z65 65)⟩,⟨Z1060,(R (R Z5291 u63 63) u127 127),Z1060,Z1060⟩,⟨Z1848,(R (R Z5788 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z6656,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4467 u63 63) u127 127),(R Z7671 u52 52),(R u71 Z329 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5403 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u7 Z1996 7),Z6028,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,(R (R (R Z4718 u63 63) u117 117) u127 127),Z7824,Z550⟩,⟨Z1485,Z5524,Z1485,Z1485⟩,⟨(R (R u107 Z2238 107) u108 108),Z6248,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3501,Z6903,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4881,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1701 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7143 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4290 u90 90),Z7534,Z141⟩,⟨Z1105,(R Z5321 u90 90),Z1105,Z1105⟩,⟨Z1879,(R (R Z5842 u63 63) u127 127),Z1879,Z1879⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6708,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4539 u117 117),Z7713,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1277 121),Z5436,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2047 56),Z6076,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨(R Z620 u14 14),(R Z4786 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1574,Z5549,Z1574,Z1574⟩,⟨(R Z2266 u43 43),Z6356,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3530,(R Z6957 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z854 65),(R Z5203 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5687,Z1741,Z1741⟩,⟨Z2598,(R Z6526 u52 52),Z2598,Z2598⟩,⟨Z3825,Z7204,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7283 u108 108),(R u65 Z21 65)⟩,⟨Z917,Z5241,Z917,Z917⟩,⟨Z1765,(R (R Z5731 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2652,Z6580,Z2652,Z2652⟩⟩,⟨⟨Z247,Z4364,(R Z7590 u28 28),Z247⟩,⟨(R u7 Z1135 7),(R Z5353 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z5968,Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6744 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z436,(R (R Z4588 u63 63) u127 127),(R Z7749 u28 28),Z436⟩,⟨Z1373,Z5471,Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,Z6864,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4826,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5591,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,⟨Z3619,Z7026,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4042,(R Z7381 u52 52),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5269,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1820,(R (R Z5767 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R Z2714 u84 84) u120 120),Z6628,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4418 u63 63) u127 127),(R Z7632 u52 52),(R u7 Z310 7)⟩,⟨(R u71 Z1172 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1974 u110 110),Z6004,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6793,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4671 u63 63) u127 127),(R Z7789 u52 52),(R Z515 u43 43)⟩,⟨Z1439,(R Z5499 u117 117),Z1439,Z1439⟩,⟨(R (R Z2185 u108 108) u110 110),Z6200,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),Z4854,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,Z5615,Z1654,Z1654⟩,⟨Z2488,Z6450,Z2488,Z2488⟩,⟨Z3668,(R Z7097 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),(R Z7510 u52 52),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R (R Z5297 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1856,(R (R Z5822 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u56 Z2828 56),Z6672,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4488,(R Z7689 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),Z6040,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3199 126),(R Z6814 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,(R (R Z4731 u63 63) u127 127),(R Z7830 u52 52),Z574⟩,⟨Z1497,(R (R Z5531 u63 63) u127 127),Z1497,Z1497⟩,⟨Z2253,Z6260,Z2253,Z2253⟩,⟨Z3509,Z6918,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4888 u63 63) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1712,(R (R Z5652 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3776,Z7155,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4298 u90 90) u117 117),Z7551,Z182⟩,⟨Z1112,(R Z5328 u90 90),Z1112,Z1112⟩,⟨Z1894,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1894,Z1894⟩,⟨(R u57 Z2947 57),Z6717,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4549 u63 63) u127 127),(R Z7719 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5447,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6092,Z2061,Z2061⟩,⟨Z3322,(R Z6837 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z628 78),(R Z4791 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1581,Z5561,Z1581,Z1581⟩,⟨(R u46 Z2302 46),(R Z6364 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩,⟨⟨(R u20 Z866 20),Z5212,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1749,(R (R Z5697 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2607,(R Z6534 u28 28),Z2607,Z2607⟩,⟨Z3829,Z7222,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40468 ok40468)
