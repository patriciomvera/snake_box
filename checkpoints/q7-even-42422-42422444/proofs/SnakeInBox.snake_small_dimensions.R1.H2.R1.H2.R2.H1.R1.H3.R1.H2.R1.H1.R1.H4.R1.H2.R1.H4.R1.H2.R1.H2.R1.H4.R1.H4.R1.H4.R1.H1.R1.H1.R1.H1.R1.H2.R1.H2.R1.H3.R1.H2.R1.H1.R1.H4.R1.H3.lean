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
private def s29870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864793387331960843) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 1117015860944044084) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 7231799291609604079624) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130791) (lf 122058139484248) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 1117015861950873696) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 9150503897146556252218) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (lf 3277077)) (node (node (lf 12013723795) (lf 8412616101106624823320) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780440) (lf 9150539935839179931724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 999880487445659668) (lf 1826911) (lf 1826911)) (lf 3293515)) (node (node (lf 6375596059) (lf 7822338316140471222316) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 1103496267982045206) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 882806693175001126) (lf 131407143297191) (lf 131407143297191)) (lf 864774700399067160))) (node (node (node (lf 1597575) (lf 954868683447631936) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8265006136212335362102) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 7674593206973476683784) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153058410315284664) (lf 936856480538820676) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13758472325) (lf 7084324427007554584600) (lf 13758472325) (lf 13758472325)) (node (lf 864788446912544912) (lf 8265042170506912530496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 7453223273088327909388) (lf 123709085556937) (lf 123709085556937)) (lf 3408169)) (node (node (lf 84022336846697872777953286) (lf 9150593950447406153752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855786745484361882) (lf 1026937270387376212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321425) (lf 1044943975268007958) (lf 15101321425) (lf 15101321425)) (lf 3375461)) (node (node (lf 15101075615) (lf 1035922479409578028) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 1103490771497566246) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080077512) (lf 127554489614374) (lf 136355080077512) (lf 136355080077512)) (lf 918828887084204043))) (node (node (node (lf 2483200005) (lf 1026930675263766600) (lf 2483200005) (lf 2483200005)) (node (lf 1351104630041640972) (lf 8265096208204882935862) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388872717) (lf 101164197281800) (lf 44535388872717) (lf 44535388872717)) (node (lf 17249018049) (lf 1071971067906162768) (lf 17249018049) (lf 17249018049))) (node (node (lf 1433735) (lf 1035911484024455192) (lf 1433735) (lf 1433735)) (node (lf 169328347856932) (lf 8412724209487914467392) (lf 169328347856932) (lf 169328347856932)) (node (lf 16376307908) (lf 7674737324360576057356) (lf 16376307908) (lf 16376307908)) (lf 3522869)) (node (node (lf 10268893333) (lf 1116987273641361452) (lf 10268893333) (lf 10268893333)) (node (lf 96111964126363120197550110) (lf 1103463281693196296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 747687704002871332) (lf 1876069) (lf 1876069)) (lf 3375473)) (node (node (lf 11476967587) (lf 1026922976333217844) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 134703463465030) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040902862) (lf 127555698294832) (lf 16040902862) (lf 16040902862)) (lf 109960491499572))) (node (node (node (lf 581639) (lf 1026937272601968724) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 7822284280641524072506) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 936823495189987336) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260681)) (node (node (lf 14026940557) (lf 8264979098121896673304) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 8412670170690432434248) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 792714904183635988) (lf 48933972287513) (lf 48933972287513)) (lf 3547567)) (node (node (lf 1269907) (lf 9150422824656682041388) (lf 1269907) (lf 1269907)) (node (lf 21475369022) (lf 1103512759717183496) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 7674728330355460833316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3187075)) (node (node (lf 55528894341157) (lf 109958276907060) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512067) (lf 134704133767248) (lf 13490512067) (lf 13490512067)) (node (lf 2007267) (lf 127555160703024) (lf 2007267) (lf 2007267)) (lf 136348770959412)))) (node (node (node (node (lf 155659) (lf 1008908580441292858) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 126450951569460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147973) (lf 7305604282303086018568) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781943) (lf 7674728344649111994430) (lf 16577781943) (lf 16577781943))) (node (node (lf 614411) (lf 125351439925259) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 954865382698156090) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 1044916486805815308) (lf 16040714439) (lf 16040714439)) (lf 3227927)) (node (node (lf 10182836929063844724740) (lf 7822338305145354944536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 9150593979034708475980) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 828753600967917590) (lf 15101321375) (lf 15101321375)) (lf 3211601)) (node (node (lf 1302683) (lf 8265096202707324796972) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 1103475378200330276) (lf 5033746499) (lf 5033746499)) (node (lf 8781695141208057757862) (lf 101166210547750) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1008889888475185176))) (node (node (node (lf 1335443) (lf 1026926277485690944) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 9150449851752004452406) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 7231889363602151653384) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105581) (lf 1044946177512521798) (lf 2105581) (lf 2105581))) (node (node (lf 253969) (lf 8412490000317058220056) (lf 253969) (lf 253969)) (node (lf 105564995960976) (lf 9150485886046581620800) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 7010528436916257636364) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 9150620972045170425880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 1117009263874359380) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 999881586957287446) (lf 1859683) (lf 1859683)) (lf 3506533)) (node (node (lf 1581201) (lf 864791188308672564) (lf 1581201) (lf 1581201)) (node (lf 112713432342723) (lf 1103478677137915946) (lf 112713432342723) (lf 112713432342723)) (node (lf 1630363545428901930) (lf 1044931881982099498) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035922479140667403))) (node (node (node (lf 10000343173) (lf 109960223342664) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 9150539923744552026166) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 855758701897170952) (lf 130306155323595) (lf 130306155323595)) (lf 3227907)) (node (node (lf 1695919) (lf 7084369463003828371480) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 1026926275271098432) (lf 169328347742228) (lf 169328347742228)) (node (lf 14966907031) (lf 828744804740546580) (lf 14966907031) (lf 14966907031)) (lf 3359035)) (node (node (lf 12416393367) (lf 7527091331768779194412) (lf 12416393367) (lf 12416393367)) (node (lf 106115691372719) (lf 1103473177297993736) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 1044928583044513828) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3482023)) (node (node (lf 12013854883) (lf 918839882200645684) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 134706147819630) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407076245678) (lf 7674728336952530599984) (lf 131407076245678) (lf 131407076245678)) (lf 123154362794036))) (node (node (node (lf 1630343) (lf 116555346771979) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 9150449853951027707962) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 1071931485487562760) (lf 5436465223) (lf 5436465223)) (lf 3244301)) (node (node (lf 1450129) (lf 9150422813661565763608) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 8486511190180933402696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 127555698065428) (lf 66526963769369) (lf 66526963769369)) (lf 3342661)) (node (node (lf 1269909) (lf 8265006130714777223212) (lf 1269909) (lf 1269909)) (node (lf 106115691389105) (lf 1103473177566429196) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808136231) (lf 1044949473765752868) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 125355869642914) (lf 1026932871938015284) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503777987) (lf 134706147213400) (lf 15503777987) (lf 15503777987)) (node (lf 1859763) (lf 127556101013566) (lf 1859763) (lf 1859763)) (lf 864791188308672523)))) (node (node (node (node (lf 1106053) (lf 1116994971229945914) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 7527109351664846848054) (lf 3288653833) (lf 3288653833)) (node (lf 128106595147913) (lf 828752500516749320) (lf 128106595147913) (lf 128106595147913)) (node (lf 25233924214) (lf 936853182003937342) (lf 25233924214) (lf 25233924214))) (node (node (lf 1663115) (lf 1117019160485757030) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 1008908578226700346) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 6125012663782550487052) (lf 5436448841) (lf 5436448841)) (lf 3195163)) (node (node (lf 117108257235091) (lf 918817893981454360) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414164371814563866) (lf 1035940071595622476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826975) (lf 828759098526138390) (lf 1826975) (lf 1826975)) (lf 3342681)) (node (node (lf 10671579287) (lf 9150539918246993887276) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1103490771363348516) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 7674728331454972461094) (lf 136904835916005) (lf 136904835916005)) (lf 1035911486239457304))) (node (node (node (lf 1089541) (lf 1116998269764829248) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 8412616117599299239990) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 7305703361494888349704) (lf 13758980291) (lf 13758980291)) (node (lf 1941693) (lf 999907975236354118) (lf 1941693) (lf 1941693))) (node (node (lf 1187975) (lf 819738698689445912) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 8486421113790339317824) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 7010555458514021908492) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391789)) (node (node (lf 12282159251) (lf 864785690750517292) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 1035951066711900256) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806307) (lf 7674638252865355120666) (lf 6778806307) (lf 6778806307)) (lf 3424615)) (node (node (lf 15101075609) (lf 1008906378532012084) (lf 15101075609) (lf 15101075609)) (node (lf 125907840311491) (lf 1103490772168654896) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 882798991359115306) (lf 15906480301) (lf 15906480301)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 1035940073541779532) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 9150593966940080570422) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 882780299661443080) (lf 130305886871693) (lf 130305886871693)) (lf 3350935)) (node (node (lf 3288473613) (lf 8264961083723387158552) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 1116998268758081600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14899789974) (lf 6493992585651732906004) (lf 14899789974) (lf 14899789974)) (lf 3522875)) (node (node (lf 101715094446217) (lf 9150404810258172526636) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084410014100092207262) (lf 1103486371437723656) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497681093) (lf 7305703376888051138596) (lf 130307497681093) (lf 130307497681093)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 1035933474257109044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 134703328460868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 202317522141232) (lf 891809489148756016) (lf 202317522141232) (lf 202317522141232)) (lf 125353654517812))) (node (node (node (lf 79791760533807327459983364) (lf 1117009265149542484) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 8486403096093294919738) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 6051198665889813790732) (lf 6375989323) (lf 6375989323)) (lf 3211535)) (node (node (lf 1543675923) (lf 8265006119719660945432) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 9150611991234194735176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966939803) (lf 7674737328758622568468) (lf 14966939803) (lf 14966939803)) (lf 3260743)) (node (node (lf 12684845205) (lf 9150449846254446313516) (lf 12684845205) (lf 12684845205)) (node (lf 17248559295) (lf 1103472078591655956) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 828755801064947750) (lf 128108608643271) (lf 128108608643271)) (lf 3539327)) (node (node (lf 125355869642884) (lf 1008922871206674484) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535120453701) (lf 630578720528236552) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007253) (lf 1071964475802632260) (lf 2007253) (lf 2007253)) (lf 954863185889493046)))) (node (node (node (node (lf 1597573) (lf 918839882200645643) (lf 1597573) (lf 1597573)) (node (lf 162730942431240) (lf 8486340043499488362550) (lf 162730942431240) (lf 162730942431240)) (node (lf 128107132035209) (lf 1044925282630533128) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905775456441) (lf 891820484265033796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81000834017446539126980612) (lf 136347495776267) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 532529) (lf 9150620990736868098106) (lf 532529) (lf 532529)) (node (lf 101553310987325458780586000) (lf 7453178237092054122508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227943)) (node (node (lf 117108257235077) (lf 8486457120597125791768) (lf 117108257235077) (lf 117108257235077)) (node (lf 855787295844221098) (lf 8486511196778003169364) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018385) (lf 855785094336987158) (lf 53332690018385) (lf 53332690018385)) (lf 3342687)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1103512761596231716) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 8191246172719034187814) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94561490010123))) (node (node (node (lf 4630585349) (lf 918844280247222283) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 7822338321638029361206) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448843) (lf 8781442887394336833544) (lf 5436448843) (lf 5436448843)) (node (lf 210014640652350) (lf 936859779073704010) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1302667) (lf 918817891967991832) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 8412670166292385923136) (lf 12282388627) (lf 12282388627)) (node (lf 5973385285) (lf 909828289194442764) (lf 5973385285) (lf 5973385285)) (lf 3375413)) (node (node (lf 13745439023113) (lf 1008900880973856812) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592287) (lf 9150621013826612281444) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 6494001601647080685604) (lf 15369789603) (lf 15369789603)) (lf 3441003)) (node (node (lf 2617548835) (lf 864793387331960884) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 134705745100848) (lf 112713432342661) (lf 112713432342661)) (node (lf 909419) (lf 855785096081817648) (lf 909419) (lf 909419)) (lf 105557411659783))) (node (node (node (lf 1105927) (lf 1117004865827602443) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 1035927976967716918) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 891787498916200456) (lf 130305886822541) (lf 130305886822541)) (lf 3383707)) (node (node (lf 5436219409) (lf 7084387477402337886232) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8486421118188385828936) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 8781397857995132813332) (lf 53332287332425) (lf 53332287332425)) (lf 3408193)) (node (node (lf 10404224882845061103626) (lf 7822257251347178405932) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 1103496267042521096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474179749) (lf 8781442902787499622436) (lf 128108474179749) (lf 128108474179749)) (lf 3424633)) (node (node (lf 3557138469) (lf 954873077803057204) (lf 3557138469) (lf 3557138469)) (node (lf 98531217785703672605851654) (lf 134703462678598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 1044946176036126768) (lf 974899) (lf 974899)) (lf 7113965579))) (node (node (node (lf 7379382255801213173892) (lf 1035951066443415563) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 8265060181606887161914) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 828743704692031500) (lf 14027448523) (lf 14027448523)) (lf 3326223)) (node (node (lf 10134659219) (lf 9150449835259330035736) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 8265096220299510841420) (lf 136901614297241) (lf 136901614297241)) (node (lf 1654938) (lf 7674755343157132083220) (lf 1654938) (lf 1654938)) (lf 3490121)) (node (node (lf 103364428988556) (lf 8412616112101741101100) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953526449) (lf 134705744871444) (lf 12953526449) (lf 12953526449)) (node (lf 128108608413863) (lf 792724799788285990) (lf 128108608413863) (lf 128108608413863)) (lf 819738704125280280)) (node (node (lf 88859811120685952352403462) (lf 1117009263874179124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447)) (lf 1035927978913873974))))) (node (node (node (node (node (lf 286725) (lf 918836587893719098) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 1035953265466703924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852041) (lf 7305586267904576503816) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040055) (lf 15570763864) (lf 2040055) (lf 2040055))) (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8265096210403906191418) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 7674512144379207122956) (lf 14966972619) (lf 14966972619)) (lf 3326229)) (node (node (lf 12013756563) (lf 8486403077401597247512) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 8412724216084984234060) (lf 136351858475160) (lf 136351858475160)) (node (lf 1576312652513787934) (lf 127553281654804) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3342667)) (node (node (lf 4228112407) (lf 8265060173910305767468) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 134705744887830) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295)) (lf 900803497418096664))) (node (node (node (lf 1204363) (lf 1008911878707740736) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 8412580088802280210486) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044949476249747592) (lf 747672310840082440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1121531563521933496) (lf 8781587035567761784900) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 112711552835717) (lf 7379472332187444281368) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 8412616123096857378880) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724066449) (lf 1044925282898968588) (lf 114912724066449) (lf 114912724066449)) (lf 3424553)) (node (node (lf 10256524826167014998022) (lf 8486529178191163850776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559227) (lf 9150611997831264501844) (lf 12953559227) (lf 12953559227)) (node (lf 17248821471) (lf 1044946174291296278) (lf 17248821471) (lf 17248821471)) (lf 3391845)) (node (node (lf 1253521) (lf 9150620983040286703660) (lf 1253521) (lf 1253521)) (node (lf 97926090784102505085681668) (lf 1103496269055787046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 1071984265803972646) (lf 61030076604459) (lf 61030076604459)) (lf 1008900883591462956))) (node (node (node (lf 4630683653) (lf 1026930675532202056) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 8412670160794827784246) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436448781) (lf 127555697967112) (lf 5436448781) (lf 5436448781)) (node (lf 17248821441) (lf 1071984268622544976) (lf 17248821441) (lf 17248821441))) (node (node (lf 1695879) (lf 83569997676568) (lf 1695879) (lf 1695879)) (node (lf 169328347856916) (lf 1008911876761583680) (lf 169328347856916) (lf 169328347856916)) (node (lf 16376307860) (lf 1044943974596919308) (lf 16376307860) (lf 16376307860)) (lf 3359031)) (node (node (lf 84122774184073) (lf 6863008545114027376684) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691405495) (lf 1103464381204840456) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542276) (lf 1044926384021225508) (lf 195719848542276) (lf 195719848542276)) (lf 3408241)) (node (node (lf 12013838499) (lf 102261695397940) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 134704134553680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902830) (lf 1071957878195994672) (lf 16040902830) (lf 16040902830)) (lf 112155286732811))) (node (node (node (lf 1122439) (lf 1035944471588290644) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 8265006138411358617658) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027648652) (lf 1044949471886704648) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3326217)) (node (node (lf 1187977) (lf 8412553050711841521688) (lf 1187977) (lf 1187977)) (node (lf 100617327796375) (lf 954873079279550536) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865689) (lf 1044931880505704468) (lf 66526426865689) (lf 66526426865689)) (lf 3178821)) (node (node (lf 1532059) (lf 7379562415175108132908) (lf 1532059) (lf 1532059)) (node (lf 21475369008) (lf 1103463281961631756) (lf 21475369008) (lf 21475369008)) (node (lf 9003074083391570215076) (lf 7674737337554715590692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3219847)) (node (node (lf 125905692565667) (lf 1117002666804314164) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 134705745363024) (lf 127007083520195) (lf 127007083520195)) (node (lf 2007219) (lf 1071953475720118320) (lf 2007219) (lf 2007219)) (lf 837769595309211702)))) (node (node (node (node (lf 548875) (lf 1026922978950807610) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1117019159478976564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 7674539163777948139528) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023607) (lf 882809986475393086) (lf 2023607) (lf 2023607))) (node (node (lf 1155211) (lf 1117018059967332363) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 9150539925943575281722) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 8781316788803793485836) (lf 16040845519) (lf 16040845519)) (lf 3277079)) (node (node (lf 10182981044251920580612) (lf 8265060162915189489688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321423) (lf 7674593214670058078230) (lf 15101321423) (lf 15101321423)) (lf 3244369)) (node (node (lf 1302679) (lf 8412670155297269645356) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 1103478676735262756) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 999900283486847014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1008889888743620632))) (node (node (node (lf 1597587) (lf 1035933476472012864) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7527172402059630149686) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 765686709349597192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105533) (lf 936857580050448454) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 8486276976612030644248) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 7822338327135587500096) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 7453250294686092181516) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195179)) (node (node (lf 100615582834835) (lf 1116976278525526040) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581245) (lf 8486529217773582450784) (lf 1581245) (lf 1581245)) (node (lf 6913040483) (lf 127553415872534) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 1843345) (lf 900819985864507444) (lf 1843345) (lf 1843345)) (node (lf 117111478853827) (lf 134702523875376) (lf 117111478853827) (lf 117111478853827)) (node (lf 1630361895557480490) (lf 855785095679164458) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94565113888779))) (node (node (node (lf 11074084997) (lf 1117002667811340360) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 8412724203990356328502) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 7305793433487435923464) (lf 114912724082829) (lf 114912724082829)) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 7379517368183718068248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 9150611986836148224064) (lf 1499191) (lf 1499191)) (node (lf 16577716375) (lf 7674521155976508391444) (lf 16577716375) (lf 16577716375)) (lf 3391803)) (node (node (lf 101715094462601) (lf 7822239236948668891180) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691372703) (lf 1103475376321282056) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 828759099465662500) (lf 195719848296484) (lf 195719848296484)) (lf 3506545)) (node (node (lf 15235080355) (lf 954868679756480564) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 1103496270666399806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449747505) (lf 882802289893998640) (lf 7449747505) (lf 7449747505)) (lf 123154631229492))) (node (node (node (lf 1122313) (lf 116557561544788) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 7527172404258653405242) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1071984263790706696) (lf 6376005711) (lf 6376005711)) (lf 3293453)) (node (node (lf 1712273) (lf 7379562404179991855128) (lf 1712273) (lf 1712273)) (node (lf 9076653869361651925158) (lf 1008916274808094792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 7674701299961603538964) (lf 66526426767385) (lf 66526426767385)) (lf 3162439)) (node (node (lf 1269901) (lf 8412580083304722071596) (lf 1269901) (lf 1269901)) (node (lf 12953575609) (lf 1103478675124649996) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219142) (lf 8781587017975575740452) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408255)) (node (node (lf 1026915284114751620) (lf 1035940071326974004) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 134706148212846) (lf 15503843527) (lf 15503843527)) (node (lf 135256306630834) (lf 909834889216999492) (lf 135256306630834) (lf 135256306630834)) (lf 900819990092513334)))) (node (node (node (node (lf 1138821) (lf 1116994970222805003) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 7822257256844736544822) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035269) (lf 7231862342004387381256) (lf 128107132035269) (lf 128107132035269)) (node (lf 206716307161176) (lf 1044949475510583358) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155085) (lf 1117019159478976523) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 9150593969139103825978) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 6272586616372495335436) (lf 6510223437) (lf 6510223437)) (lf 3244315)) (node (node (lf 14295408787) (lf 9150503878454858579992) (lf 14295408787) (lf 14295408787)) (node (lf 1414162721943142426) (lf 9150621000632472748108) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 7674638250666331865110) (lf 1843297) (lf 1843297)) (lf 3211615)) (node (node (lf 12819095707) (lf 8412724198492798189612) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1103496268921569316) (lf 15235342531) (lf 15235342531)) (node (lf 128108608659657) (lf 882796792335859750) (lf 128108608659657) (lf 128108608659657)) (lf 83571944275992))) (node (node (node (lf 872488965) (lf 1116998268757737483) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 7674638242969750470664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753864851644) (lf 127556637098054) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1302673) (lf 837753097467363352) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 918839884214009920) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 7453277316283856453644) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3440941)) (node (node (lf 12282224791) (lf 900814488306352172) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 9150621011627589025888) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 101165405241370) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 15101075601) (lf 1026920777309929524) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182403) (lf 1103492971191943216) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307430383788) (lf 1044943976610185258) (lf 130307430383788) (lf 130307430383788)) (lf 100064618266676))) (node (node (node (lf 11074183301) (lf 1035940071326973963) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 8486529194683838267446) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 8781532959386884407304) (lf 130306155323589) (lf 130306155323589)) (lf 3449251)) (node (node (lf 5435957261) (lf 8412535036313332006936) (lf 5435957261) (lf 5435957261)) (node (lf 11437512780695877238806) (lf 7822338331533634011208) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16510599318) (lf 7674584206371291693076) (lf 16510599318) (lf 16510599318)) (lf 3309887)) (node (node (lf 12416393353) (lf 7084387488397454164012) (lf 12416393353) (lf 12416393353)) (node (lf 864796144299327662) (lf 1103489669972656136) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 125909316706469) (lf 7674638258362913259556) (lf 125909316706469) (lf 125909316706469)) (lf 3252619)) (node (node (lf 1351717) (lf 105560230330420) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 134705745264708) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 202317522141232) (lf 8191246178216592326704) (lf 202317522141232) (lf 202317522141232)) (lf 126452897726516))) (node (node (node (lf 110511187370117) (lf 1026943869403299936) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 900822187169611834) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 6124985642184786214924) (lf 7449731147) (lf 7449731147)) (lf 3244303)) (node (node (lf 1812111379) (lf 8412580072309605793816) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1035937872572366920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1818826) (lf 891794095985967124) (lf 1818826) (lf 1818826)) (lf 3293511)) (node (node (lf 1220749) (lf 7527172396562072010796) (lf 1220749) (lf 1220749)) (node (lf 106115557171377) (lf 1103473178103300116) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 828759099599880230) (lf 131407277777095) (lf 131407277777095)) (lf 83571943604235)) (node (node (lf 1368103) (lf 1026937269984591924) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 6493920521460625080328) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023543) (lf 936857586492899398) (lf 2023543) (lf 2023543)) (lf 1008906381149601846)))) (node (node (node (node (lf 1138823) (lf 954868679756480519) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 828753600028393480) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 141303956185273) (lf 8191246189211708604484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11611021453) (lf 136348770959466) (lf 11611021453) (lf 11611021453)) (node (lf 401425) (lf 1116994970223198266) (lf 401425) (lf 401425)) (node (lf 114912858317001) (lf 1044919785340747788) (lf 114912858317001) (lf 114912858317001)) (lf 3260711)) (node (node (lf 14295408773) (lf 954846691000483864) (lf 14295408773) (lf 14295408773)) (node (lf 855787295844221082) (lf 1008922871877861460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510288977) (lf 936849887629803542) (lf 6510288977) (lf 6510288977)) (lf 3473761)) (node (node (lf 14966841503) (lf 8486529189186280128556) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1103478676869480486) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093924) (lf 1044943976341749798) (lf 136355080093924) (lf 136355080093924)) (lf 94567328546860))) (node (node (node (lf 1409392645) (lf 954873077803057163) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 8265060179407863906358) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 855785093397463048) (lf 44535388921869) (lf 44535388921869)) (node (lf 210014640521278) (lf 1044949476315889738) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1433739) (lf 954846689523826712) (lf 1433739) (lf 1433739)) (node (lf 12550824099) (lf 8486457142587358347328) (lf 12550824099) (lf 12550824099)) (node (lf 5973385237) (lf 936849886958714892) (lf 5973385237) (lf 5973385237)) (lf 3391797)) (node (node (lf 48929945346069) (lf 1026915279751774252) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341815) (lf 1117018059967381604) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 828753601907441700) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 2885984291) (lf 900822184887795764) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1103512762401538096) (lf 125908377215173) (lf 125908377215173)) (node (lf 909415) (lf 909828291610361904) (lf 909415) (lf 909415)) (lf 105557411659787))) (node (node (node (lf 73735) (lf 1008922873824018516) (lf 73735) (lf 73735)) (node (lf 8707709976289488486540) (lf 9150620988537844842550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697860) (lf 8191246156226359771144) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3178761)) (node (node (lf 9731940489) (lf 7379535382582227583000) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 918844282260521032) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 7674611227969055965204) (lf 66526963769429) (lf 66526963769429)) (lf 3440961)) (node (node (lf 1270031589404983306) (lf 8264979109117012951084) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 860289795624386718) (lf 134699301928968) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130307497435301) (lf 101166076330020) (lf 130307497435301) (lf 130307497435301)) (lf 3449251)) (node (node (lf 6778363941) (lf 1008916274136809524) (lf 6778363941) (lf 6778363941)) (node (lf 12027736542807803314182) (lf 1103503967784779846) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811059) (lf 936845485422542896) (lf 811059) (lf 811059)) (lf 9329000500))) (node (node (node (lf 900799099506311300) (lf 123154362876000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 8412634134196832010298) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 7010429357724455305228) (lf 14027448519) (lf 14027448519)) (lf 3178773)) (node (node (lf 10403094675) (lf 7527172385566955733016) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184537) (lf 8412670172889455689804) (lf 136902151184537) (lf 136902151184537)) (node (lf 794709) (lf 936830092259754004) (lf 794709) (lf 794709)) (lf 3162443)) (node (node (lf 1302559) (lf 8486403088396713525292) (lf 1302559) (lf 1302559)) (node (lf 141300197695665) (lf 1103472078725873686) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 1044931881713664038) (lf 131407143526567) (lf 131407143526567)) (lf 837753097467133959)) (node (node (lf 100617059360931) (lf 1026943867054456884) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964745) (lf 666607517547266056) (lf 48933166964745) (lf 48933166964745)) (node (lf 974951) (lf 114361558040656) (lf 974951) (lf 974951)) (lf 1116992772206690358))))) (node (node (node (node (node (lf 548869) (lf 954865381221548043) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 125351439925300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12101460473106039078920) (lf 7674521149379438624776) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16712130743) (lf 130854232637528) (lf 16712130743) (lf 16712130743))) (node (node (lf 221195) (lf 1117015862219309152) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 8412670162993851039802) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 666609716570521612) (lf 16040714443) (lf 16040714443)) (lf 3162391)) (node (node (lf 1220629) (lf 900803495471939608) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 8486511192379956658252) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 6493992586751244533782) (lf 1843423) (lf 1843423)) (lf 3375437)) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 134702523695130) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 909828290939273254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 900803497686532120))) (node (node (node (lf 1335435) (lf 1008911878976176192) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 8486367065097252634678) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044949476249731208) (lf 1044926382142177288) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1153058410180968632) (lf 999906875724726340) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13758734477) (lf 7822194189957278826520) (lf 13758734477) (lf 13758734477)) (node (lf 97318457409680) (lf 8486403099391829803072) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556881) (lf 828753600296828940) (lf 123709085556881) (lf 123709085556881)) (lf 3457321)) (node (node (lf 10256632912558071889926) (lf 1026904285038542872) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685107373) (lf 1035944469642133588) (lf 12685107373) (lf 12685107373)) (node (lf 17248821457) (lf 936831191771381782) (lf 17248821457) (lf 17248821457)) (lf 3424613)) (node (node (lf 1581209) (lf 1116987273641803820) (lf 1581209) (lf 1581209)) (node (lf 97926681079912863791333380) (lf 134701315194918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 7010555475006696325162) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008900883859898412))) (node (node (node (lf 4630814725) (lf 1035937874518523976) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 8486457137089800208438) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 1071957875511640072) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 141303889002688)) (node (node (lf 1433759) (lf 1116976278525083672) (lf 1433759) (lf 1433759)) (node (lf 1387137825643986964) (lf 9150593972437638709312) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 134154714382484) (lf 7674755338759085572108) (lf 134154714382484) (lf 134154714382484)) (lf 3424567)) (node (node (lf 101715094462613) (lf 7084369473998944649260) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691405487) (lf 1103466580228128776) (lf 106115691405487) (lf 106115691405487)) (node (lf 195719848542244) (lf 6494019616045590200356) (lf 195719848542244) (lf 195719848542244)) (lf 3441009)) (node (node (lf 15235063971) (lf 1116994970222805044) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 16443179096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040706222) (lf 7674701315354766327856) (lf 16040706222) (lf 16040706222)) (lf 116557292929076))) (node (node (node (lf 1237127) (lf 1035944469373550603) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 8412580091001303466042) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (lf 3178765)) (node (node (lf 11879456905) (lf 8486340027006813945880) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 9150539933640156676168) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 891813891221798932) (lf 66526963769417) (lf 66526963769417)) (lf 3195205)) (node (node (lf 12550660251) (lf 7527136367765052981292) (lf 12550660251) (lf 12550660251)) (node (lf 106115691421873) (lf 1103466580496564236) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074085041038983332) (lf 8781541981979301953572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3416479)) (node (node (lf 125905692565637) (lf 954875276826345524) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893181639) (lf 1103512764549021776) (lf 13893181639) (lf 13893181639)) (node (lf 2023651) (lf 1071984266475061296) (lf 2023651) (lf 2023651)) (lf 864791188308672519)))) (node (node (node (node (lf 548883) (lf 1035930175722176523) (lf 548883) (lf 548883)) (node (lf 3288653861) (lf 136347495776308) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035271) (lf 693629115311538184) (lf 128107132035271) (lf 128107132035271)) (node (lf 2039929) (lf 1044943977952362558) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1117018061242564708) (lf 1269899) (lf 1269899)) (node (lf 3288719405) (lf 8412724206189379584058) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1044917586317459468) (lf 1712209) (lf 1712209)) (lf 3326231)) (node (node (lf 10182981059645284720644) (lf 8412634115505134338072) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1414164371814629418) (lf 1026932872340865100) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321375) (lf 8781397859094644441110) (lf 15101321375) (lf 15101321375)) (lf 3342673)) (node (node (lf 1564831) (lf 8486457131592242069548) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 134702523777060) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266164902) (lf 127555698212902) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1026904286984699928))) (node (node (node (lf 1597603) (lf 1035933474257109003) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 7822320307239519846454) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094859710474) (lf 828759097586614280) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2007277) (lf 8191291226307494019142) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 774702705905336344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 8265060184905422045248) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1044928581433901068) (lf 941365585509941392) (lf 941365585509941392)) (lf 3309867)) (node (node (lf 10268893331) (lf 819749693805723692) (lf 10268893331) (lf 10268893331)) (node (lf 1548461) (lf 1026943867457142880) (lf 1548461) (lf 1548461)) (node (lf 7181475939) (lf 828753601236353050) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 1843393) (lf 918834384642424884) (lf 1843393) (lf 1843393)) (node (lf 125907571876035) (lf 1103486374122078256) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676941) (lf 101166478983210) (lf 15906676941) (lf 15906676941)) (lf 1116987274648551468))) (node (node (node (lf 13221568645) (lf 954875276826345483) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 8486511180285328752694) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 7453367386077380771848) (lf 130305886871749) (lf 130305886871749)) (lf 3260675)) (node (node (lf 1187857) (lf 7527091320773662916632) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 1035933474525855808) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 1044917586854330388) (lf 16577519767) (lf 16577519767)) (lf 3440955)) (node (node (lf 10268876937) (lf 8264961094718503436332) (lf 10268876937) (lf 10268876937)) (node (lf 105015911309487) (lf 1103478674856214536) (lf 105015911309487) (lf 105015911309487)) (node (lf 128108474425541) (lf 7010555471708161441828) (lf 128108474425541) (lf 128108474425541)) (lf 3539313)) (node (node (lf 12013887651) (lf 1008911876090232884) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 134705745215550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 24696963152) (lf 8781532981377116962864) (lf 24696963152) (lf 24696963152)) (lf 125353386082356))) (node (node (node (lf 4899086345) (lf 1117009264881107028) (lf 4899086345) (lf 4899086345)) (node (lf 4228243499) (lf 8265042167208377647162) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 5534689831825006821388) (lf 7449747535) (lf 7449747535)) (lf 3326221)) (node (node (lf 14027202705) (lf 7527136356769936703512) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 1044939577087213588) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211591)) (node (node (lf 1548443) (lf 8486367059599694495788) (lf 1548443) (lf 1548443)) (node (lf 12953575601) (lf 134702523580428) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012121219110) (lf 127554355396644) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441023)) (node (node (lf 125355399856260) (lf 112157300195380) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 5460866824533992112136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040053) (lf 936856486981271620) (lf 2040053) (lf 2040053)) (lf 900819990360948790)))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 1204357) (lf 1204357)) (node (lf 162730942447652) (lf 8264979114614571089974) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912455598217) (lf 7674584199774221926408) (lf 114912455598217) (lf 114912455598217)) (node (lf 25233924184) (lf 127556100227134) (lf 25233924184) (lf 25233924184))) (node (node (lf 9887652990688889487364) (lf 1117019160754192486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 1026922976736215098) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 6493947545257412608012) (lf 6510223433) (lf 6510223433)) (lf 3162407)) (node (node (lf 10268876933) (lf 8265096191712208519192) (lf 10268876933) (lf 10268876933)) (node (lf 105015911276699) (lf 1117004865827848268) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338137) (lf 1044931880639922198) (lf 6510338137) (lf 6510338137)) (lf 3277151)) (node (node (lf 14966579355) (lf 8486511174787770613804) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 134701180977188) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 7674737338654227218470) (lf 136904835915977) (lf 136904835915977)) (lf 83572212711448))) (node (node (node (lf 1409359877) (lf 1116998270033264704) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 900819988146356278) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 792708307113869320) (lf 1679437) (lf 1679437)) (node (lf 7449862207) (lf 1044957172628963398) (lf 7449862207) (lf 7449862207))) (node (node (lf 1433745) (lf 864774695634239512) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 9150503900445091135552) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1044931879968833548) (lf 1744981) (lf 1744981)) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 918828887084269612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592315) (lf 1117015860944126048) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 1044943975536443418) (lf 15504023779) (lf 15504023779)) (lf 3359083)) (node (node (lf 1008911880251703440) (lf 100062672109620) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 117111747322053) (lf 1103496269726875696) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 1044946175633473578) (lf 1957999) (lf 1957999)) (lf 102258474123275))) (node (node (node (lf 13221666949) (lf 112157300195339) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 1026920777712959542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 7453376393276635529224) (lf 114912724033677) (lf 114912724033677)) (lf 3482023)) (node (node (lf 3288473609) (lf 819738702179123224) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 8265060189303468556360) (lf 101717107957927) (lf 101717107957927)) (node (lf 16510402710) (lf 828753600833699860) (lf 16510402710) (lf 16510402710)) (lf 3350935)) (node (node (lf 828746454143238280) (lf 7379535393577343860780) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864796144299327646) (lf 1103490769484300296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307766132933) (lf 792723700276658212) (lf 130307766132933) (lf 130307766132933)) (lf 3375481)) (node (node (lf 3557072931) (lf 1116998268757737524) (lf 3557072931) (lf 3557072931)) (node (lf 1630279) (lf 1103512763743715396) (lf 1630279) (lf 1630279)) (node (lf 24696717360) (lf 1044943977012838448) (lf 24696717360) (lf 24696717360)) (lf 126450682724363))) (node (node (node (lf 110511187435657) (lf 1026943869671735392) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600047) (lf 9150485882748046737466) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 6272559594774731063308) (lf 6375989319) (lf 6375989319)) (lf 3260687)) (node (node (lf 5570207763) (lf 8486367048604578218008) (lf 5570207763) (lf 5570207763)) (node (lf 106115288719513) (lf 9150620998433449492552) (lf 106115288719513) (lf 106115288719513)) (node (lf 1818778) (lf 8191246162823429537812) (lf 1818778) (lf 1818778)) (lf 3342663)) (node (node (lf 1548437) (lf 7822320301741961707564) (lf 1548437) (lf 1548437)) (node (lf 12953559225) (lf 1103478675661520916) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777063) (lf 7305703377987562766374) (lf 131407277777063) (lf 131407277777063)) (lf 100064618266635)) (node (node (lf 6912598055) (lf 1035944469373550644) (lf 6912598055) (lf 6912598055)) (node (lf 40136939708425) (lf 828743704423596040) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 108863999901766) (lf 991351) (lf 991351)) (lf 1008906381418037302)))) (node (node (node (node (lf 1204359) (lf 954868683179196480) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 7379562420672666271798) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 7231871349203642138632) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1153058410315284712) (lf 7674755369545411149892) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13758505101) (lf 774702702281457688) (lf 13758505101) (lf 13758505101)) (node (lf 106114751783085) (lf 7527172407557188288576) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 8781343810401557757964) (lf 123709085573325) (lf 123709085573325)) (lf 3309863)) (node (node (lf 954846693886673028) (lf 9150539907251877609496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844155546) (lf 9150593983432754987092) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1585320401457315920) (lf 101165136805910) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490145)) (node (node (lf 1581215) (lf 1026915280154820652) (lf 1581215) (lf 1581215)) (node (lf 55530505183301) (lf 134702523793446) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 936839987864404006) (lf 128108541542600) (lf 128108541542600)) (lf 837764092583575563))) (node (node (node (lf 2483134469) (lf 1008916276754251848) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458404) (lf 8412634131997808754742) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 210014103650366) (lf 999913472794493008) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1695883) (lf 1008889885857579032) (lf 1695883) (lf 1695883)) (node (lf 12550824083) (lf 954868681233039424) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 127555697999884) (lf 48933972254741) (lf 48933972254741)) (lf 3424565)) (node (node (lf 48929945346057) (lf 1035922479140732972) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 1117019159479009382) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 7305658340891777351716) (lf 15504007331) (lf 15504007331)) (lf 3539307)) (node (node (lf 2886000675) (lf 954865381221548084) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 134702926594110) (lf 117111478853765) (lf 117111478853765)) (node (lf 909359) (lf 936849889374634032) (lf 909359) (lf 909359)) (lf 105562444922932))) (node (node (node (lf 188423) (lf 1026937272333533268) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 1116992771199942710) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936861435992506508) (lf 1044943974328483848) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211529)) (node (node (lf 1187981) (lf 7527109335172172431384) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 9150503904843137646664) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1044928581970771988) (lf 53332287332377) (lf 53332287332377)) (lf 3473729)) (node (node (lf 1302683) (lf 8412553061706957799468) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 1103503963624030216) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 127555698196516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473785)) (node (node (lf 6778429477) (lf 1026930672914726964) (lf 6778429477) (lf 6778429477)) (node (lf 12027736546106405347334) (lf 134705745281094) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1666396739890462770) (lf 1044949474571059248) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136348502523956))) (node (node (node (lf 900803497552822404) (lf 123152416636939) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040468655) (lf 8486421110491804434490) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 7231790286609372577804) (lf 14966989007) (lf 14966989007)) (lf 3195157)) (node (node (lf 12013707411) (lf 7822320290746845429784) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897432) (lf 8486457149184428113996) (lf 105565532897432) (lf 105565532897432)) (node (lf 794701) (lf 1044949472692011028) (lf 794701) (lf 794701)) (lf 3195211)) (node (node (lf 2080595991) (lf 900814490588217388) (lf 2080595991) (lf 2080595991)) (node (lf 17248559289) (lf 1103478675795738646) (lf 17248559289) (lf 17248559289)) (node (lf 127008828350631) (lf 8781442903887011250214) (lf 127008828350631) (lf 127008828350631)) (lf 837753097467133963)) (node (node (lf 127005338427555) (lf 1035951066443415604) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933703852101) (lf 8191020976244990836744) (lf 48933703852101) (lf 48933703852101)) (node (lf 974903) (lf 127557308973136) (lf 974903) (lf 974903)) (lf 1116992771199516683))))) (node (node (node (node (node (lf 155655) (lf 954865384912748602) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 1117018059967332404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 675614716802023432) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023655) (lf 130857454469230) (lf 2023655) (lf 2023655))) (node (node (lf 352267) (lf 1035953265466703883) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 8486457139288823463994) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8191020978444014092300) (lf 14966972615) (lf 14966972615)) (lf 3211543)) (node (node (lf 46732801155093) (lf 9150485864056349065240) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261784) (lf 1008918473831350348) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 7674584207470803320854) (lf 15101321423) (lf 15101321423)) (lf 3178833)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 1103473179177041956) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 936849888703545382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954846692946640920))) (node (node (node (lf 1597579) (lf 1026926274868150279) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 864791191127326774) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 8781397851398063046664) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 1071964470836396100) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 8264916047727113371672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446912544912) (lf 900825485704495168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 7453232280287582666764) (lf 123709085524113) (lf 123709085524113)) (lf 3522857)) (node (node (lf 10256632915856673923078) (lf 9150611964845915668504) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1548475) (lf 9150621005030519259220) (lf 1548475) (lf 1548475)) (node (lf 140752589668560) (lf 1044949472826228758) (lf 140752589668560) (lf 140752589668560)) (lf 3457381)) (node (node (lf 1843353) (lf 837769590141796404) (lf 1843353) (lf 1843353)) (node (lf 97926681115941660810297348) (lf 134705745018918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1630363545429098538) (lf 7674638261661448142890) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026915282369413164))) (node (node (node (lf 9463472261) (lf 1035937872303685643) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577771) (lf 954863183674900534) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082885) (lf 7231979435594699227144) (lf 114912724082885) (lf 114912724082885)) (lf 3195139)) (node (node (lf 1695903) (lf 6863008534118911098904) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 8486529200181396406336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716423) (lf 8781559983183671934988) (lf 16577716423) (lf 16577716423)) (lf 3522871)) (node (node (lf 10268893321) (lf 7379517379178834346028) (lf 10268893321) (lf 10268893321)) (node (lf 106115691405471) (lf 1103472077786349576) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603336999258325028) (lf 7010528450110397169700) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457393)) (node (node (lf 11476983971) (lf 900825483422728244) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 16443572408) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 7305793455477668479024) (lf 131407076245678) (lf 131407076245678)) (lf 116553870114827))) (node (node (node (lf 1368199) (lf 116557293109332) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8486367067296275890234) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 127552476348424) (lf 5436465227) (lf 5436465227)) (lf 3195149)) (node (node (lf 14026940553) (lf 837753100688637976) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287234073) (lf 101165002588180) (lf 53332287234073) (lf 53332287234073)) (lf 3227973)) (node (node (lf 12550627475) (lf 7822284272944942678060) (lf 12550627475) (lf 12550627475)) (node (lf 12953575613) (lf 1103472078054785036) (lf 12953575613) (lf 12953575613)) (node (lf 1892455) (lf 936838888352776228) (lf 1892455) (lf 1892455)) (lf 3359103)) (node (node (lf 94569074278532) (lf 1008918473160097844) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503794375) (lf 16443572312) (lf 15503794375) (lf 15503794375)) (node (lf 2023603) (lf 104465953390654) (lf 2023603) (lf 2023603)) (lf 864791193073483830)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102261695397899) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 7379535399074901999670) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614601) (lf 6493992579054663139336) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307161176) (lf 1044946176975650878) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1400971) (lf 126450951569419) (lf 1400971) (lf 1400971)) (node (lf 401455) (lf 8486511182484352008250) (lf 401455) (lf 401455)) (node (lf 5436465225) (lf 6051225687487578062860) (lf 5436465225) (lf 5436465225)) (lf 3162395)) (node (node (lf 10268876947) (lf 8486421091800106762264) (lf 10268876947) (lf 10268876947)) (node (lf 1414164371814629402) (lf 9150611993433217990732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1827023) (lf 1044928582104989718) (lf 1827023) (lf 1827023)) (lf 3277145)) (node (node (lf 1826975) (lf 954857686116761644) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 1103489671851704356) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1071957877524906022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1026904287253135384))) (node (node (node (lf 7158066364012550996100) (lf 105560230330379) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 8265042165009354391606) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 7231916385199915925512) (lf 13893214411) (lf 13893214411)) (node (lf 2007229) (lf 1044949476047454278) (lf 2007229) (lf 2007229))) (node (node (lf 1187979) (lf 9150359763266782461976) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 8412634137495366893632) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 828759097855049740) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375405)) (node (node (lf 12282175639) (lf 837764092583641132) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 6778806339) (lf 7453250302382673575962) (lf 6778806339) (lf 6778806339)) (lf 3408231)) (node (node (lf 12953264273) (lf 954863182198259764) (lf 12953264273) (lf 12953264273)) (node (lf 117111747289283) (lf 1103489672657010736) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 7674728333653995716650) (lf 15906676909) (lf 15906676909)) (lf 1116987273641295883))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1008906379203444790) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7674728314962298044424) (lf 112713566560397) (lf 112713566560397)) (lf 3318163)) (node (node (lf 1140957193) (lf 7822239225953552613400) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 9150620994035402981440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16510599366) (lf 1044919785877618708) (lf 16510599366) (lf 16510599366)) (lf 3473723)) (node (node (lf 12416393365) (lf 8412535047308448284716) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309471) (lf 134702523547656) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 7231916400593078714404) (lf 128108474425509) (lf 128108474425509)) (lf 3359091)) (node (node (lf 15235113123) (lf 1026926274868150324) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1103496271069052996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 24696963120) (lf 7674737344151785357360) (lf 24696963120) (lf 24696963120)) (lf 125351036878859))) (node (node (node (lf 4899151881) (lf 1117009263874179083) (lf 4899151881) (lf 4899151881)) (node (lf 7449468971) (lf 8412616119798322495546) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 5682263784414951669772) (lf 5302214727) (lf 5302214727)) (lf 3162383)) (node (node (lf 1204243) (lf 7822284261949826400280) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 1026930673317609544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601361141784) (lf 7674728321559367811092) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3227975)) (node (node (lf 10403094669) (lf 864785693569187884) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744817) (lf 1103512759985618956) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012120989734) (lf 1071984265669754916) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473791)) (node (node (lf 1026915284114751620) (lf 1117004865827602484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 7305541231908302716936) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 127556503666756) (lf 2007269) (lf 2007269)) (lf 954863185621057590)))) (node (node (node (node (lf 1335429) (lf 900825487919087680) (lf 1335429) (lf 1335429)) (node (lf 162730942447624) (lf 8412553067204515938358) (lf 162730942447624) (lf 162730942447624)) (node (lf 128106595131529) (lf 738665111585325064) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956300009) (lf 7674737355146901635140) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9887797105876965343236) (lf 136348502524010) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 9150611983537613340730) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 7305604284502109274124) (lf 5436416017) (lf 5436416017)) (lf 3211559)) (node (node (lf 14295441557) (lf 8412670144302153367576) (lf 14295441557) (lf 14295441557)) (node (lf 105015911211163) (lf 8412724220483030745172) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338129) (lf 8781442895090918227990) (lf 6510338129) (lf 6510338129)) (lf 3318163)) (node (node (lf 12819095703) (lf 1008900881645305900) (lf 12819095703) (lf 12819095703)) (node (lf 1017924579749298371) (lf 134705745002532) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 136904835899593) (lf 891803991590617126) (lf 136904835899593) (lf 136904835899593)) (lf 1116976279532273688))) (node (node (node (lf 2483101701) (lf 918844284206678088) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1044931879700398088) (lf 44535388921925) (lf 44535388921925)) (node (lf 210014640652382) (lf 1071984267951456326) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695889) (lf 900803493190074392) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 8265096213702441074752) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 882806691430170636) (lf 5704933445) (lf 5704933445)) (lf 3522861)) (node (node (lf 1253401) (lf 954857684640104492) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 1035953265735155812) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 8781559990880253329434) (lf 15369789635) (lf 15369789635)) (lf 3391851)) (node (node (lf 1335331) (lf 1116992771199516724) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 134701986283568) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449960551) (lf 936842186887659562) (lf 7449960551) (lf 7449960551)) (lf 102263909990452))) (node (node (node (lf 13221798021) (lf 1117004866834595916) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9150611981338590085174) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 7674737322161552801800) (lf 130306155323533) (lf 130306155323533)) (lf 3547567)) (node (node (lf 5435957257) (lf 9150404799263056248856) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 8412634141893413404744) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830006422) (lf 7674593213570546450452) (lf 135254830006422) (lf 135254830006422)) (lf 3375425)) (node (node (lf 1269787) (lf 7527109346167288709164) (lf 1269787) (lf 1269787)) (node (lf 864796144299262110) (lf 1103492968507588616) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307766132901) (lf 1044931881579446308) (lf 130307766132901) (lf 130307766132901)) (lf 3408249)) (node (node (lf 55528894275619) (lf 918844280247222324) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027628456416746422278) (lf 1103496271203270726) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 974947) (lf 8781541988576371720240) (lf 974947) (lf 974947)) (lf 9060565044))) (node (node (node (lf 684626317392527492) (lf 1035951068658057312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702699) (lf 7822338323837052616762) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 6493920523659648335884) (lf 7449731143) (lf 7449731143)) (lf 3293455)) (node (node (lf 1812127763) (lf 864774698452910104) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 1117002666804592712) (lf 136902151184567) (lf 136902151184567)) (node (lf 14899822746) (lf 1044943975133790228) (lf 14899822746) (lf 14899822746)) (lf 3457353)) (node (node (lf 1548429) (lf 8265042159511796252716) (lf 1548429) (lf 1548429)) (node (lf 12953559217) (lf 134702523645972) (lf 12953559217) (lf 12953559217)) (node (lf 135805324288199) (lf 7674638259462424887334) (lf 135805324288199) (lf 135805324288199)) (lf 83572212269080)) (node (node (lf 6912663591) (lf 116555346772020) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852103) (lf 7305577260705321746440) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147495) (lf 127556637884486) (lf 8121147495) (lf 8121147495)) (lf 1026920779659116598)))) (node (node (node (node (lf 1335431) (lf 954868679756480523) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 7822284278442500816950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 7305658325498614562824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9445854497302812360888) (lf 909834882774548548) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11610988677) (lf 6862963498122637312024) (lf 11610988677) (lf 11610988677)) (node (lf 106114751766673) (lf 7822320312737077985344) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 7010501415318493364236) (lf 123709085573321) (lf 123709085573321)) (lf 3326247)) (node (node (lf 1237015) (lf 8412724187497681911832) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 8486529211176512684116) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345490641) (lf 1071957876451164182) (lf 141302345490641) (lf 141302345490641)) (lf 3514795)) (node (node (lf 1843359) (lf 9150611975841031946284) (lf 1843359) (lf 1843359)) (node (lf 55531042054213) (lf 1103489671985922086) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 1044949473899970598) (lf 136355080093896) (lf 136355080093896)) (lf 864785690750451723))) (node (node (node (lf 4630618117) (lf 1008916277022687304) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510458380) (lf 918834386655871030) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436448837) (lf 936849886690279432) (lf 5436448837) (lf 5436448837)) (node (lf 17249018081) (lf 127557308186704) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302663) (lf 1026904284635496472) (lf 1302663) (lf 1302663)) (node (lf 837769598262853778) (lf 9150539929242110165056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704818709) (lf 1071957875780075532) (lf 5704818709) (lf 5704818709)) (lf 3473717)) (node (node (lf 48929945329673) (lf 94565113954348) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 1103458883646619656) (lf 4228309023) (lf 4228309023)) (node (lf 1035953273856082082) (lf 7674593222366639472676) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3285391)) (node (node (lf 11208532131) (lf 1008908577555300404) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 134703329247300) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 101166881636400) (lf 7449960551) (lf 7449960551)) (lf 109960223064116))) (node (node (node (lf 319495) (lf 1026937269984591883) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 7379562422871689527354) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 909801897425715208) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227913)) (node (node (lf 11879456909) (lf 7822257240352062128152) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 8265096218100487585864) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 7674638249566820237332) (lf 66526426865737) (lf 66526426865737)) (lf 3522881)) (node (node (lf 12550627475) (lf 837764095804915756) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 134705744773128) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 7674701308757696561188) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3539321)) (node (node (lf 29140078338053) (lf 1035937872303685684) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736546106338197510) (lf 1103512763877933126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023669) (lf 999895880608448560) (lf 2023669) (lf 2023669)) (lf 136347495333899))) (node (node (node (lf 900803498022609030) (lf 123154631311456) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 918836585679126586) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 7305577262904345001996) (lf 16040730831) (lf 16040730831)) (lf 3227925)) (node (node (lf 10403111059) (lf 8265042148516679974936) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 954875278302806092) (lf 136352328261814) (lf 136352328261814)) (node (lf 696397) (lf 8781587009179482718228) (lf 696397) (lf 696397)) (lf 3244363)) (node (node (lf 4228112411) (lf 9150485875051465343020) (lf 4228112411) (lf 4228112411)) (node (lf 17248559281) (lf 134702523662358) (lf 17248559281) (lf 17248559281)) (node (lf 135805726941351) (lf 855785095410728998) (lf 135805726941351) (lf 135805726941351)) (lf 837753102903230488)) (node (node (lf 127005875298467) (lf 123152416636980) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 828744803935240200) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 1071971072872398928) (lf 7986798647) (lf 7986798647)) (lf 1116992772475125814))))))
set_option maxRecDepth 524288 in
private def p29870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15822b1c5ef0ac513062f884c0898b17c4262407b80c601ea30fc5ed0c3d188e2f686228c4317b43104f05828a3c1277dc0e71df5082e033820a9f6b16b43194fb380ca011c78c4fb180ca062c0a481348d37062c03281410d353ebe32286329f5b1afc35ac7490d693eae032818b028e04d27c3c0650316051c7c34fa98c860ca42534fa7816a171a77ac04701b6018c77a471781d612b2369c7170da51c0e36a87029d2b012c74a4077809201da347c7610d1d3e9606f82a89f47077472b4fa180ce062c16e81349f3f09e41524f9d8316032a7cdc02d07a13e660df81ec8e2b06fc0f5467587ce1352056c0ad0cea1cfc38a85028b930a0c2e44f9780c6012c03d4f95808e39d27c9c67501593e460258e749f1f062c2694f8d81da3e2e23e80ca9f133b9404c4f87826a005478c4077828601da7b9c27d05511a0639f86808ddf12147b94673815a19cc3a986ef1ed53e16375865a9f07016c04486511ed93e063a68f7f8dc21b7c1b1464b81ee05f432546fd8ec61bf27bec08f04ee032a337c0ad0cde19cc3b087530cb61bbc038800507ad3dee06f8f7980ce09e40654f7787fe12627bac48b1ee70a1c2e24f71806602627b7c0b705513db6233805b07120fe41ec4f6b80b60fe41ee4f69890a17127b3c0dd01953d9614185c48cf319e40564f638cde02b23a8c7650ea217727b0c0c7018a17127afc0c7018a15d42e44f5d8166031415446938d121a4a356c7170d593d6e06484b08dcf1d4c3734f598382096a782c0f90d551bd636a86f49dcb3c140564249809e09240e081e682b30c2c0568ee502b13d5e0df8ef29eab053c1834f5380b6033c04a80711ea3197c334421f8616087a76ac0671da93d3e13d83569e9b021c10f4f4b86aa3d2610a86a50eb91aee3b286ba9e8f0a441b14f4581d20de479b4f43866a0d7a7a0c6df0c2a1b843af4f3f8ed61b2e3b286ca858f3b1c1634f3d86f20baa79dc0e905513ce638686d50cd919ae35687170cd53cde13c82a89e6b1d6436d4f33809e05e2798c6bf0d4b1d243524f2f85620b0c796c6c10dc21d7c1aa4ed584f23b52795c40d09591b2615986c89e530ac4364c6c9061d3ade14c835e8d933adc36447598eb61d6233bc67701593c9e78682c29e4b0ac41614f2385620c3a790c2b105813c7e0c9835a9e3b0acc19d830e9e3711fc2e247678ed21d9c31d467d8cfa1d8c32e46598562196278cc0e3028e01da78bc47f01953c5614485c48d5701940cb82db026919c611080ad0ce21aaa354c7610d513c4e0de856903f11a663a986988cbf1d4c32f412380ba048a325c05d0c953c463b486c89e1f0b04786cec70c213a2e0248e8a8d771aec16046678ec6199a785ce4f0e413c2634b8f078ec61aaa782c66f0ec21992781c047009205e2328c6f5015a194433c4f018ce602b277fc0ad07b219cc77ec7530ddd1a7634e87170de53bee0258e729df3024423c80ca9def3bdc05646898ea61a2277bc6751d0e0482325c0ad0ce6192c34481288d0b1d843424ee380ba3b8a77ac13700ed3b660568ed90cb53bce142806705b2080a778c14b09a93bbe0be81209ddb0a141774eeb8b2607b234ac7610d293ba603180768d231d8c34846eb8ec21baa773c0ad0ce6192c37783d69dcb1a44338c7630ce13b8e07b8ee1815a19cc325868902451a6e07c81348d171a2c39f869a9dbf1a143b0865a9dbb1d8c33e4edb881e133a327c64f0d391cde3b581f18eca1cda0f4c1e9002e07c276cc7610cdd3b5e03382851dab06fc101407d80c601f23a3c76f0b9e195632a87469da717d476186389da3006401681e69cc701347314ecf891a116a729c5f51ca50d562fa861086a70d5406283528d8f17c41da84c08caf195c3634659861e1b2432c87550c213ab675686c89d9b17c431041cb8392072c2f54ecb8bda165430e4ec39d861d9a764c12f05dd18ee2fa863a9d8f1d5c762c7650d75194e3ac86530db60d7a761c6590eaa184a760c6050bda190417b86209d7f17d43094ebd9d0600ba75dc4fb13153ae62fe863a9d6f196436b83609d6b0d841688eb38dae1b0e3b486c29d6317c408b84c29d5f1d9c756c7690d713aae15782c29d53014c0f54ea78ca61b141684ea586360c7415d822c8d7b1d6c35e4ea38bc2396a750c27f045912ce31b85cd0ece1da43a044a9895202dc2594e9f8bde130274ec5fd066e0b3a74dc01500560f2a74cc1c303820c7a74bc31b063e023c0e0828104593a5603180e500ed189631f86249d270c9418f4e918c06188a747c3290c653a361fb8c5c9d17018c071814d00f13a263788e878e7e1a2a2bbc5710aee17aa742c0bd018600ba741c1c3038a17aa740c60709a201a424083ec9cff180c30e4e7d8916032a73dc5e509a539e632086249cef18043114e7581c6018c0a980769ce7018c20c807a9ce31484737c47d096139b6031841700f50a9e07482a69cd703a41bc82a89cd309f42e34e678a4a18ca732c47b00d2101c1c583ec9cc311ec7304e6380c6039c20a807a9cc3103c2584e5f8bf213a43094e5d865a18ca72dc32b0c6539660e3822a9caf18442a28e558eae1c8e3b28722894f16c4319449f893e129c0654e538c2218e4728c7551c9f1da43b34e4d8bf2184a725c6130bb20b02724c2950ba9391e15983310619082e0e3827f0415391624884951611) (ReplayFast.packedGroup 6 0xc9c3ea880d05620c4c36786b5207920b6416887909f641da416d07b112617b431f84c30c66219427f88530b6240a43d4873d035a1adc83c882c9a5f34bc69b82830b850f4e39e86b707a51c1607084ae888b41ec44984450c7e1c12818c39107d91c1643c870520a1111622290330f511116818907b112617b42228887108f16bc3194445908e40c483d88930bda022404186330b62214c447839d088940ce0448083010e0a4c11f86af0e324182818d081020a020c04387d520661afc35c86b51e2240c481a87a8a0673c94164880d03b2410a382c705206621941e088870732223c29690272113150c843c71f0e7140ce42384fb206621e2811c083010e078412086b30d7a1c7c16285db0a911c161cc884720f6224c041808710a613f443c863f0faa1c143d490230d5e40d2811c71920e91c1683d88930bda0224041832d0c6616bc443888f088b1244813870508890f4e041808720450f261e4801907a542062618865210213ec43c508580a2113c841c38d0795420642384c310ca40ce27f8853206640a42d6888f0e72221c296871f073e150a819d07b112618fc2f68083010e18cc196903306561ea4367882d20ff1ad481d507d8bb6150a83dc3550eae07c483a5033a05e40ca188c335062141e60418087207541de2618864a0eb02240439060a0e70294838c16302f141be1e084c4a0db182c176506b87761312834c6430a4d419e1e08562a0cb1b3435e8f24a0c7182c09782eca0c3223c82fc5b90b5140be0428087205d4176197831a8e0b1c64382505b8732130282cc60b025e134a82bc539005d41561db8462a0a70a642ea505189f61304432504f82361312826c5390a6e00ba825c16309e940c60428087064a40c2824c293047d411e04480870b5141161928632a0870c943d450419e6a0d8281fc1ab033e032a81ec083010e0cac196882d0f5240ee14a823ea0730eec2605037865e0d8281ac1d9048140ce193880ca0632034817c7d5205b0ac4189502b838208b2814c5ad111e221c813c089010e407a812c0890106021c27e88530b6216b43d4888f110e14b42d5873d0d6e408e0ed8240a0431d6439c501f8a5a16aa78fc281062e3c7a7b3c08b1ecd407600a81e6a037014c0f650198cce1bb27c5c18f01d63e2a80bc5ef03d9405601c83f507b23e167c28070a02703fc7d550118a1e13ca807c5b108c1403605b80b50b89402e0728e6d809a39b2804c1450269401e26183d0a00b1414279500381a600fc2208098a003062c1b681b49fff0e4c2f54159810e09b40ac4ffd84f60da47f84ffb9eee0f2a7facff51ff30dfc1bb86329fef0f9c48c4ff582ee399c15482ab01920294257445788f60fb2129c25308ad3fce13d80e906da0a827f8c0ed05513fbe20483ec9fdb14840da437386e618ca7f5cf51012d3fa60cc81349fcf0394349c0490d253f761ab8359064e3f727cec0651f393f9607684ac9fc70db47f0c27b1e753f7e1378f0086df0dbc3194fdd856a0c7a7edc36904f60aa27ecc34701950a260cd82889cfb0e0c1eb42e785ce0b842f54289851239f27ebc68f02b53f56158830c9fa7110404b4fd185960d42739c0e71ce53f3e1608ec50db20d7a255c47b09553f3614485c69f9712f40854fc99d32079a349c1511dd11a06349815a801f1a040074e7f81aa08dc73f4fc79d0607ba7e2c04b1dd13f0e1c183d888af115c0534fc181f204d212cc17d01ee048a12ac2590c6209527dfc38b08120f3a7dec559079d3e862ac81e89f130e2c1e74f838dbe0d827bbc38f0bd53dc60c086fa9ec70a241ac4f5381c605340248ee89e2710447cb4e918cce0252746c60b05e50bc630582ea85d30ba42f382f09d031a741ec4e7f806602523b4c0f702511d960418f888cb317e432c476388de3e0a3b0ce8109a5087e043821e8eb7035c7bb475380c23c4a3a7c0831ea51d262f68e908e7f020c7b8473b88063a32038c05b00e1026604180988443021c110415b810a056a1edc06107b50f6603083d8812b020c04a442b811210aa1ebc06107ad0f7e03083de87bb01841ee41f980be07e2094c05d0251049602e8124824f0174093412180ba0482214c089085110b6044842c812f020c04b4223810e088a39ac5ed1cfd01de03280768e6305247d047258eb61cc2362c75b0d891a8e3ad86a28e3f1d6c39246b18eca1ac2324c7530c9119fe3a9867e8df71d847b146e18ec21bea36fc6e10dbd1b4637086d08d831b8436046b78dc21ada353c6e10d4d1c7638f871c8df31c7c37c47338e921cea396c7490e651bde3a486f68e4f1d2439345dd8ed2177238cc7690e691c463b4872c8dab1b5438c470f8daa1c42386c6d50e191ba636a86e88dcb1cfc38746478ec6191a326c7630dc917763a785dc801f193400746498c92003a323c647001d3bbe07b805d1ddd3eee06d80471dd13c660318f189f7318047654ecd8c063b32750c08f1d4118962f686249cef17b473b4e798bda39e27dbc0571cd939860738e609ce303ac73840a78116029a2afc5ef0abd080e033820288670244219420780ce081a102c0670409082603382088463023c118422b811e08aa116c08f045939660478e58845f023c117461d8bda1872261c5f109850fb603483ec826b019409a407980c601e203fc06300fd15762f7855c8acb17bc2b245618bde)) (q (ReplayFast.packedGroup 6 0x167c29a8562a30f030405885a10b5e0a928c1c52b0a85455e8ab83fb07ea461c8c1849507de030c0588067003e12c46ce8e21231246361078d66a313156480d5157a2ba462c8c484e5112245843ee85f30c161fec75591570d71462624a83ef2311462e3039160a313030c05880692315461e24a91872311462e2588e2aa3130fbc06180b100d212c4717518787f612541f780c3016212c471f5183892a0fbc06180b1230612c467e458d9d8a0b222c4c58d0bca16228c1c49507de030c0588069230612c46785183892a0fbc1fa914119de460c8c2d15d0b41460e0338cd70ab246061078cd2a2ff0fbc8a04fbd804200447de51438ab2450a8bec5f50c6d45ee2d880a508c5194632883dea2f30e242144ee382fa3b8a8bbc6bb0ead45d60ee8f20a2e707842a551718cb61bac1eb5019a032025a8b7c60505ee43ba7e7c2af1f9d45b636c916b85320d8a80ac383202934f6034806700c6307c69e82131ae945a6034806700c60fdc2018c1e8fcf0a643f35167841a083c61a516590a6458e86c82c0a2c301a403284d49bbf3fc46ef515f8c9a0e8a8aec06900ca180c26a515b803a004408e5159817e02c419581b4a2af393c8aac5bb0c6d454e19b8eb922a30d7c8a7c6df0ee130de1068c36a29b3b14161514b818202c415451498422083c6a551478b5e15928a2c5350b15450e008801f03d9450606180b10961001633086f107f20f5c00280709dbf3b7c093513f856a44f6192831aa2770e0c1f983d6a273130408e5137808e036c03c513588ce10dc21483a322671b9c37f513189120fb27d3c0b71f4d44be13480d11e0144b60e58202a2570c9c319476982fa1da2894c26b03f1449e02a8423079944962179010a247036c03d5121878e014c2b1511f8a4e41ec24f511d82ae109c27b48938646224a88dc067040a009406551198eae1c8c2a15117864618ca88ac60b0bd53a3e3218e8ea227012403e51118c0a167430e510f8bb60b12886c39f221714b42a151098c16134a883c4f32052135a163d1070e4e15142eb85db058e1842883c6bf0eba0b142ec8610a20b063482151038e861752875c53521d5420e2af855d00ae420a880c60b099d41f635e871f20fa0b0a844c5b90a5a42242d250ff8b6e14cc2d250fd865a16c4052825aa1f70eb41df802ea1f30cdc1b050f787020a2c2e750f59ae236142d18d8ea1e71c7c3a250f18a6a0f9c2c550ef8c82187a876cec5058943ae2c9855ca1d3076c2a550e789221732872ce4f0c71438e08390e18586437e360875f0c25211e2f78846a1bb022c047825b04aa16bc41a50db8a8a436639386bea1af022c04681788ceb181c33a50d583b23c3e1578f0ea1a70cec7294cb1847208d465850d18eae3b147904c9f993e08dc6a650cf83b2076c3e850cd8eb21842865c52d0a89432604580230026023408e8178a18f004c01281e69ea30aa412a4eb58caa1732753c7330d9d36b612d8dab817602bc1544d338a6a17aa41ac013004a07b2412c6550ba1201e753876c85a30b4432bc6570ebd1ffe258845e8feb024404684f88fe300cc0388f510e7d0d464038023017204d408f81490ffe1fc401180b9026a02ec0d283508fe306946998eb10fe220d441084db034e20923f8ceb10fe2136c0d387f49a67023c0468d331b5a0c2c6f348358bf20acc1988eb48fff008c05c81350292201c05d90c70c560cb41958351011e43143ff88350f620cc46d5821d1135431e045808d0d3605e2403c023017204d47588807034e13ec40450c58c061882861c0bb015e0a92860c6030c82188285fc27f038e081285ec279216542ee02880a6a173189c0e6c1cd039e17aa85bc5eb039e0c7a85ac08704c619da859c1bf04093fbe1c58fee854303a41bc82a0a16309c40c38f00a15f035406b8d52a15b04f409350ab8bf618e2854c0e9031a032a853c3790545429607490a3831e032a850c2770549427e23d84ac9b6336c413b8dca9b6f36dc13b8ddaa13b0704115509b81c63f12725c3610db21b6c76287591c951d9e3b38754a133152c84bce550c2141ee032907aa12b14b42a45093a086032c046831ea10342041825091a042169a847c5cf211b19543ae50818c0606348404f859f0a0f5a845cc85027a31b2840c1b50c7e0bf4310507b80d2134283bc0eb01ba320a83ac0330876025a830c0530239414605a81b4885b11cc2d180d30876025c33286e108593f2e33380968087010c7e55043811e0a04065503d850a080a33ec401097a19f403840f781e203dc637503584f60d6233ec67d02153b8602e8ee0a067015c2ac81eca06314ec30485eaa05f032405b8205002e01ea814c481206140962d39023865e086c18c4d378bae18da155c357062a3f7206fc0df014d0a8e15580b5054534be35e86da91270d0c15a8318911f122c73448878b76173a43cc5bb10cb125425948538a561512416c7110e41203632086328e6b16e431c44458c7e1cd21e9d07b112634dc2f683d30c6618fc43c844509fa13ec42986c710c91f56399905e8f530a041ac43d38106021c1e988870b5e41d43d4873d0d6e41221e9c0850112021c1e985b1111e214c82f85b90e7a1b4481284ff10f22194817880d088a13040b183ab1a5e13d4283843287a71ea469b882d020a0f4c814885309fe219426087d50732408a69bc085010e) (ReplayFast.packedGroup 6 0xe3489c470b81f20b5c80445c38c0e16122e0c5c10192170a325c5bb0c721db43628725059e176c2b645c584f2081228fc3fd088200fc0698469070644ec3768efd0c9a1c2c1d184dd09310a86026841700f104862fb852b22321842010c06507de147c150802102420fec1fc8d252282019401082a10a3e04841fd83f91a4a37cc2908d28824301940318105180e0fdc0908c0486f7030c06085c486eb3b0c31b4265820a130a0bbcf4d0d5a42d2010c2a100420fe41fd817718ba099460f8dda84cb019c1088d9c82ef46641f780c3016212c428f802105420fe41fa83fb020a0fbc4488e210986019c6ce8fbd23190086150802107e60fdc0318177189e224428f8c5d020a0fbc0338063184203042618fbd182a39ac1068c3282ef147c010810502434664261915d230a136426f8880804305dc62e82a10a3e0fbc0318d3d18c20fc42348c5104ca1dcc1bd837501e2018c02c81211dee1a1c041808900023b745f88c5f089e00821bdc063018203641bd437587de018c1508d3d18c20fc462883750a3e04140be8c0d02da192a3b9c0bf0596317428f80f102ee018c69e8c61054211a43b980c100ce308c166835918910dd662e82a11a7a22440318c6107e2314428f80f102ee11a43b9810506ea2d6c0338c2307de12548ae8823110238c43e48c35041a392a132c06700c6308c060826506f739ac61a437580c61dd45ad80671846016413882cd03060dd477b80d906f630d23bac083010a2fc40b58c0c8ee7019c0318c2300b20de41b58c351892099406c82cd03063bdc3b982f50ee905de03182a107de02fc058813702ee31441f88c6117de46640da4bef835a45020bbc0630a3e04dc5ad8c5d020a02fc0588177036a45641be863306eb0fbc5f7417787de147c0828c5d00c62d6c0bb837d06ea2fbc319417787de0a84031851f020a300c63081770c97192c5f7c4c31b2d192e0318b5b17de18ca0bbc46900ce018c61180f1018202fc02c801f02ee05b4196832717e23034115808301a605f4615826b02b2192c7e88c4898bb34f46e74c5b81e2048a5edc18502450a86150806917b60fbc62e8c03a33245025edc2a100d2307c62d8bdb1baa01a40338d75041e450c6a84bdb98b62f6c15040218042004460183ca97b701a40338bdb0422366a8c3c44722fd2f6e60f8bdaa2ff130c1e54bdba2862f6a62dc2a100d2316c69ed19922fd316e62d84030802385a62dce1907fe38aa60fc379229530260bb8632980712d40854bdb97b601a469e820f1aa10a8603480630a3e30f41508c5897df148c83d42a187de461c25a8021002201a403184bd18960f2c21a8d9709be13640328c03027603c408280c1183e2fbc01d8c5b181205e40be832d02461a1c333809701a20a8262dc06300d22d540b686331be601a40318c5b0a4631568ae8880983f0fbc01080110796365c033806900c6307c0328c0316aa421422a8c5518ae0224233837b1862099406c8ee102fa46228c3c105230d46260b58c0885430a84618518780d2019426184d10a0a45748c2c85b09ca21b2763d08d0b99391e29a855c9c7b1d7430a46d58a061b543464e31a30e0dee8a5837386f60dca716c21d1c8d386e2dd856a8a3f147c6f9c50120f5377e76382c29ba742341aa4dcf80d2467462ecc5d07f636661fc8dfa98bb37d45fbc4031be52246031852511220fdc631452587f61492448c06318cd14961fc8e3e8a3f2fdc4488c5d0a4a05d428f4cf383c22f661648bd1a1b2152a28fc3ef07ea0fec5e8851f19e62f625e8d19717a133ce1fd83f507de18cc6cc85211c492f661fd83f507f20fbc71f8be1230a3882292cbf71122317428f8069003e14945fe8cf317b210042018e172312083c6b14bd980d22ff41f78e2b17b20ffc8cf8e188a4b22445fb8c5d0a4214926ccc0c30162464a5edc28b042234f2292c51f07de030c05880691c622f6c20084031c3638b40ba91948a3f030403486430a4a36646e7851f1fe2374a6e7c0692296373c2018dd09b33190c06083f907f6366428f914b1bb536666ef8e3c8a4b36641fc83fb0a46149471e4d9980d2019c1088d990a3e33ca62ec89117ee0fbc034806320f6466c8d08c5918ae31741fe8c4b0a46018c0348b55233d4686031907b07de46845ad8c6118ce0fc46288523233d4686031907b07de0fdc1f98c63189e148c8d051a38ece0d528d0c06316b2467e0ba91858c6615548c2519d80d2018c61e8c4107ee30fa8cdc8912333148483d4f0d9e1a3aaa8cbc021002217c42f783cea32b18cc8c9c453095945a60b182b50635455e86f8f249b2f008400883cf0b5a0f2a6cad18d1b3934061f785a0912322448ae888122c21f2430583550fe633d63ab8ec51d5533ce03480671b2e45a46ca4bfd9c5e100c7194bf797fa01a40318bf719ea33c42018cf299eb01a45fe8cf50a4245fa5fecbfd07f6340c5fe83ef1a0245041fa83f919de455c8a18cd2a2af019c1078cd69a032ff41fd83f91a02148467d4bfd80c62ff48c983ef2282455a8c9c0630a42455e5fd83f717f100263788efd1d0e3c0400481229123144c8ab849507de030c058806900c622442588c569123455c1f780c3016212c444851918a6a157a61bc5e509a9309661b8c24912312548ae80c30182019c0318c2118c213948c588910ad2171c632518f8b42))) (q (q (ReplayFast.packedGroup 6 0x7c0e88229019508b611692b8a59b0234012926ea5574aac26052cb8f961f2495c52aba096058c27c848325554b26249849513ad4b1e29985b70b4d4b1627e89eca587124c2e648658b7217f4432422d818208b2960c32724de05e400b81a9014d4ace19392b3031a0c6a95fc31b063a023c95a52bd811a023c18e52bb815e02e40da52b9864e4ad401792b782be49ba36dc2950db54ad615d82bd005d4ace0bc80dd03694ac614a835ea55f09dc11652ad84360c72955c3c125530e3421952a79d5e0b0a952c5b922f94a8e2f782bb0a7217aa950c6c709613b1e7638ebea53f14cc2df902521554a7627484e51d62241294dc5910c4545468a886389d6b1d742488eb4a53307641604d338aba34cc2b252978b724a5614a9293a11e0d52948c5bb0b994a3e7279242a51b03140cd8ea4a3b316b48ec528b8bde16b4895526d843649b2944ce8303cd1aee35d876a8db71b6c1b1528789fe2c1a942c1d924554a0e3209116a503265c596927f83c249e62fa9278a4fb0a540f08fcea4f70f04260527986aa395c3ab85db0d7549de2ec9162a383470430a5275822e1312939c58d0ed549c6304853d0bd549be18f831b050208b28a6c105229949b6197831ca4b30ad486045498d7a1c7c16292590a9149ae26092698732425a933ce550c1d49961c6926380aa0f32930d0cd21fd497e0828eaaa4bb0e6408292352129496e3038bf0a4b30e6408284c4a1b7436c1645257856a0d3418c525580ae014c26252538b7e43fc39b90aaa4a317b415a86050bd5493e0ec823c8ca7194c308524d83ba2e32925c3371f9d425e84b910aa49343fc39b9242a48f1c9c6e7524580ae0f3a921c5bf0bf618da920c1db1cad48fe376913aa47b0ad444983430c0a0bdc3ba82eaa477181417b82ea8e231c443aa52398a5617dc72b523789b627f282bc5650abe0f1482b5235a1b20b228f5d15123d934ce2f48e968bbb182c69944b78a5a0abc2fe922b0d7e1ae439385dd096e42528bbc1e1055e45dc309409d813a47ac0bc5233a04618e2918c60707ce133a917c5f70c2148b60f0922b855e0b02914c323056a0d0c18d51b9a372163a913c0210fd5489686c82c4a44711e42935221891a149a90fc1dd10a5487623c8432a4370ad48184391872212042194f839f061dc290cc535242f181c2f55215888e1302909c4790961484679282c3055e285a907d1c10c25483604884c109860e34089802ea417482457384eb123d482627284e91201481e063835887870f0c827520586522032901c7390e3e442a425c0211095466e19b919aa403463c2b251ff84ee08c20c9c19306ad47f60ab902ca3f700ac00c811ca3f30abc16251f7876e45ea251c4a3019547d608382c2a3e717b431f8632a3e30a2c1b151ef8e321d028f6c5fd066e18e28f5c1a3023947a6082815702f1479e30384cea3cb181c2c751e3839e07042af4d3d8bee34f487f51e1a2aa46568ca876ca3bf136c26f8aeaa3bb179426751db9d5e18e28ecc3b721d53b4e2dd8ed2a3af03ac25851d5823e1342866c5f5219a1ce2723c5911c8d474e0f891d18e8617328e7c4950b9945562fd9154a39b14b43e351cb90a6173c8e4c20d0ad9471e30184cea38b18042c24b258b762c928e1c13509ad3d067a08362a38316343ab51bf805e0af42f551af8a5a46bc88651bd9a5e0d8a7d1c52d1f4546ee00c81eca373177c31951b7820e239a8dac01f018208c28d9c29f04bd20362f6880ca36340b47568f20a35f421c2d547678ece184a8d6c5b906e946ae19a8a96a353030401751a78942149a8d2c5b91da5468602b846287730ee4231519f8d820b0a67accf51c99467682f85b90e661dbc31c519ba08239328ccc3c5232f07942b151958eb20d52897c5fd066e44ba8c9c5bb215546360c480caa3130f1423147bf80421efa8c2c5f51cad456630185eaa28709dc1545021a042417a8a0c6030c8944d60e3827f046144c6206858f0b3544be0fb864aa25316e48694f3f9e7e18e2891c4d909b6278a0acc17f02b1386e2fd8e1a800b035c0024cb1870a44d264fccb1193d4466041912ea163017c858476381ae1d8a800c0e9200143062f891149fa7034c7e950b581da427a854c27b215141ce1939072843f09b410f475384de1d4a3a7c0330e9d365e0e48d96a10309f47354f9f81ca3e7a804c3371d713d8e0cd8f6284a70384129473f819e1cfa7e8c63f21893ef602391229f0b0bec8604e5984fe39627a6c433071a1312761c0c9086513de0b184f69d430214043902c9c97122c14180ca9c631eac2d788888fb3164430e47cf837e080a3e3c1dd0a891f0e2dc85cc847f08fc14987990b5e16c43e787d90f86409c29684ff0e721f1c38f905b0a8508fe3ec85b91c621e640448083010e08fc357871920bd38c62d787cf0fb2409c0f887430b9d373e0ed88529b3709e4104466f805200540f640018cde00040058f849b2f0b541034d75837e081a69ed0210c2534a62ea908d0c2931761b5908098930e0c1ed45c9890a172260fc1bd22512bce2dd85b915e5303630485350b092ff607282a88e770c7c1228e968a4b1494631873b18cd14962928bfc980f152c601d0f30b9d07ae0e081ea97e317ac7bb8bef8a7a00ba1bac5f506e90d6e1ad835906460c7a448c57322611dd60e38ea08d5703fc35547738032) (ReplayFast.packedGroup 6 0xd14082831d043643a416186bf09f61ad4399901f131e078497250e989f627dc49b9331135d1be603786f921d14cc62fe81db26554cbe50289b320be1cdc984532d8c060e4426a532b8b7218dc994cf0b219534de69b85a6a4bb130492e84c2a64f4024757ceaf24554c9629685a6a647077498b531fa63e432a990c5ed064e058c99086032096143c27c90b7072210cc15e8019071a4bd4260811d02821352990c1630bda0c9c30187f52096144427c915d086242dc15a92b51d4a045482850b7a16e49ba98fc6b70e554c7621892b4822b04540508178a6370f0c1d792b4a6334c4c2ea5317a456436486552ef83c2458e8b190ca9f033e042ea52dd852a3924947d31306bd44b687985d49d3334bc1614dcd89f627da699c5330bfe16dc43cc1f70ad91f161938dcd24dd128e00b80290239126e24d84a28e53058c27c46f98e521be4202463d81c601fa310c1dd055e459217dc287225908b631e816305f64aac11687c513ee412c31085011a6616e42c8859725de27d494787408c7b058c17d832709f608b44ff89390f921f2c82586210a024a2c69985b90c820a4c31e4621845a0c9c0b192dd2556412c94688791d32188243cd2ab209608b4193816325ba17bc3018f850a1e17ac27c82bd10f14c562738ae4a627195436e531189c2276a985c2991a514bc614c89629d9f109c76752db8b764b9a30bc5cf0e86185c3a052c18526173a877c49320bb0a4c6944e798b724a4a432c4270732116a35dcedd0dd9185e0f88e4f253d0bee955832720ba185c35d86412516058c82582fb24de4b0400b802910ca047217dc163064e179c15e84f921de120c17d88798866006408e92f490cb0bec73c46bb845a185c320928b247a1aec95585970b22412c28084fd10f213ec95c8865147121e656d8b11147e17f443c5287a5ea409602881788c2f08b495583270c2e058c825928d22ba34cc74c87a90bce13e4048928720494b6687d855ca56716e48f652878c52187230bc22d25560c9c30b816320963a6496e928d0c431ea42f382bd09f2120c2198019071a4bd47e48563023a18a40a786208c2f08b42cb83270bde16b494587ff0c2e058c82592dd250e3f242b183b125b14a1e73891888f530c7c3d4831aa1db0a642e75083852a173a74cc32702c64b74928822c9b9b005c01492b295f30a646df4825877e158235dd2ab045a058c6e686412516209474c923d2096140484186010c3e0bec35d84ff15f2260a35dca4125b60abc35d930895f32be451d890b055e4c240ec810721da1daa841d08309fe2c64924842709f1209611685911b9a1904945923d2556412c2808e99210613fc4c48b1905262092841c983160a28ec92182af03b21aea6e6cdcd02c60c9c96e822d2096140484184ff13062ab414a915324a228ea841c501064e4aac96e8989156e0a548a992511481409696e92f1210520962dc924324921dbc21c88249d334a1c58d4dcd845a058c985931120961404193915d1a6616e46e64d338b5a0c9c69983b7078a1ffc74c4dcd8b5a45742cb87ff0c7a0a4c14c89688c7b16442e082a30c7a409425c84f91b9a10c41e292b4a6234c2c19392ab13122adc14a904b0a0218f415a9153148118f62dc863d0b9d4c3e2e08d58a61708b41938163132e2b0c14a904b0a024c2c8a98a4ea6174b7492850258b220a8c2e08de28c7b1d0c3a081f11c9e18dc31e85d7204908b698592ab045a4174986c4fb09fa2792985d2ab045a4174983c9f109fe279a82ec22d25564174981d30726054c262dc85fd0c6d417682e904b0a0208b4984816324524aac27d8e5f89fa2bfc51c92a50eda1d6472f81a512114c26984816320ba48a411684ff160e28ec15785f9209614042dc917d0ed61db47628759058612ec3095309a5562c6c8258501260b16e48cad19522f9417682e9305045a4aac983c4fb260d3a961ac8ea4a60f13f45805305a0ba08b49559303963a13fc5845301890610ca82ec22d2556412c280905d09f613f457f8981155617d42dc829522fa1db43b787590caa184c28d85d0a0bb0c9c0b1930109fe2c1c4c18aad0b720a548be91530ee2417451d5301a5560c9c4c48b1b156e16e414a917d22a61dc4520905d8dbe0ad482e835ea5ff14048255083a10613e297bc53525ed4bc69788d3305760af487d52fd8b860a1c10152fb87ce108a957c1c1255d4be629a8560a5ef0f9c2e152f582f203740534e8d825e3a32979c017005a0f2a978d2dd1d2e157a2eec5ef0bb94ae656984fd15bd3a6619392dd0b5a15742af83b11d324ae2975d2eb25a54bbe4f891cf13b14bb626d84df09c623fa848d0910c214b7e0ec897e845b0c9c0b192dd0b5a08b41db85631f9202840298178845b4b7c0b181a92516449427c84b1086208b48c4c5ad01424622116c37104594bae26e84e115d94ba62dc92e785264a4a927c293249d4b96149823c8c9717f432552e394a2136451b52e1855e17e416752df8c8a4a2a96ec5e90a7249ba96bd2d7156d4b6e0ec8988a5b317ac8b092b4845b0c9c18d831d00360aec11652b3823a4aca891d12313c6280426c89f8a2474b6489184e513b14b664ed84df13e14b5e2728a9ea5ab290426f8a2ea5a7248448384d912394a3605c928c8fff022c04880af017a1ffa3c1c0210f05006e046801b257d4b4695a8318a59f)) (q (ReplayFast.packedGroup 6 0x49bc0d5801f019610bc28384f6822b129424e80ca813b08b40e7811510e602740b184b7098613e415d811b2419027639b81cf045a0454439887510fe2cbc58b84e309fe247c581816309f24cbc04e4737839e08b408a887310ea21fc59783270e6e1e4c15682b513f6292c2fc90e1020a131498d8163266605e40d490ba8f2712dc39bc1cf045a0454439887510fe2cbc58b84ff0bea2c0c0b1809d055a13e44fd932f21c6247a04ec7dd013904560e7887f045a045459d879309f61cdc590479389b613a45908eb112491cde116887f039e045459d8a0520a212de3ee8b08822b073c1168115096e13f439b84e90f263ac42609209076a24323c9c4fd09f6218442e8afb122e058c99784f88e6f407c08a44b78fba1eb208ac22d039e21fc5038fc7055a0ad40e7822d10fe04541938163209612dc27c850f0ed645347a6454989fa2c3a0e7c737039e27fc43f8b35045a4a020e7c7371d2e0af415d82ad0f26073c2a484c30982041408b811b0732219c75287a30f4a229c01784eb075625da433c7931d2e1524261811b022e13040e78737057622f496584eb0756276a2a4d01f039f21fc39b8e97056a2944156852d0f2628044cc81e10a921db40e74795875e13023c9c793212604523c9c1150e6e3a5c15a89391cbe26c239bce97057a0aec43f873710ce21ac26184c1022e046c44b929d09d20eac3c987952569225e44d8897125600bc27383ab15ed21ae4338e9710d63fdc828c2ad064e058c82584f909063d3408285f521c13fde39b887f112e226c4338e97057a0aec1938163209613e42878f4d023600bc27e8431162921ae74b87370fae1f6c43382bd05760c9c0b1904b09f2143c7a6811b005e10c496248678e6e3a5c08a8ff709d2136c48d886b10ce13f40b184f9265e2bfa7fbce97056a045439b85f51fee13ec5239177131d3fde39b8dcc9d4b078491290949cbf17e492047379d2e0aec2f3832702c6412c27c850f0e6e3d3408d916124191cde0b18e9709f2109c82585110a021fd43d68737056a0af42f38ea509ca13a426d91611fee4cbc72f4ff7826a23f426a92491fed3a960b184f9084e0c9c2fa8ea50c25407e825850123593a963ab875503e2393c80f926d0c751eb69998e968e6f3a9408a8e97056a0af415d82ad10fe0c9c825816309f21404288850f1e9a041408d87370fea41443d6802f086213f44c3505183c20b1435f872720b6425239bc52d0e6e26da752c1151d2e0c9c75892bb056a412c0b1851120a23a927a6c4c502f2113c7a65277a4ee1512956c6070bd62fbe29d8beea51b058c18d52418a5a49023b3c5f50ecd3a5e3ee8e96a16f14b40ee8e3d9c7a1512849c5f51f453a5e1938a570c1602742f88e96813b295c95b832702c6412c18d926f09f21444287834d002e007c0168433013a424a52bc32702c6295c8254fc78fba0454584c5f1064e2c243058e9782c642da584c163064e1ea4946904a94af14443d4488580ae3f1a3eec327259a1f7208ac87f045a045495344b794ae2cec0e7d04b0a024c2208ac87f022a4d0c59a89991402073c0f082b5096e29420e7c1cf268621fc44292ac839f4d0c43f8ac5256e28044cc8885022a0c9c0b1932106360c7c74b926f14a20d3c3ba8017039e13fc584809d264e4b3a9a1c4fb02294ab619387dd82c60c7c74b926f0eea0c9c0b1831f039e0c6c1a3904b0a1e06a496747378fba1f8419381a901960d149568736a68316e42d3533f87ce106a999c163064e179c15a904b09f21fd428785111d4a030405a933303694cb635886d88f8b14ec90b411590fe2c7408a87c5149221c60b192288f8b2ca4296832702c61f1418e821b2096140439b47c590da21c41a3834509fa2c040d4912501951cde2dc93090e6e169a08ac87f163a27e455f886d13220c9c0b184fd16024c8452482b5256e1f1418d831f022a0d3c04e9043264f10bc27c532183c24bfc99352a7965e13ec591523d8bd2170a71ec7271c79395672a861482ef098c0bb50e98c1e395672a90ca90ff4c8499693210bda190443f90e9045a48f458b911702c613e422684c0a47b43a4116887f264248f45258b2d13f617f42dc82af20963e14280891f0c6e041c95350e5a1ca1d028f5c3370b7247aa43fd32110fe4cb691e85ed064e058c301904b1f0a144427c90b7057a04d4996533d85264cd6037821890ff4c8491e90e9266a27fc4cb816303520c9c52782af03c221ec43f904b224a144406582c1068a1afc18e86b504364b9299dc5b926730a6499bcc0321954ade1938029256d4cd687485ed064e058c30187f5209642dc280850f0a2213e415682b5057a457421393210c82445c7c28135265a06a422880cb02f20d14082831d0436407c39c87330d7a1dbc161930913614cce99783910866135400c814125e94cbe0b183270862045495a50e9845a4c84874932f247a3e142f686410c060c9c0b1904b216e445c28884f9057a04d4996844d09824cc627d8b20a65f08b42f693210c8243a47c28603247a0c9c0b187f5209642dc88b85010a1e144427c82ad057a45742138135265a06a422880cb02f20d14082831d04364cbc16187d50d7d47d615791f4a1d34c847c28603247a19042f6832702c61fd482591170a02143c28884f9216e457421382ad057a04d499681a9089a114406584c102f2) (q (ReplayFast.packedGroup 6 0xd6419b82ff1bcd20c630188308c2737cc2f986130eaa393c3e68607106e455441548378c161f342f986130eaa393c2f3883720120cd452b87e2906f4104309482382c61fde193831a8f1b04843c647f385660b3a3e9c1571e391f363f987cd0c06000442586c709fa215a3e6c7f30c0e000401087cd108a1b1c27e88508f9b181c3f987cd098200843e980010fee13f441b47f7873200841e0812110811f4e30584c3020a13041cc83bb0fa60abc6ef922e8fa704843fb47cd8fa613041cc87bf077604843e647f380021fcc27d81a50f0d1fce00087f320f6140430385f309d2184c3aa8e4f09f6455443147f38c06000427d886c8f9313ec0004789a11a18422e9d1ed256e3a721bdc06700ca17a42f282ee83eb1c8c0f8885302ef4c940e9821b04ad00061bd800118a90166295876b0eda1dbc39187250caa472a000c00103ea21dc2fb86110eaa393c3ae86550e5a1d5c0f88ec5004220f4033806522aa16ec8c98187065e4b9c02c833b0fe60ba417a87c90f123c947908107020a077442d906b10e5016602c887b0b7617dc87f85330b4e4a4494984710ada06f40bb41f580d2019c0fa91e482ef03640bb41f58bea008441e806700d216242c9887300c614a472b887b0b724a4c109820d184d000641182990002019c0348589004220f42ca8881252616e443d400190460a6405880c1055221dc9d58d7d03ea4574440859f0bee0fbc308875d0eaa195472793ad00d2019403191550b76464c6eb8d171872174c0c18475027a00026bec87710460a6405880c10552019c2dd8d7ca75b0a640348dd10ad2173a9d5c06900ce37946ea85691af54ea61dd90ea800b11a400253a7814a403a8ccc5b12331419e2d69066a16b103485a538d8b5e4e3277bc05d1ded3fd60708ff48013017400447d98c021f629d2c3ff007201c2771c0851dc54e8e8de8f24a7430a7c14e80ca9d373a6c98d539f80aa0f2a9cec0eb1e2d4e6e13e90a49d333a649b151dfa3be2b8c2728b1a99cf339c62081391a394e6612f825d053a08c28d9c09b23654e5e026807ca72b0cd48a853938116024423051a9826213549b384d281b704c4177401b864e023404780b901763f7400d40a781b6029a41fc0bb23511e2e3c584e509d21e123c5c78b09d620fa9c8c60b09a94e3e2f485e505d915fe2bf85eaa5c70cd4463501189e613e4808819501954ae695c84fb09fe2b5296ad2d525c5045e86b811725754e3629c81e30abd478e8f18230a71705840878178a7131fd4742802e82bf00bc0af92bea70f06343d44ec983ce06fc76451db866a476c7905385843a08f29c1c16d2703141427a537d85624df29b0c1d926c14dfe046808f063d389619a93609b4b0cd49584ca99c4a382a64fcc9f1b4a32a411d8d46a6df02449b74943866e0cd44a1537d866a0c3a9bdc96709f625a29bcc4fb26ef13f45554e259c4a18d47134e8d85d63a341835375a62a44529b9c16109e94dc602b855c9fa700fc7e94191832203fc09a501d805240729b7c38d005d4db626d88dea6d70a04118534da69a25029adc5a304414b5696a84e526b54da61428204a6cf121c1f6536585e60bfa9b1c33506c14d869588d2f1e41380670086351c093a160b08e8526bf4c0427c4e8589e613d421981611d094d760ae84f4a6b728b451784db146d49ce9398638a59b182498a85ea94534b345145359866a283a8a4c03500e130b60ec91b0982330b460891491a754d5e0ec8214a6ab07647905353957e0cd45455351833613421abc0b501660d5a9a7c2d709a94d364e2821d14194d2e4bb84db12e94c5615b9314a4db019c060926ca68f25fc4cc84d9132130b69a38c2ca62b0ae401752eb850e081256fd2eb11fa13a456f52eb89c6136c47f52d389f205bc2614a2994d20cec5144b1da5d64b4c98a8b1ca693058427c53478426083460d5345988637049a1c2111b194cce87d932f8c160ae42f55327805e044c261532193f246c45454ec98c163b2298ec0a508bd4b8e9718a48a5af4b5c5548abf09b22b1296bd2d709be136c5504c2d9ae6452461642bf857e3dda000c0d700c2000298dc05502394b3e530833b143d4b3619b833514354b2e0ae84f8a56f1b143b6529d81fa17aa940c0b7018e06d2868d0d106a93abe75791eca2a70a648a94d31861634c2937c335232549b603280bf06ae0ba2924c58d0e85489619a8e529f9f0cc47e7520993520cec4dc4fd9868a3f628e8c32d01360a7c12d5177a4fe272a7fbc1e121b5073e15a832702c60c7c9378ff70452073a8a6c5f524d5438e3b587232215438645d84eb13b142ee2fa90958972425a82dd05b09be138c451505b92ea13ac452491b9236137c271890492372b8c275891aa0a311243194ff7833e02727e3c6070b0d2f465e882c09e9b13547f484ce96130f0c0b18b088eb3416c88546db8eb21b6a765c5a11c0516ae10d85aa9d2f05a426145ab884e16aa72fc0b501660d62584c7f5263a13e2492c30705dd225e29685a490ff18242c3486b8b72423c75f48678b72173a430c399024121760d689d28fbb02743d6c50520951e960d6809c8f471c8c8e8449d8bfa0cdc24e4793834e0bf239bc1a718b912de2dc84a583b64ce224ec5b9052a45421a7c3371f0647b2116c60104590d361a6834f039d08b631f8eca839f0c9c966809d02c6) (ReplayFast.packedGroup 6 0xf9426a43a7874e193408685ef0bbe17b488f84d496db035c06a8bb4874f2d9c0a983a7021a04dc2f68b5f17062ee401a80f101aa2db2326cb670346054c5bf864d16bd13be31780e921ae13ba326c03516ce04342f693e103460e9c09b8b8301e219345f180d716db01c432d868527a204945e682cb06d60bfa326c5df09a6135424391d689df177c2f185ed21520de47bc9364874f04349f08b670bbe0fbc26a84d3090e068c0a98d0116be100c8eb8be286a303c409241a38bde17b42d08bc6821b2d9c097835116ce05240a38b4f006a2f1c9f0813703464f3c68083a71786035c0868f5a874f2d9c0a48147178e2d3c68093cf0346062c9f085ef0bc2177c2f693cb01924f9408680cf01aa2db45d5827d1ef644c4258410d96ce05240a38b4f006a04dc33e8071001a03cc32e8661170a193476e86e502d60e9c08684ef16da49fc3a753e58bde17b45df84130b4134062f785ed1a014f3e5b381a30292051c5a78035178e4f8409b85ef0bda12f46808f5b978e3d6c5e180d700e2196c3758bc70bde17b49e785a0a7c711a41ee4f5b977e4f2c2098f5aa79f4f3c5e0846907ba159c2cd53e1834e2d9a787c5f91e1d4f7e4fd81db12714f760ee81d913254eb62ed82c0a64317bc2f6859aa4ef10342d0524da4ee01c25bfc5ef0bda16825b3d3dd16fe138c274813f249a2d9c99080e300fe3eec2f681ad27c20c1c5e38b6d083210445e1851f17814c862f785f1162e07744f84b6781c601fc5b393aca49b4f745bf84e309d204fc2f785ed0be22d3c1838303035a2c5c4f893c310e22a0a88fc3e70b352dfe09f813b020a17bc2f685f1249a447c58e89f9164607745bf81a926424f7c1bc93ad16a62d1c0f4805703da00b40e090fd07a14eb6774909b009a2e3a990c5f10bda27e42f78b2303ba18bc5b38b4f168e0dac1bc8b51264205ac1248b45275a2d2a990c5ef0be217b44fc8b2303ba2d1c0f4862f0c5a05e412d81570436058c9904b679f76426c5b38b97083210445c9851f17212dfe2f6830716fe43dc5a7524d8bde17b42f881ad27c20c1c25e8b4f13f22c8c84d924ca7c317b40d68307178e2efc5a781ab05414f7e5e38bbf169e06a415053dda7ba17b42f884bb12394f762f893dd097622ea9eecd6b0bde17c425d891681c3112c070847909594f6e313850b01954f265e9805727914f6628984aea7af1bac37153d5889e0f4280cc0d30ff610ec80c53d396be10245a953d18306316a9e7cbc708122efa9e6c0d727494f2e7c7937f0bbe214406553c98bde17c47c4511f8bda13740838a009f1f177c0c78f8e8a17142c88f53c7918a078449343518bc618bc1a8537f8bbe45821a8d37f06a124a6494810714154f16158821d06253f1e7e391e507ce1682994d3290e694f0e0ee90d090f317fc43c50918a6616dc84853c19e624d5a98fd31f270905de1458176a73717c472e512d83b6432a16fc5eb0b1e072c16f4d7b844e3a4a16fc28505be080a6b5c1dd24f135962d7855e9a8712442ea4c2589164e6a3f9d12d0a95195e19d85f90fe6195c1aa47f383ee1fca60ccd43184a30626a1cd430422083c6ab4d439a86084c6bd4d639ad635942368d629ad711a423b8d6a9baf11a42368dd6803f00b4012801f002e0c9c96853bf837e406a9dec60b025e13529ddc5f10c6544ce1c2842b22660e92053c047014d4ee64ae81dd125d4ede261805509814ed619d82b306194ece2fc86109e2b122c78a53b18b5a15929cec08f05064e721cbc431072d2896533833b14494ebe1418230a75b086c0ab830b063a2a2a9d5cd5d1b8208346c6530181d6149a95fc1d903b6281a3c4c7890ba924b649689b303b2253a496c1dd03b624b2446c88d0f6207843f052b79d06406a93bc6610dca13b2911c38908de0f628e9c03300e1472e23c92a8a2fb109c279430f85660c3a8b2c087010a324a660c46d08ee330215fc02d00560afa374c6e90cd9453e02581ed03ce16bc2ae50f781c6062c0da508d8a6a16442af5047838e09fc10150418f9e012c7ecc0b51dd13e6e024811c8887110c1214f839f06464a785c27d1ede39a274ec38d260137ce02e805f05a5377e283922309e535f619184f509f2120c1c68fd9257d345e2eb927698ab015c7cd81ee872b13d427c839526011a4634888a709b62292389c99113321374457469189d2138c4c445038a06056c3488712987316e48be930914a1309e2dc87a3219521ce2dd885310e61c8c197874321ed295e248839d11031734879854290f72a3419d8a4a90ef1cb43b74873a3263c2c42947038b7217d429983551ca6465494987570eba061c147829b03e21cb432a904721fe15ac948847100c20e2433c8703087210a20bbc52d0e4e1ccc0bb854490db474c2d2486380ae4dba382c44b0e09216e31f861c90af15a46fb48078bfa201c75c48519f1611ec26748458b620a8a420c6ad0e0120f60e58206906f15e47f7481d830a316a408c47522751fee237838907ad19f601a867c86cf0dc41b386328253061409447ef9b120b346f347cd83ba45923c0c3bb0b5e43aa309c6030002184c3fd84e909b61f343f7881d1d621e023f7c0010c261fec27484db0c1641ec28091530fde3ac43bc47fb8f9a20c42f3907b0a02182c52b87fb102240248a793628c271f34309883122ba030405f860b0ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x31cc1438575223522461c58890906f420463c458981da1622355c47b1905040e081857e800701c400181f88b073ff463c457f8afa160c2f5436b8af615fa190d13d0eea0c8216dc18706d60b6c63d467380d20fbc28c8127030a06040c38c6d18de31ec04686ab274a198c3868673090242a463b83e7106d1aae09b86aa906f12042e58fcd1915133602d851908d6049c05643e596c6502c6438c851916071c63a826f010e11b4093802d002e0f941f68837082231f45f6805b03961334636908b030a3b649d24f9388da12346408d4d0ce6168c1c293fe87cb322c05b83e51f2601ec5f64f9388062bca7b5c59b19113d1615b92708d3b31ec0c38c8701d21a7278bc05f18ea021c63d865b0cbe1bec8588c8718f21a7663d818318da002c0a483790a0a06d2339c127091a32046a684670931162613e8f1686d3162463983691d0231da2c4c039070611dc1f9856707b21bd43318efd00c23d1463b80d5042601c4638908b1eae0b7463d904706d6508c63a43698ace0f542da875317da03b40058b6318e61624139820f18f231c47fe8e6b214e0de41288245049a31ec0648c751cce06f40da84b10292104c6368c7d059a07e434e92ec825304a40c38c7b06d23f82094c3f9024e11dc030826f010e3e4c33c8e870dea3dac339856918e6366c165942b18da4fcc0944673810e09bc23b8061024e19ca7b5c061024e19e437a8f6a9cfb09bc9ad488f8ace223c63982791b360aa4152832927ee16bc2cd82f718f1223e2b38569111e322a093c0d7024d03161f88e7c8017049c0058c73018a0844a0c8c76846307341184f5f888e12b20bdc0d5024f1d4c5f640f78af20812005c75317da50c40bd80c517da002c8598205217e08246388f5f18ea0b2c10994211916021c1378c7718da049c7f88c83282a035c0c480f71ded002e005818b18d9002e6448575191615e463f847717da002c5f680b3018a080c0df8c71042631dc154812797da31e4109837918ed002e63f8c8b0ace05ec16581270d1a1bd41ee83df00da002c0068ef704ea09bc8e58c7a832f065c9a84f5f9ebe3222a19c68d0dea0f72a18c18b211550be12282a4a397472c63a4f6b8ace3daaa16c183284550ae13c90bd04125084638541788ce0e14215513b87120f623a9cc89282e31fc3a98c8b227650aaa0bc411282d50ae63c908118ed505e07194168d1707e4345876885cb31b41728c7aa82b2d8c234846b18fe502c6435013830a06046368c6f202650545f65429809a45faa13c4110af240bc1f6542580c603940655423810e09b47805421841e31e416e8c72a82b084c63b54138b9631da1b4c36918f144ee89d8c7318f23e441068c70a2771d4c64582870aea081400b94128ea716d43a98c6d227631dca0a9420a27750548058c7d08ee321489d86f30c9e3a54638942304f25062a11cc7304e615a40dc81f918f20b341bc8fe118f55086071807f0832507e2e58c828ea7038c0a387531906507620c807e8ea7322c071818b198231dc78c80130ea6506e06494199e763de61bc8c788ea7018c7bc8f7d18e61d4c63a541780fe50560a98c78a82739d463c541187ee3212a07c47707b9472e82382d918f13bee20593e69d0308341088c8918e22fb42e58efb1905317622391ca8d571aac63c47379dfa0f721b5cfb1029203fc39b8c6f18ee06040bf8c8718f60dac62e8f6320ee33062e58c8a8e6f0644637817f18f603a439b90008ea73224a0783ef201631f4208841918fe33042b483831d021d4aa07c0e5281e01fa3a9c75305963e1aa07c14b18f14bb62b4838308ee0f7a832d0651e4522462048890963b4ac4697929895bf2b7c62883f91c412b7e1f883f518c1245658e8adf25da13ac2728914a81b138c2748b16a35746ac5654a25944a288c19d8a64944b0cdc19a8a169433289419b83351431254e4a189450676254aa05c4c703951c4e510833b14c51a463488712a0db4c548365409826644226a6cd4d19f210f46414d4d888210dc6404d47966a13745944d459a9a35141338d469a9b098c1368d4ca80f2d4c9ea8b5680ef01dc9fed3fd178950162f78f98a80700641f653cb810e4f2aa00c05707a11fc606787f0a7ab01442f785f127a94ffe38486fd08554f561c693d4a7fb04345bb53fb821a2f9a9fccb5b021a2d029fbd0bf217a09729fac38d079d0026770800927e700341eb53f19aba36341078c42a5c74b8c46453ef936225340f08a4aa7db0cd419b8a14a7d71fd406553e9897a0fcc47e5359866e4d629f3c04d00f54f96072807e993f0cd464f53e18b5a0f049c953cf8116023c314862b04b94f2e1368ef6a79316c472e4e9985623a629bfc5ef0b5e3a3a3ffc5ad0ffe0edc9c94e93811e023415a8e92993f022c0478c9ea6cb023c0469214a4cf023c046832506394856191831ca0af16b482b51b58b5a15728cfd10b212e1cac2ec919ea32f097412f91b51ef9447e933910aa113118c22f8399084e422286bc5150a3612ca7bdc32502be089c9684f5b875e10c48074b098be2058c5848367063534062d783c7232d2f3629c81e320cd2e161e0917b242a4e9a5b3c3351e510e9e5af83a717c519361fc83ff27922f721d3c3f917b904369bf8b67020a177c086864d074e05545e384ef882213521d3c64d021a04142ef83a71f1e13541f284ee9707) (ReplayFast.packedGroup 6 0x35262dc85bb1679339e2d6843107621182664c60709a933060a9807e996b14cc2df856c995b14449ae46ad85261ab23d1c5b90f46442a651d0e50b99322e2dd82da8ce3021c3384c8981d206d2643c4d501f23d32642c5ed25050b1615882c4990748d44294c818b9e1c2c3a64c7f83ba436a63ec2ed05de0a147e1470b85323dfa328c5550b3906662958650828b130c2608055079a00ac1c7838b099e13540cc8145026a1c2c8604c7b9d660b3a63cc1cb25d531de2dd90d698eb13f44c04583825e3b442c193151d911ba601f83a30dd2025a639c1e118e31c8c76293ad0a8931be280851c98db0be48624c59951613ec5494bd185622f42180c6430c7e0c02601c3b727612ffe02a91fb079d2fd64eb83a113b12fb6321911696c716e4992488f8dda19741eb80ab00e12206079867c885311c4214483780a63cca412c21d258d1d4e2d38ea706190dd62c785b506e9151e0ee854705911cde26484f28e03012c03e46ad8b76300c6e746aba09a158234ec7231d8a443c2a246999b4635bc1078c6a8d2f184414c8f488ce7181431146518742150a309c5350b2620922a3d0d90a8d160e029804b02a9119694785ce87cb0c9c18c43df9332124c4c343938122120c85140f781ee32d4651823519590dce314863107010da66738369199204fc5ff4369827a04ec5fa42e595be0ffc62c42db8a562202137c5af0ac5088e1cc8427274d07f610e93b4838f16c498e417b8c264582094c46b030e1bea093d2e3066e0cec46c40f781ee36a411c8d5681ef08ec11b8d48801303dc63b800920ee00242e5900d191503de0748008801711e42c14009824e0024639875304222fb2004c12700160a1c645941f00160a1c64581270ea62fb407b821318e2322463c840d082631fc6428c7d06d2002207bcc89024e2d8c07b8c7f0af2115c1c981291aea44546cb8c7882531d4c5f6821318e103de3a98bed01ee002c1438c8b024e084c638800918f103de00582871916049c0fe875317da084c6388c79206631f41b48c848017019c093817b0ea62fb402d800b01ee320c77c8c81011204a463f846f0712084c41b8c7118f2322c8598f570f9e0b74134856718f631b40c18650825303dc6418067001611ec0658027191215e4206845681ef322409380f70aea330207bc0f718fe049c145800b282608140e3911a81ef15e407b85790016122488d412798ee32241ef826f1906049c63982790af20f92093c26f190631dc1ef806900160b6c093846d08ce322c640827d0122032a093c2db18ee0f7c034800b024e322c13e93ea824f31dc094837318ea09ac1378c83024e1d4c5f6805b08ca021c7808699183e0b6c1ef80690016088c6408091019609ec63d82cd18da1324355422398ee04a41b98c7504d609bc64181270ea62fb402d8465010e3c0434c8c1f0cee1ab40de82e50b4609ec111833b18f5119663c8c771fb61a7216dc37318ea06f4135875317da31e41378c83024e31dc1ef805b0192119424384810912321c6408c8b05ca0b6c0c28c6c85cb021c33b86ad05c90dce3a98bed041e3a02137cc77001632241ef847b06e631cc13780691efa31d40de840d096220dc64590b502520aa4151884504f608cc63d86730d2e3c1c73e821f190231bc64584f10d5718d4643467385461d4c5f6820f183e31c4165824d18f247cc17f437384f215e488d426f99120f7c23d840d16c619cc41b8c8b001601a47be8c7504de42d421a8129037a0a9413d837318f611242298c8118fa11cc2d1838508561bfc38086990d5a307c19d822287bf3de41ef4673895a3ea425843df87be1aaa2c1c4131ebd0f7e63f8673106e322c23b8c89283604a43a98bed00162d8c1078583054631c463c8c7b04a2093473384b1036a104c0a48c8518fa31b41c182cd03060f7c74490ac8d573cdc639467398fe320c234875317da0fe4093941b0252016c7bc867318ea0aa463c827b18f61a7439b94228ce7002c8a58f7c899b411c76a825c86e72d8c1b98c78825304a4639856719123de47b98c8b0ad231fc26690290ce6320c85a8e65201e0a8a339cf79228632247bc8f73191604a4639856918fe159c266902919021d4c5f68c750ce631f47f780c9055119ce2d1848d08e600e41ff8d4d226615042ce44cd87de04a46398c891ef23dcc6458273001601a42068409190631f43398f7d0d5631d4643808709991aae00580691efa31d43a98bed0072320c093812918e611b435580910196132413d908b1e2e01c2355cc8308da049c3a98bed001632046a68f93070a168c289842b0dfe06d432f8137274919ce2438481190e320404484cd881231f4642875317da19cc26641298ace09e485e90bf1b3604a46418ff1054a0ca412e85af1d823daa094c567191242fc63a800b0b82322c13c911b0d5631fc3a98bed0252223c64346ab84f20f943554fc383960812773c04d1dd13b6603d902f28053a0663b8c7104ee50ba172c2a5046639f2131c46907e23f0a0e3c28b19161214640848b190e50441c4808900c2049c23281bf038e31c463a82631dce404c0c2818705c90f967408489191203de1f280f69d0303a4005911a801311dc134817b1db231d40438e81190a0fec7ab8d7518f60b74636908b0306002276cd0bf1d033a046394837991220dc63b847f00161d4c0758bed0422)) (q (ReplayFast.packedGroup 6 0x122e1db843286d7012c85e840b1e323322092cd21029637da02ecf530816398c1f781bf024a411c76a820320823b5c6ba8287026e01747c88df680bb159c02e836b08d21da41ee8efd0916337467186d519d9122e9e88f911bd10dae67e8e131c864f4423b9432824b3d4c2058e6307de012ca0281bf00c60b2c0928cfd1c7e38bc09d835103da1a341d6855b076e1bd43fd8e3b012238641b58c0d1d860812092c2cb08160fbc0df804b00c6122c2e290bf040a4da497580bb016a0324774813703da0eb41db90fb086603bc0928e371baa36cc706846d01b21a260c193ca824b0494234805d0d1a1a2437a87fb1b6a376470786d581b250b2245c3ef0ace122c36a87698d1a1bd49f146d58e2a15ec1658f53009650140df80630ed2426c09b81ed06a2428c667448b8e2a15ec100856705963d4c20583ef009650140df80631c6633dc09d81ed0ab6401c8518d350daa05f4777868d0dea38a4233848a8dab024470c9080891703c4719813b00c61b5471a848b1e2a063c7b38f9901a6330a36ac13b0da9428e1d6808d2599401e1d6808f25991b5628c86d49f334f8c6d98e0d1c52119c9e547158c123d4c205804b181a3e642c287150b6214ec8034f99a1463e62856c04b03d93e660258f98a147303420590ea8297052c16e9040a12318443ab81f11d9208d42d3508f8bee4242135c04f03d908860de826b0441422e8ee839109e5420610285dd04050dae1b592ea9eff164c6064ed98822509c2bc802d1db202d41024e4b811e392a7b8c0851ee1394621b85a49c9b393472891ec9cf73dfc73d507789be136c4bb4f319e620862836c1d31e4141660ee8bd09e53055c79450558a5631fa26cc4d920aa4c444f844d9916e22f426c88baa0ab139c26e89d88d930cc4364500f8bf23c9a7f6c4c1277a41641c593669fc3130c9de8111071613027e1c59323213efe19a8f929f5314d4137450d8a1a50227c9c3611e6b3cd41aa4f7fa6ce30da7bcd38d25b13bb605d93151dd93dae02b85591f7d3bb63058eed20d93d7e073941c996b32d426149a7866e0cd44d34ed389fa248275ece4f21553a9e1588e8583ba458a740c2b122c5399653b84db14f138662f482b925b1385e19a8f82900f140408f88068fa704b461b42718d961f4c9c0426d84e209b46b84ddf8a6a167a6e6c5e709a9368e2828ddf1b4532d60b493809917179c2f1823082330cec75c4111822204640174c778bf632d2637c5f1242d315e0c78fec803700a400d4c4b865646ca56fc5ad20a928362379178941310dca0b467385f219ca062c4690189281606791d293ff051c87b470588f21c124fbc4851ec9207609d881c8027009c00949ed8c7e469a4f0c08322c9274e89885a082bf0c9c0af49c386524e6200dc0151d09004e009801a8dab1b5462d49b5880e12aa49fc0531d7907be029802f20c207bc461c3b309810dbe23c8f5e86cb0d941b7485d850640aa172c2e515be0fec1fb83f3189d0b96172885d08020ff462b485d9c2e100c62542e585ca38623a5c63f0a4d1c7608d811317dd116e2d684a1076e116a37cc2850411147642e89ff1b9a3dac42e851d0df219142f88a0d13fe274c27486150ebe1b7c27e8f4726c627b449f8e7713851c6e145848d0ba9188e0a28ecc8a3b21744ff84fb13ee13f44f686c713c2230c50484950c461be44e9871d0a3a140431a8e6520963f841a98de68a3b21744ff84fb13ee13f44f686c713c21be44e984950c461474753871a8e3b21744ff86f913a613f44f6834f0b9a26d43a58e650e3a31ba461c85d13fe125437c89d30b7617ec2598ca30a020cd474047db9cee02723ebc3c124e90b3e36282ce8c47180c2f6885d13fe1f5c3ed8f7918ee230c26e89f70d8e130c26089ed20720e641de8493140a322c50483e70b2a1354643862301f20b5c92d4c779ef221744ff8ed31b9e28242fd8c769ef321744ff89e109ce3dae7e188c29da71be44e982f91fc1399642e89ff0fae1f6c27d89f70be213cc9b983c308623b4a700c5410b351be642e89ff0df2403c4f08e011efe27da700c6f910ba27fc26d84dd1f511be670086f9141a41dc42e89ff0fae1f6c7c98ebf0eae1b2c73289c309e64dcc27a843102ae3c744da84fb13ee17c41e18ed3a62a4ab2732cf932095380673286f9141a28247c985c11c023b4a732c37d0df228345049077065617042dd92e7127e16c431985ef0b362faa37cd07710ba27fc7b586f91ef227da37cc85d13fe278424a8f85118641dc19584c107320f0450286f91cca203283bc9ed10ba13f44ff502f840a42f429c855ea02707049d7500f90ba27fc27284e71f533ea45064ffd8b76328a7f0c35d1f860bf2121c6b5048507e613981f89fb716d48ca4fcd877a13127e1c85d13fe13ec75889f69eeb14d48a28f750b093e4e42e89ff1ef227dc7c989e1092a13f44f68eb10786230c03e84e700de39c46304fa99f0a230a7c9c85d13fe3dfe36392c483a307fc0e84f7990ba13ec4ff4f6b8d8e37327a4c5bb09653cde2fd8f338b7601648aa485d8a0a217278bc5b127353b26847861090bb217431f8a0d0bea190c4e982990c223dfc3af485d90ba4884759c2991f013a9e32a90529d03412c4e14e778b624112732c5b1127d38ae295887885cb0b947154dcf8b2a39da6d4c59122dd368e98084ad0a4d) (ReplayFast.packedGroup 6 0x134a776ceab138d3bae268876107d240a21a7c4e3069d196632c8af1146e278c53a87bf0d7245d23dfc33b1c9e3c4475c85011dda0c3a32cc7bf0cb23bac19d83551df2468a77fc4fd145d196651889dd06763bfc32c47bf8f7e29ba786ca6d09fa29aa77fc1572346140427a4deb83a637aa77cc7570a021b2c777cf1d1ddb055c27a4eeba78626aa76bc1a5120105de2dc81769dab28b427188ca9d874d6450e93590676297a117c1cd045d0c8619082f29bf317c472d4ded8e421c649924deb8732426265dca9d09262a8265cc2b125dd32de65d8cb9087610dc65b4cb99bd6110465c4cbb997637e421e8dec8e371c6c8bd4eb5a456074c7254e9189fa2b5a72ac21d0b6e4b1c8f790829ca307343cb4e4ba3e20082721c9db09fa275a71dce550a391e5e1968796991b16845f340018002323271bc0011c951c5600087148afb00042be4c998002326271ac0011fc124fe000893e822300040884e3380023bb2717c0011ef1160e00085828e3b000438e41ef800207ba355c0010d550e4e000839297df00045f74e2980024ab270cc0011df1218e00088628b1300042c44e1380024f6a707c0011ef5383600092cc961300045844de9800241326ecc00127d5375600091be9b9b00049ce4db580024b426d9c001274135f60008d7c90a300044284c25800230926bac0012711057e000815e9a6b00048084d2780024dba691c00126e934860009326822b000408a4d1f80024c5224dc0010935347600092b49a2b000482b4d11800248325f8c00117e1343e00090fa99ef00048824ced80023df2672c0012149338e0009042999f00048544cc380023d9a43fc001207d212e0008f8a85130004144484980023e32065c0010195127e000849e805f0004017482b83e21cba076d10b21960e640e980ec8ff30e8447d47ef9cee1f723f5ccb10b991f9e27d8aa08fc70d7c3e4c21b051643f23dfcd6b13751ece2d892048f2f16c4052825c82ef19540bb85ce81db45ec9d3802101da484a3c8c3270f1b058c18e42db87420b6a3c3c32720e11e0e7a39313210519ae16c9046843f00f411c81bb012a19ac10f477981d2450a385c1ff10fd171e75a860e86d30e0c1d14359855e0414793434f820e455a174c20d169105ee2d88432823b07dc3254001800205ea061c2930f1100060d68000818316dc84140bf864e45a2058c32f104501a6282910680cf1c2c3af40658bee0192000c5c7000101962db8ec880c70abc8074021865a02942d8825e803b0cb42d791f2800345740004011815201c2000c2ff004202c4031800100221e5c3c384c1231640e41cc878d0f2100460d3817a8003018c058882b00020414033806519861e5c83d850123460cbc19b82e90ef1000605880630002030c3cb4001a0f614040348065186e12d427d8001034e01a4033801d002204746728cd5199e1e442b4919480c70d3c06080bf00ce01941b482cb06b2018c1bdc7ef1a39018e06080bf06d20b2c1ac80631056019c3c1813d18760b3460d4369817e0194031836902d205d4082882b00d20dec3d98e990fc637343d4437b86f64964936434f826e0194031834e8f07019419b8d18804300842e3c06500d24e42061c1a70f91008601087eb1056019403180c30f060da408287bf1d563b1436c90f8869f456c1b440c380421fac032806302aa0414058884b0bf23c343df40b181620dec928926c8163030c058882b00420d3c2dc88488187489c058c7490b2a030406185c701620aa467187f90b761f9c6e14ce39056030405f835901620aa419b82991b7120c62db85cc905701a4032907b186e14048b0882b106133761098c229057333c8f0882a999f01a40338fdb23c9333602a90248b1717a42f3858b05f648f2661c06300ca0552655ce510b9932662f792a3237d32362f8929d127d303629c81bf0abd282684388968f9f012403d4769a7ba4f7a38ac08d23191bbe313852680bb012c02e80e300f51b5627f8adc8d1b020c0448c988d1350cc091412b81e21a22092c3250631047e21a843280bb06fc0958d75040a02d49b48125023e01749c88f130ddd15ee2d18a0888cf119c21d84991e7202621b5c08701060224655414b87061a32095c1bf00963bac2bd412580ba06fc092814b0daa0dac0df804b00c635d4102812b03da02ec826914e8dab052c36a8d75037e4da402e86ef9f224e3c8a746d5829615ea346c06108ee3bfa2bec1110989052e0a58d75024a04bc0a581bf25d6171420c8f911a3634442e58d1e8297012c0a5457b80ba06fc1b5c04b03da14d48a7414b837e3baa092c04b1dd202d4859805d037e04942ba857b229d04960a58ed90249052e820804b1dd202d485981bf1efe07b2092c04b1dd202d4859805d037e15f48a7405d882e398c02e81251a4e398c0a58dfc824b012c0df81ed0daa0a1c3e781bf25d615ec025940500c604940479332824b06fc36a92eb0ace0dac34683ef08163d4c02e812508d21bbc0458715199a348c68a8d0f191a44ec06c803b046e3a443764715809602bc7748287025e1f3a377c6d5050e1f3c0df804b280a018c87d92eb0af64cba36ac04b280a06fc03186d50e2a081405d81ed0aa64cca36ac1bf1aea102c02581ed0aa6170a346c1bf00961bbc3468203019207b4245c38d09151a361c681bf00961c5410280c903da))) (q (q (ReplayFast.packedGroup 6 0x2b2428e85c783ba48aa2d5c5ab0b8e1f9446445c78b8e16ac03387e895f31b7c7a347e98fd226a44a281d90c2a47043ae8105020e1a9450f906b267a28723f4c7e90c2a1d5c3af87230dbe24b48658f47129d1fa64d490b714451f9614c886a8b8f171c033c0670c29171e2d585c7144618543aa8e4f0eba19543ab8ec50fd21f944d485f5234a16e443592a504ce061c2e6829b08d619dc36983411e4a3c841a7810503a645d450f45c7a16e26a22d5d19b15f217e430787571d8a16ac4509285116916ae57c85f90c1e1d743968d3311ea16ac32a860d060a16e443585cd05161234701859311d6171c4768021231715648bd4cf58bf248ac329820d25c12be68cd8af90bf2183c3aa8e4f234a4a9419d8501209626e257ccaf919ea17e430787571d8a47d48d287ad259d2be667a920f231616ac8e582a30c1a0c1457c51cb8c1a17e4307875d0caa1cb43528305053234cc98585cf0b6a47dc91084fb13b601bc10b91cb043148864f8849513b147de24691f721e227f424989eaa317483c67a85f90c1e1d5c762918b1395483e2fc860f0ebe1b7c8b58cf50bf2183c3ab8ec5241e462c9428966a41f17e430787571d8a47d49158ab709fa074c555920d80421de43cb514b8b26452a67ace4d19e946fe2488e4299eb183418285ab19ea46fc9748930a37f17e4307875d0e5a34cc4e88781138e01bc9064f679ece1d5a8bad06b0c1a0c1419685af098a4e5c435828b1822411c12b440580de12442024ecb8b3e380a2d5d19b0bf2183c3ae872d0b5634cc56391750c1a0c148988eca8b5717e430787570e46442c1cc90cb03a614b40f88ec5237e16ac0ee89c909fe13044e551ff84ba47fc12f5175a2ea2ae2906c4c3222631028f7d06f20ce474e08d81131bd1472e107820d18824f946df51c383ee2742899d17b1a4e071a1dec8290eaa393c3ab81f122660eac1de8ac71a3a4a7a8dfd1bf12d64a144e751bfa19646ce0ee81db12611c6e38d80208ec332b480285051f821d828d4c4fb27dd469e57f84fd1635468e24a8982a31b259c55d882514c1462e27d89cd23ea23c28bec2b3137145e627d8aaca2eb17e430787571d8a23cc8fa89cea2df2ae44b3922d139545a61fa8c42a23f26bc521927f129543a6874852d223e45960e983990b551f2684787c900c921460648850a20f1fd48834e7b8a6a39ea171c5e705c519361f7864c9a2b42c468a50f18b264bda385c59321e114f629e870aa2c303946604c5781d6315a00dc02b003542c629b90b08d1b02143464d7d8fea35f23b9c02b0ee5188e301862290a302f442845038302140a817c279205d220609f88808cfb04fc33e5077a0ee4d1a707d2671c1d36d695e8db48b571e5c2d593a6a2bb0cc44af4e498922392283bd34b20ee13944c4515ba2b6138c26f88eaa2b723bc2758a9ea21f16b42af4d2ba00a0e44887417786aa05dc3ae4909873e0e744844139827234aa8abc7f51c513aee52184fb1495264e75d89929e2700ac1f48f4c944b0cd48d2453b944a3c4a1f1ca47135e252c9e28a12872f14ec1f183a9072d39362dc8e4ca21f141488740df849e037a520ca4109b613a4467514f9362136c4d74f1ba5ee43c41438f1aa2970f9c9c6853525fa43c268ccd19027a30ea2c5c5e30b15451656084fb1571426684c8de8948323442718a40a0f72bec83d8b02a2872aec27188f493eb48dc4fa513b949a136c522491fa81a247a899ceb12263181c1f38c87098544169869306947744144644a39947228ec27f8a40a23b293c27d8a46947313f427d8a38a21f32b49b991c2a20f0c9c68e928ca20b23dc45081fd11b143c630390f0a1f72ba427e8ad881db183407650f9a54a428c82f50f78b624eea875c5350c0e4edc26083b3193133d61328cf4a1cb14d47f050db8bea18e228ac51522a543164e684fd139142d61968846a1630ec48da50a99bd24452852c11302361aaa190c3b306413f861e091b49aeb17bc88a85391ae916a610e93c5223a16a258cc6431cb52c1680283911fc12bf657e8b0509fe2c62851c50122f9413608384e3241d38be2d78e2e864314d41e3904c81f703e407d8320a133044c2625093937e0cd44e642f382620bca843c60b2351420668f90c085db17a41764c0d8e024e5c2b242ed8bca0bbc60682ec9cf714dc73d4c0d981a4da257ec4fb09fa2bf281bd037017d247e48f84db122d41ee27f8b16a0e317c42f55057a76e00ba024c049098941362f88e0ca087449c20f42e385c6135a820c32d04b940fe38e84c2a04b095c135825aa023138c26f88b6a01f4edc1e684c0a00f04c49c84fe18a0a4402697cf211a5e3d0a7edc5f11e8a13141de8f99876a0eac00d802e9f1b0cbc05f4f7d8786044c0174afb89fa13ec57d4f138e6a2b22658c1c722f6015c9fa4b09945e13ec51640ed81da3c4c3d2865881db0d543ae86550eae07c43918f7d0cb23c4c19181ad01da12d46588ae30b622c22658c5f50b72425c86585cd112e01146584ae395d613f456d40eda57203b457584fb15c53e2e1818e029eff16e49614f7d9e260d5451887551c9e1d7432a8aef0b724c242e685171e7306b45734f139e723c4c78c89c721262a9a7bdc72323993de6755851c9e733ce47894f679d8a497c2614f3995463c6619b8f929e2719648258501232a16e451a4ef98a0a) (ReplayFast.packedGroup 6 0x37d46cc8c40955b360c1fc8d8694ef29dc8b38c170422355253bcd7919ba350252ccd3b194a08e46b84a4d848a4aba504ca092195292e01a80330011291e6148c530b463132522cdb304a928ee6fe8c4307fe37ba513c5b9194528865108c3f07ee30f2510c3fb17ed26f61e084a892d3039c03f4937988637f41fc8df685bf3c5416f48d381d612ba432c60b025e3be23e4cde921011d461e3904e8e374f841e090988def1c4430846c38e4607c48858865112d136e09d838d09f1101681883e397de3832118c0210f2e09dc11843a182c200ba0efc02121fa45ec0e381c126e6218a033caad07422ada007c8d3001e077c0338eb122390cce28287512009077e03381a70666101400780670c1a077c75892d509b6476489d87c900ca0a54168c94b09f625320efc333080a003c03386150eae3b1437b871b013a077c16884fb0d850b464d78f211425077e007840506661bdc033871b013a18543ab86cb1d8a04dc0ef84fb136207644a641df9296287c4d78a1307c6077c1588f25043a0c3407982d08e370cb405287ff19ce1c6c3ebc1e503c64e2c017471b8c2a1d7c36f875d0caa008438d828b076e34a4584849506c6288237bc7d700cd1b0e4d88f2114290cce00780670d860ccc7588ebb229e447c8d4927886671b0c00780671d623aec88f852d235238f2168c10b06660b42361c405001e019c3618eb11d7635ac8a746c39d6218543ab81f10e463aec2968e3d22ca442a26dca2109b6287a202c00f00ce3ac451c400f91a624dc00784050a3a17e430887571d8a1d5436186f7250a25ba49bc405013923468d384ff11a12356047808b1b59101600785f9080a18443ab875f1d8a1b7c46a8eb50a392356469800f11aa019c75888d115fd23560338eb1001e13f427f8b1a91a313ec583440580ce069c00780671d620ef655e84fb1585003e1de800e83af023c045825c81eb074c787400f80ce069c0338eb1001e17e430887571d8a101427d89cd250a25a2007c067034e18344688067034e019c75880f50bf204dc308875703e2003c46a909521d1003e4e582af0bf218443aa86c31be61d5c76289cb15722adc793922b001e075a478c52d212e459486548d589f62b0207ac0f511a7069c03347518722479a07ac0f511aa17e4033809d1d62234c30887570d9624dc3a884ff11e2260a3a8c9891c5a1d4249bc5f90c221d5c36584db09fa2604478ce2d1cc903d6033813711aa3ac407a860d11a103d62fc86110eae3b14478910501ea3aac25d8b1691e3441407a8afa91ab3934469c0671d62233e46784fb09fe2ab2468c5af065a17bc7d748cfa6ee2ada466c93709f624e2464cfbd2016097a430c4fd14ed1fa64de84fb137d1d862dc90e6870f16b48c793b086b30cec8d242d19fae19ea0ebc5f90c1e1d5c0f88ec521d213ec8b7413ba6be13d2033c0670276075c46a84eb09c628d452384c1226240e41cc8a59024229520ebc13b03ae3c6447b41d780ce138c09d81d71e322af20ebc13b0bf2130c1ac851c8277019c09d81d705a20e1c46988cf09be232c52084ff119a16ae9c084a102d62b7a1c3c1d70276019c16890bb119d0b4609d81d700ce0b4426190390982232c1d984e50ec22342168c13b03ae234c26184c105a222c20ebc06709c613ac09d81d714823b541c385ab148a181c8ec8d2a8b570d543ab81f121fe109c80243878276290c6b589ae83af019c09d84eb09d2075c1c39039098626ac0828f2f0f5a283a1c3d039145d075e033813b09d613a40eb84c3020a13041cc838713663cbc3d68a16870f17d484b42d1820a0e648cf41d7949628bc89884c110c2293209dc5f905a216ac1c3806703ae04ec1aa87570d961eb451d45ab9e3216aa3a8c09d150516ae03384e3070e04ec202c5f912ce18443ab8ec5250a272a1c3c5ab070e04ec2fc84050c221d5c3ae8ec50caa40e493d84c3020a3aac44e88b91c9222da202c5f9080a22d22d5c3870bf218443ab87231d8a130c260810507323aac2d543878bf20b441c3806709d617e42619039020a18443ab8ec51dd90e1e2fc83870c221d5472787571d8a1c8c03384eb0982130c1cc810522163aac4ee913123da16fc50143878bf218443ab8ec50e4613042618399020a442c75589ce83af23bc26d88f081eb17e430887571d8a3aac78787550d860abc6f9800f808218443ab81f10a5a409c84b81d70ea203d41c3800f00851f9645d84db117916ae88588be8a7717e4202cf670c210ef62fc82d0827717e409d82d18c221d5472792b2827704ec168912911b10b4609d806705a223bc26d87ad11e10b4609d85f90c221d7432a82d1170a23b42dc90e7207223aa168c4c124d223ca09dc5f900ce138c1de84050a76272c5308f270c220cec09d82d08a770ef403384eb0bf214ec30885f90eaa393c81c8ec30e6914ee1de85f90c2249ac3aa8e4f0a751016157917c877b019c27185f9077a272c8ad86110eba1cb47d18ab9229634cc8a143bd80ce13ac2fc83bd0c221d743968013207234cc8758aa4877b0cb42fc80ed0c2249ac1de84c080cf16ac2028067144d10162d5840511ee17e430787550d861d5c762851d066e33d237bccf5250a4572202d19b0b5617e4307875d0dee1d5c76287e50a3a47d47558abd020a1314837839907762acc2028aa68fcb17e430787571d8a)) (q (ReplayFast.packedGroup 6 0x4a5c83b4375853239e21a4c0b9034e02746d684ff12ad03fe07f8299119d08be69384f2822f02e41ba822f07d60cb41a483bb022e14ea1f5c22f20720faa233c29303b2352a1f5c0b906ea119c1f5434986ea0d22233c8d115fa0a4c03243eb91a22bf4512937a869704c463e422f81860d2c00d87f5045e13021a5c60d06ea02e432290b5013a0d2c6cc86150eba2fdc27f92b90caa2acc6bc434b8c1a41dc96b834b25290fa6069846686eb2c1406143659236456c94b905a86972c9426f8af28173030c05c834b1ea2184c1d683bb0a6a0cac2f781a5219238321a5c0b920720d2a16fc7f505bd0d2e0d6834885bf0efc1d682de869323443818afc85e743c47848613201a3ba2176c3b3210e08be1e383b30f9102e611780b9018606940d6878b0982130c1e383b302261f22117c0b90c1a06b448a40b98186183411780b90b5e48041d983c706ca17bc00d87f5130638344d640b9845e02e406190c311861d4416fcd1f1ae908be05c828b035a03fe43588d08173030c2f780b90a6a182419580ff0b5e095c12f826f21ba027c0e883b305e5074630492f307960e2c90d9135275e163a07fc0c3017214d42f7860d01fe08bc900837306920d2c0d487f501960fac17382de82731fd419040ff818602e417681ad013a182429a85ef0fea0c8407f81d118de4cbc26282d505ae046c3e4813907d214041ba42f58c1214d4179cd1f20e10bb617681a9034a01fc62042ed818602e411781ad09524be417a81a900fe29dc2bc82e5257108be11781a927ce3102117c5ef01860cac17a939706fa18cc2aa8c671ada084c6f041d1856e074209cc02f07d2135a07fc609045d02e6061860d02720cac05c85af04ae097c04f808f0a760ecc68f8365226a167c6b2938d0bca260c9b582f2817331d430680c302720cac2cf8a110c5248042af82ed078e069405c811301fe4a1a508c60d02720cac2cf80c312161fd46258a1098eb183406181390656167c3fa8a1118960df44854c4b87660f1c2a890809423429426249ad8b3e3592485c5ef0c6504e63068ecb035a030c30682f50952167c71f890b0b3e37846b689ad02723be473d82dd041a368209cc5ef1d3615449cb813905ae44524d6c59f0abe303473d82dd1dd90d0e1a1936a85db0bb42af4069826201a248ac1a5122925366e98f7e8187030c625800f129a06b44d68365142228fe1aa87571d8a099479243658b5e0cac2f78364929b030c6258fa3135a1d4404e800f065628441aa87571d8a1b2c792810525ea055c4a684fd147e4f144a4494d949e4f144a64a11942213f450a49ad935a13f44d84c4b81863e8c51c4ab78436423a1b2d39b279e14ec1d983c71a42089c12b83651b6927ae20985268a7709bc1add1d30989030e1ad853b0185265e2dc8aea930716bc29c8de9013e270a1adc983065a211c2d7800f0c1a0d6c196837f034a097c12b8fbb226a265a1adc5af18960cb40b1835b240233346be499786fe0df46084983818617e486a8fa30f0331d427f84fb130513964c784fb132d030e2fc800f0a3a3ebc06181ad0c221d7432a84e513ce1c442dc89eb239e1e044eb44e58bf23ebc00780c30c221d7432a81ad0a3a13943c08f7f1ecd1396308875d0caa46fc3e140c39f5e17e47d18ab720723c6c8df80c309c92ade7d78fa30a3a2adc49a89e720ba1c4496489eb07763d4255bcfaf1f4614743888ab707763d447b390ef12792ade27e8ab686b7006c3fa8163072a09bc1df83ad1a1e412c7078d1d044e066c1a2835a9f5f44147d1c1ad001d2ade55b89da9ecf1c444fe4f518b264be2793c0e504bd090e12186be9b7f17e486f928489cb24cc2728938956f24e455b89e69883356c62082131b7d3c6e4f384e513ad3c6628b85cc9bab181c6ea4da583b23c3a559c5cd2106468a512c29900c9255e30a875f0dbe2acc4ab8985144a2592559d2e91566369453f4dad8c2a1d7c36f8dad1e32259c512898e9e33369478ad2e915793c262c98f1b25f536b64ac92e91511366630a87551c9e1d7432a875703e236646d640b98a9a02e46f44ef98b3e1582321c6430c653bb66338da10422378205cc0b9015e02ec05e911b1dd2306276ac49b08c53b3e6f485ea9d6b023c04580af01763d42013c025004e14fa737cfbb1d2a096a110cf09044137d614c8df49ccb08f499692b09bdb37b48654e4d87620e1a1d4c3a91cdd31d663a89889c932a3c722c7111521037e02780de9c7b13a49b64e2d89c623826fac29312e120ae87f882b1a651c469d987111a652bee08a845e9217242c57d4d3d90623b3c69e4df38a5615b26d6d18d15793666592908312b249bc4c646c3891a1b0a6bcd1791555350627d8a8c9a57298c27d8a609a5313fc5414713a7da1c4a68cc5b91629340e2dc892a8ff323f43fc890099eb484c2304cdd8192481a2dfcafd0b7e23425fbcb2509f616e45fb4b258b722c92167c5fd0c720b3c3b64ca3a59e0cd419b8a12960f39145834c4d9a32379a61ec50123c12fde2dd8b3097df17ec7fe4b858b4224547014b098b822e121f6d36707da2c242694b8595e6381a2c5c3e90b152c5e23e84ac8273340c09c8c6685bf181c16f84d69613031c7e04b0795ba124c5764afb91f6124c47f4ab789224172510ca21156d242e24a849112152ab65568c1a95bf362409e8d08956f) (q (ReplayFast.packedGroup 6 0x3c4472786bf0e662cf46a4821d0b52140469b4fc3835a24a44388a9914163c9435f8727112a26b45e68b39239a2cf2494c10512523ebe2618b269f5b0cd46d64fa7818644345594f999f4e01fa660c0e319810a1e2ba828721653df64f781d9130d3dce0438fde9edf37a48da4cbd81e6140a1efcdfd197a37046ae823b07bd3da67b492bf03ba25027b4d2bf133d39363068e4d0171162e2c5921699c7066c6714f678c024a6a7b0c5ef21513cfe15681249e4f4014282938320a2149a1dfc601077d3c6e30183ed8982130c1d983ed190d3c662c884449883310435f4f0983a60bd277cc29303ee4f049424eed83ba38b2774c2b502493af61498ebc8ba3174421c85a48f8f07f419d8f3e8d67077497286b30d7a1c7c94c85db0f8d3b2e14c924a9d7f443c05c4ebd83b24e147d693549d5b0a64149896a9d47038c7364e9b95520cd453a4e7b83ca078c0174e0185fa181418346e79a4604d21f8c441074b0fc433486e71dfa0e0c13183a50ace3802732d1b3139e07644b54d658b22359272bc98b03b227ca71dd2791c7538f6045809108bd38ce52484fb14a138b614c8d2e979b0294673906f179a3df2707c8af043a23a25ecc4c1073249ec2618b2f020a28040ee8bd8898f131c7414de185260a644504dd385320a4c4b3425184a20a8a6d6c2911cc936860648f6e9b333d746444d79a70e44f26bac5bb0f0535b67dd8f2700fd34f61e093b08c3f4f1c457404980f20a8402443bf8b22187a06dc3bf075a036c687486d8a6621b2680c5af23fd0d2e2f7853706950b1675682c499eb4e3401781e51a290d2e3058d1f069600ba06dc13101b638cc1024cab8b5e14e40f1856295cb3ef422e44b38b7617ec28084b281b7182c06d46d58daa2b9263ec70b03fe164c1f3933f200e343a285c50b019531d617684c098df183c3ae86551a79044608885391fc10446858811120dd0b7e26082df05d9319e75f875703e21b2c6334a4194823fb2633d1ad0b7214042d44c4b8be249549444c418caa4b025c2c5970ce52c362a6835a9607166c6ab4aff854616846ab4ac5965213ec59a4ab383ba076c4994a838a5a16e452b42238f46088c4364a7f83b607744664a419e8a38d2512c2b71219284667a84a893eb076c0ee889c81b70ae406d434384b6097c0e08342921b279448649e98236333426249e582363f324d6cb3309fa2c4a4c7c39f13c9260e2dc90e30c71255e3ca83c31a4124be50084fb13f1229e55f84fb1589229645284fb114d246e30691230cea27d248bc5b90a390da69eb836881cf039c2314227844e007a175d36b226a0baa486cf9909810f3e02683ce91870b4400748ad814246821dcc0a107711b0e2dc8735144e1b0c3b5487583ba1632168c2d106aa0e643ab872322160fae061854a85a3130419583eb034a43240ce82d10b6202940d6860d0a820c0c5c283550eae21d41bf829d099a36cc75186910936071c24091b92792166c5e34875814a150487e80210436074c337906102f2055c83987230d96432c28e858d205a46dc54447eb805a24fa348cf610b123da40e342d1835a02740d287eb0d2221d4461835905a11a46306890d0d22290427482b325dd1fae04e851d0bea49fc456898f069e257a3f2c60d0d2249fc274c7e509c613a44f843eb87d61fac17a49159cae14b428e402d805a46ea486ce3d1c5a2a0a15ec191026a0af43fb490983d20bd2480c2250195230e1aa87570e464734497487586aa1d5c391927f0a3a14b486585f50b7242423fcc8531d7a1c823f5c1d324f11e2e0fb8a028ef30ad48384759a0224382309c90d122e0e6c480453b92121fe226bc5ed22b103ee15e80fa86431fd47ed42f585ea02e41aa87570e4606b4190853b0c2613f426b461386aa1d5c39193c3239a2a4229dc3550eaa393c3ae86550a7613f458685558b723c64952453b86aa1d54727875d0caa1d5c76285f510ea2c0c5968a8d0e6a1d843818f2520f621ec5738b2b020a3f6a190c1ad05ea02e429d832106aa1d547278555161a4bfc952455586aa1d54727875d0caa15547bf92a50ec21404573870324622caa2aac4fd165914ee0d683550eae1c8c17a8613034a15541aa87570e4613fc27e853a8c2702e483d455583ba432c34e8911020e2bfa29dd1cd1635135e9e181dd219629fa17ac2f507d70d543ab875d0e4607c432a81ad0a3a442c8658045220a12d41f589e70b72473c3f5889687d70d543ab8723221607c4296875d0caa0d221b2c7590a390d262dc8caa85eb02e44f481ad05e90cce10d90f886430d543ab81dd04ca1a7217ac4fd13f50bce2dd90e685c743648b942a9887e035c37441d1a0f635ac8824117972e2e9c1078b5e8187077428e40b9818602e408b80ff03a214d4680826f07663ad417a41d185c6045c29a80ff04de16bc7e180b9018617bc19692f30c1247fc02881d10796095c1c5809b05523dcc100858e85c7045c29a80ff04de16bc7e180c30c1202e42f782b5064a3fec028825d0ef2097a07fc0c3022e03fc16fc7f50642130207fc11701fe0b7c17940ff8172183408b82df06ca14d406185ef05460c1c19992f901fe4454802850507220b8c8f2900d00fe3042199c2df272e02e416f860d060e0d941518c4085c715e417142df822e0ccc7a882df01850cce1a481170172183419991df25ae) (ReplayFast.packedGroup 6 0xd1e196849a8663057c00792a68573057c27d82b922890c3e7c0851b1e810ae60af92a7053239e4590426fa60641cc05f8105065e0d8443a86d8845f316449781c5866216a20dad349005d0586033815d013a17cc9bd83351ca616e4272415d932213ec4cc406780ce4dec4668781013a17cc0ae81d314fe264c2d6908d1c2e1e320aec09d1c5a17ca033c5ed00ce057c3fa815d20e608bc302920d005a19bc49f415d82c2019c3fa80a50b62057c196920d03a600b433781c5005e20dc4568057009605740758a11274e06d41f78691084e04dc15c826f1d76282488e42b997ee373c17c85b9223909be17c8346838b019c0af87f5241a19bc01681d302c217b400b81c1038a070c87e828b04de2fdc6918ebb266e4472137c5ed22ad0586033920d05961fd411781610e26057c19681d3005a19bc13782b9005e20dc0ab830f0d9a1af436491450b8e273215cc7f5059608bc0b081d304de1c4c2d8815f038243f414582b9228a2b0c2fe86c285733f3c28e933b13f509be3f48ecb1a5508be0af832d02c648346bc802d106e34720b0c5fd09f608bc1658ca30b6205843618abc82c30b2c0b0422f82be0cb48a28a85093627ca0b0c29909f6328c75b86dd0caa175428b9152813f4c8c882406780ce41ec2d781611472027c7238afd03ee192c3eb872911a2109c415409f82c228e4033907b119e1fd4117826f1a1e027c1c784d6845f058451c822f04df4dcc280886c845f0584033907b119e1fd4687822f013f0f2c9cf809f0f0e1f8a117c5e70bda0e3439482be82c3019c83d88cf0fea17b4302826f10c205842f482b90fc616fc11791048b7f42d42d78e470aba16fc2e085970c364ae42548dff1be20ff4702422f8fea233c01790b5065a08bc687838b0a024ae425487ff03a6156479086b91c9e45547ba8afc8fff16bc2af861b119228823f1c32d013e079468041618bda181413788cf065a1ffc0b088950fc63b3a467ccab271a165c979489583ca3b3a3ffc6050bda0e542f547e3813e3402137c32d02c60ad400d83951d9e0794666826e80cf1f8c4678501220a2254033904b1a55019e0ee8f2120b21afc03386550ffd22560ee88951dda218405f832f26522342467d10503ba225499588d090c321846948a7890c313ec430489583ba345a3f1ca390fc64412436d153119d1ffe27d84fd0a2e414c55547e383ba171c76586bf0e4e152c9bc80668faf0cec19b8d2a8d231f1c13e86908f8f008480990fc8f1b265427d898c814302841e284608be7256427d895a89bb0a54925445f878a348a1d0c1e90546355a1bdcaf90e990dc64e584fb13990d9e34c8f0b18310bc668f82f082bf057c0d387ff017a0d9c90680a5065a1f5a1b3c0a519cd0d1e622874f197d057e0528ce702be0cb42d785ef1cce02942d7845f02be38f421781ab033e0cb42d785ef0c66148c9b9904b1cf6465a0afc0bd0bde057c32293c882bf02f4940836721621ffc0af834686cf02f42cb91d7231648321a3c0bd1cf648320afc0bd014a0cb42f7816126e605e462b818f01fa180c8bd8c890bd6154c01040bd814a0cb405e815f068e07940f18559034a0d9c0bc8371005644e21b8c32d014a02f41a381e503c6057c2ac93a722f611e40ce8db321fa06a4065836702f2041413f8281035a06942a781d30bde16bc01780fd01f2044c72d93730f664a7490b837d0a0244542f9837106f646548bd848d274e109c436823486f70e848ca8a5d12562ca426e837a8743465459a43719a922c9430884fb0eae16e4762851d23f2293a1b3cce707410d1e01085af0bde3fe20afc0bd014a0cb42d7938d216233d41a380151386242c1b8815e817b024405780bd035a0d9a1a3c5ef0b5e0d1c7fc90fc868f069484d90b103ca4e342f7832d0b5e09141a3827f1f6a0df49a24367838e4e9c1db84b0868f17bc8f1836702bd08d611a8a990f1a02741a3878d16661f1c27d8b270c8a3c5a3e3c9ad0f1b08d43d68a988b5316a40828f250d723b1478886d90fc63f522d4c0a5065a3ca40bc4235941608d47908ec50db21e3211ac929068e2b3c11a8295134508d61a38acf066a08d47ea89290d9a1af4792810503a60a2c0108894846b074c494821b046a268c3cb85a916263c9408287c692530d1c567833506be34bc36c8ec50d963c947ea81050436074c44a87971346087459e489596261f1e27f8fae8f1b0d1c9b18ace8b530d1c567833514161ae47888f2302ae4e044d6449b866a02949b186d91d8a1b2c79291e91e450d1e1a387c7093624a454c822506521e3224dc19d0b510ee62d8849b077244ca2d4c929153222540d4904b0a1e032a1a3c92915321f1c2d48a5b065e0d141a385fd179a2ce42f785af167a352439a876f0caa2c645998f7b0436467469b91cf15e934de21388951a6e4b0c5894f7b92522a643e385af112a47440658f7b0906412a7bdc9290e522a6269bc49b038d2f362d48a5b0bfa0cbc5058b3d0e6a3dec3b5492992522c9c3e38d370b5e17bc44a8b19179a26b2494c7c71a6e16bc2f783290c8624a269bcb39167a16a452d8d490bfa0cec31c876b0d9607c444b842709f2055c7918a0a84870a4c94281d904851f1e0d689a30b52296c59e809d153235242fe87c68b5306942d48b27035a24a627d8b328b5324a47e189a310e22a645058f250d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33940718c1b1b122e7456f813f19aa03e42658f77046324fc6084223886a03340758d87087636142208e9d1b0105e605780b7016a33946b982930e7d03360758d871b16033428c8d88819b03ac6c38d8b045e037465280e301d2306c6b98033019a3614118828d07d103360718c1b01d235cc11180eb1b0e11ac11780cd055212643848c110cce1cfc119823702f10aa60758d87016e10d422092a91b01088e6c7822305510ae677e940e855303a46b94231983600cc02d8d73010603ac6c3846b045e033405a843b07d2126411982370e0e30446b88f710252427469683171afd08be0758d871b12100c1fe83f7183636046c18d8d01ca22446b985cb1b1d088e07585cb1b0d07f60f58d7083a313246c1417990ba35c20aecb790c6503fe29680a521121234111409f866a0ac40e34021804208cc04e809f01fe34ac0ae82910b720dec2e740ff81fe00840bc8335036b4d8428e417980420a44010821d0b720cd40e385d922a103fe01081791d7a03fa0bcc09f077905860ec8e2481ff027c1b840bd864e0ad40b180bf063e0cbc10d8dac814317fc19b85bb22a1027e04f80bd004208cc05082d1147241ec0b080fe814308bc04fc09f017a0084119809d06aa1d5c762823125d2147204fc09f036a476429a85ef0fea008411981791da202842178d2323ae4622050c02104663b4429a85ad0bde1fd40508d2282f306d429a91d90b5a17bc04f87f5017a158c726845e813f02f41688179013e07f475d409f817a06d40108233013a18348ec82b90552027c0e892d518cd0aa601080bd1b4a0aa215cc179017a0574869911c82f302f416881b5004205e48ec85b90a3a44748ef8dbe82f316e40bc42a9804208cc04e87e906760acc28e8243843a071a0fec02104660274198833b017a436c3b581790d9607f2118c0211ad64d5419841b597ee02f49738020817b02f449780bd220a0cac40685ad036a02f4010851d046213ec03389fa8463019c4f941d1936213ec4d741b5817a0084119809d0fd102f61958021046602f42f781b503a219047da809d10c107460108233013a31620dac0bd036a2b1475e8020836b17bc19580210c823ed475e88d0817b02f40da41c78b720c343a986d10bae0c3a0dac179004208cc04e8ebd066105e69988b2c817b0cac05e880d004208cc04e8c5919722b1205ec02103c208cc05e809d18b23a0456240bd804208cc04e80bd1d8205e401081e126460a4c98f809e82f300840f0815d223a05e427d8b31250a0a4c35f8bd10d4a19541cc839f04321754575806b091a1654212417982ba00840f08b1b250a0a4c12186bf17a21c9c35286550a8a08642ea852f092a0aa20aec0210466027454484fb152102f60108233013a18a40f088530e421cac38c86c1017a05e4760815c82f34a14010415d8042209404f40bd804202f417b922d223902f601081e1065621ca04fca1309f62852033c29303b64c7a010c17900ce21c404f815d0b6202f40e887f5036a189c2ef85e1038e0de487e80210f8e44d40e081ed115a08c44e98bf717d508c62f08fc6838f02942d8832b033a071c8928db2838f0d0c1c041b582f2019c438809f02ba16c4195863306fa06d42f485e504623a0c175837f21f906d604f912500ce057404f85b102f20cac319837d0fea21c434880bd03a206d4218860b195a348c1188db3115a43f489a8fc713a62fdc70341b582f2057404f8067274e071c3fa887109e64b2c6d9860b222a43f401081cd1916015c05a83a9036905e60e8806705720b4471985fd158a0b1462c833b02f2055c78e86d1061f1dc439a42c582c605e60e88e330fea027c0ae80a500ce0cac0d48179020a13d4187829d21fa008410d822503a6316449782c527690c3e1c9884b038d0ae6033809f02ba02f40e892a71d7617d415c891f0c1e1d5c3aa86cb1c9e0c3c198815d02c6019c19581a909ea140475c832f063a1ca4112839286633504542430f86761d9c2808eee85730694033415d919a019c0d281d102ba0d543aa8e4f0eba19542fa809d0be622941a789890aaa13920e8c1d1013e019c32085ed06563ed44c987db0be6139446682b114fe458a0e8c09f0f66019a04fc0670f0208bc51c832b03a21904423907b013e2342117cec103a34c0c15c87571d8a074443091051e123c820e8c87105a228e483d80b902c3074c787910480cf019c0b09303045e0ae43aa8e4f03a202fc19788d10bea1cd20e8c16110c2019c0b082b903a21d5a15cc355260509be0bc821b23f907467629303220a3c840e980b903a108be0b08067001e4c0a0b0c06702c20ae411784fb061e229c1378a49125e0714545907309362ca2137c067061e08bc27d8161114e0ae4497826f18b20ac415c81dd22c62ca2187c22f00ce058415c88c3061e074c93c92391c760cc4274430f857213ec1878d6b13950c3e010828b061d08be033816105720d1c46188a71c6608bc71988a7057241cc4978b350937041498b8eab03a63b1401086d923e10d1e033816105720d1c453849b152609bc497449b914e0cb424d892e868f019c0b084d7068e0ae42d8832d02ee2b0a26bc2b91d26135c0e98021017e449466744d7a4f238ec4f890bb0a390d1e033816105723efc6b587e8866304bc48d42b982be451495382b90662135c546834713f5135e05f832f1f25) (ReplayFast.packedGroup 6 0x25e6c3800d0252034c0028cd50076005404b86690cfe042c25a821f0327105c6c641299b1200346c3800519aa00ec00a80af1b0a10ec0948c1b03260fbc9f34193801a00540028cd50076361c6c48d85087604a460d80af20323bec6c14129880601ea006cd871b0200341fe8d88801b361c6c08015000a33546c48fd30cd219fc06984bd008600340c940918122005450284f1025234b2111c223045705ac27a4223889e3a7210fd085194a034c6c18469015e013403c8147002a02bc68484d10726098477181eb89e234b20c0c3ef071a02bc0c081eb06de361a0f5c48d07de0014a14812283030fbc057844727ce048a094c00519aa03cc32d865d0d1e199c0ad80af030205fc6c58d7f090633dc667812883130e340268415230d025623c85130122001466a80af0076062438a826103d602a40c38d7f0502333c6b88d73046e02546c486691dfa204410f41eb810611e404881eb01a235cc2c48ccf1b1e18d46bf421f98ba36020f5c47500c202b20e8c513035f001466a80f308ea140a0c8c8110d76010a0acc43508760f2c0288ca4828710046c4414187f63622094cd711cfe35ca091cd871836100c6c440c588f63caa002c1692702001203dca05019e3faa024c6eb0d0a0f5c0068122807f10246c64005800a0082019d0f5120900160948d87007e306c6c480c5000a3424019801502d234b412c8e870cc228140ac403f818a02bc3e74033815e0ff42018d811836015403d4005818a36240948d87015e00142018d8d1836050c02440059b1204a46c380051b06031400a84c91b1614640a088fe800b03146c481291b0e12d400a83f7000a03e40c885191b163a2c0b981410d36132c60d8ca50f0a00fc01980cd1b0208ac6c2822f044500160948d87018a34240028e8b1835001600a80051d0e09640b48d2c832336240948d8707ee031425a801511fe13b40a186e5000a306a062cd8d07de36240948d87096a00540578b9d0d8e06446c18eb10236044c26082a10756306c0028e870dca13b428c8d8b02e6063c0b48ca51a5a033412c8d851a1202441ca86e6807f031401f844106d1064620484c0826b4f3421b838522be1972094c4c1025202bc09a8479095d04d609a8415183604a405789b51b0636246c28015019a05660b98ca4826b12a4094c0af0252360c23d92a08253362400a84c108aa0ed42238ca51b0a3a2c60d80cd87f602ce1c4846f22e2281200ac0151b0e04a460d8d8915be04fc66a869b0c1602cc09a885123ad02ce00a8d87016604dc00a8d870252306c56f8d89027e3354066869b0c1603e442888d30d8e418460840cd819a04d600a8d87016714840948c1b016613d2066c12918362b7c6c4813f19aa1a6c30580f90316033465280cf002a361c09b80af200205a46bf8d2d10a233b44698d710d8e087c8308d3a825300546c381eb01bb10646c640cd9dea033200ac015026e3eec00a80cd81ba05cc66a4015819a005456f8c1a819b04a46c08137015e3b9a00ac18b0252360409b80af046204d47e0801519aa03346c4813f1836102c03c40cd994a062c09b823103a204d401181af01a6360c030818b026e3f0466a803b032234b409a80ef005209f46bf817f02b235c413b82bd019909f60c5813500460db466e8cce846308c46c6426d84fa12147ce4231825236041188cd5026e02bc15080dd81ba306a118c1d1025236046528137015e36341508231045e023c0488d711b0a306c01980d3091a41d421686691b1e3bf44488d83155a1fea118cc1b006612341c6838b1b0a360c5569018845f01547f182f083a307446c6422b8ee60e2c6c290191b0507460578137025236047738c1b1b1204fc66a8adf0d36182c07c81d0844702445ce823083a32e740e88c11106a1faa0e8c559182104a66528441073212340e88223025202ec7f1822b1e7504a60d78c1b00b6110409b8fe3045e08cc801866d0e1a1d6c2898d99053a0ddc1bf8233200619946bf8b9d033a36cc094826d048e18ca094cd7f01a6020c05781291b16120c69a422f9fc635fc0d78c1b00b6034c04180af1fa6199437082a504c209dc13e86fb025235c46c7817f1b1615ec69684f11b0908ae6bf808d011e02449b28d2d1ae2117418588028447074460d8399026e304406e8cd500a644e466a80f915bd074665281d11b1907ae09b817883a304dc057807f0822362428f8d82835f11b42358d8f184a362a0c9c4410dd105e6057807e819b020c11593af0466363c04a82751dc902be05780cc81bb04fc6c440b384463622057c0eb1b0e02bc6c080b301c6306c9e6865b0dd61a140628d830992342406e82591afe34b49e881ea8167038c0578d8101d6361c60d81931b0603143768667016e02cc05a8cc3194a11040bc419389922b7a06ec0dd045e02dc05980b519863294502865b0d0a06bc68482591a5a0c540d48192835f037417081011fd206bc72f40af816e02d405780e319ca0742111c13f03d705a466a41d1983635cc06e93431822070c81940dd83a2037465241d181c6306c6c480cd01d6361c0f58d8104462b7c28f81d08447088c05780b7019a02d46728d7301c6306c11787f1046608ec11b8d3b205635c20f5c223015e02dc06680b519ca35cc0718c1b045e0a343f88233047608dc69d8d7100ae07ac2ac8d8c851b02bc05b80cd016a)) (q (ReplayFast.packedGroup 6 0x215c7034029a13600ac01480230afa01747c8870b0b82381c7018def164a12f40a68ce8802b35246fa8dc2802340e4010400da072001e2228020800b001c0088005007e3602002cd89000e0fbc0028cd50082306c01a8011001a361400a84bd026a00ec6c340078082306c0038d810286001c6c08011001a36140028cd5002a02bc6c484c5097a23f40198435034e10dc2558d86806700140038cd51b02362425e8041001a36140198d8b070a306c01a83a30dc61b842144033800e36040208c1b0022001466a8015099205546c484c5097a100447e40078066001c0218d87001a3614008838b0082306c00a8d890806011c6c5851915aa23fc7588158808f010c6c3804118363624201803300220e2c0068d85000a0054264815511f6130c0ac40338082306c0218d8701ae00346c280111b1a22446c78473000a335401a8015015e10d46c4840300e2198c38685cb093235cc28c8d8b031e1324243815519da00ca003c043008e001c6524047800a011c289800d1b0a00446c688911b1e11cc66a8b9d08b230240b585231a5a32f46c540478086361c0088d8d1122363c1c5800d1b0a00142618fd102b23dac1e480b91a31010e00880af08f612b45ce80af002211ec0068d851b1a22446c78473000a335421a8453008634242648d8b0962144c7338cbd02da34b2021c0af0022010c65280790082306c067800519aa00d400a818518b63f2c343404388aa427a020c01101be004402084111b1901060028cd51b0200346c280411b0e10dc6c484bd07fa010c5728ad2808700142624041802201040d38e608083004420781788023360c00880410086037402640439b06306c0a0800519aa00d4020800d1b0a360c1c48061011200545ce80b30ff6223c65286f51dba05ac3318d2d229203cc06a8647021235cc0ea8ff51a76013c1294041808200446c183ef009a2ab2020c007194a361c008804301ae0102021c00d1b0a360c3fd86f50cc6001c6528011000a335400a914900833ecc60d40119b0600346c2804300221a1c37e8a0c802300346c28d831a12010c02487fb07de0e242378011000a3354078806101120054057835117b609649e882cb1b1634b46bf8f971a760104023842b0dfe19240dd8f1f1ae1011e057808d051200340234049800a3354078800d1b0a0e242378015015e1bb437886fd1d0e10ac1a88bdb04b24f441658d8b1a5a35fc0468289008f3c7c87a40119a12360c0068d85000a335400a8c1b006a011c00887fa808f306c0a08d82808734240068d851b06011c6c0843d00863292008c6f10dea3a1c331801118b5010e0028cd501e200346c2846f002a05ac6968d8902fa0fcc02180490cf5011e68480471b0e10d46c180af00a2329403d8c1b082a2c5c268407b801a361400a80cd1b11014668480471b0e00346c28d8308de001466a8015173a05ac696817d00a235cc7318c1b006a03546c483fb00e2012432d405180a2094c7fa4047801a361421d8ca502d634b40be800519aa03c4340817d000a335400a8c5a803706ec73e400d800a0244652800d008e01ec00d8d81089e102c0c9401b801a0254696801b1b16001466a80f3012232946c48015008619ec342881d1f66342203dc01b1b1636246c1800519aa025469680f30122329400a819104463602006c01b1b1602546968091194a109c057800d1b0e11e4225807b1b064f640d7401b800a0244652801b089e13142288b9d1812148c010401b812e36040028cd5012a34b40798d89002a2e74021867b0d1e006c1ca815b015205f40bf867d1a1235fc60d82e71f55025e04882231949003660d80d700190256048816b194902462138095012e362c60d8d8903d6033c0028cd5110202440c08d80812b034c003840f0129037e0578efa81a700140698d810312001a069cd831b12037c0268d09000a3354069800700f339c46c5404d9b12001466a8015015e051c03c804d1b0213149f440df81ba001a069c81d1d12204204acb9d015e0254224848109624e0c73340979836033c0064095890212b203dc0e1007710346c6400d9b1236140028cd5183600d400a800d1b0e100c03886610dca14640028cd5002a12ec276400d9b12306c0578479001a12bc0028cd5006a005401d400d9b12001466a8c1b006a0054006803b886a112c2238ca51b02100403d400d983602bc006800b06de4d149f8840701be360c652809503a234b2006c5131b12001466a8035002a360420084bd2499001e10f8007268a001c6b9821f183600340948057002a1564091874f046608dc0fe4007843e048c10f810b0466306c006812900ae001466a809701e634b404680f11a12001c0778d8701a600ec00a80af00f6281421d865f1b0a349c27881c11b1635c4235826d1fe6363c6bf81871ee5087e0068129015e3edc6c641299b1a04a400680af1cd904a610f810b98360054091874e812f00340028cd500760054094838d0302025c60d807b140a1d3c21a865d04663b7408584b5045e087c02b8c5507961564211422f800a335401d8015001a04a40c08097183601ec21a8390843f08cc04980af1822428452c4097801a02bc77d809683270e348bf40979b0e00346c481290302001466a803b002a025c21a819302161a0c3878e9d1b1614642764193825200341c68097086a013425a81930795) (ReplayFast.packedGroup 6 0x49ec05c81d31e1e26fa0a6c14310120b7a0a1ca8d137e07744df802124ba2a42096c1dd0532086463886a081eb18340968a8f142a14d401080f501ed04b65498e45142904a650a8567025239245494129942a04a48978a6282530034536806f004200343018137025a13149cb812882830bfc002412da07204dc8898a6d00de3b043018129a4f629e450a903914da17c44048135151e12a40fb8491107a3082087c5bb2525042627c844d09b503fe56d8a6b12e63af44eb40f7a0ce02e2079c7551c9e1d7432a855480f30afc931405180f2231402880f700f303fc2608399021222fc03c85d70bfa150c458872b1d821b7c07940798a3a03fc08788bd02123f4430188bf025212343a585011e6e230411681450c7e01e2084c10f117a03fc81c812d24f6042445b410f8c0603fc3bb810f1172124c09488bf207204d446085fb1e9214048e384d320521cda09ac5f10b223d9c29a861d1d3e19041e383b31c1a0bf2087c0ff0d8e49ec45b88bf092a04a203cc5b900f24cac87b80488213124445c405180a222fc08780ff917603fc27f88b8801b165c00640ff81ee17b4010863f1e4d03de21a88c500a217d445f80f7116e03fc307875d0caa14742dc8108825b40e43bb8603098211149db83b30a9a164464c88c111662fbc19d8c75116104a626083990f461472028c60d00a101d687b802080a31474028852d00ea461419481d302ee16c417a4051918a22d428e852d118601d41aa87570eaa07c472785b900a101d646285f500ea2272091ce2b105a460a087c10f207222da087c3550eba195445c810b8ec21472084c15f113a420c2e688b5092a06b445e40ffa4f61d6207bc8b90b5a47641db88c10bee03dc637851c81ef476446085f70c221d7c36f86c709d212848f0850120d203ce8b588b481cb4dc42af40e1843a3eb206fc5fb22a1037629b856281b7258419a897081a7182c74640cd8452495a064c5ef2431030e921887718ed02f67b48b8c809327d402440b39ed23572057c6330bc60c62055c79520ad02a62dc8897084e1ca2053c5b90b6203fa051c15f034e027204bcfe107824f841ad4095864608941a2831c81230ad4914889302ce05941128f610b5a00641e280a3233233d476a8dde811716b42f7815f013a2c640e7800e80f716e476340798c5e18ac31893c922562274459821d13ea37b203ad2410a3901ce625906680a3436c91285a7065e22cc10d8ee8809b0cb4052826f0f2d01062fb86f70ad900d63808d6c80070a8c0f4804d00a20a4c6a58307054607a40268051005600d41498d4b05fe0b2c57f83ef1aae2c0c91c81370082152c6a78c070fe61cac204841708da1a9c6a88c0f07ba035c10a86f30dea09cc32786630005010693f8293008214c42a2872b0d4e1adc10a81bd25c9010609b8d4b05fe0b2c6ab89150bae151439587230d4e1d0c2e785d500820862028c02b009a07a4151805100e60c1c6a58d5b1ba6138c6f04073805600d4026927903d200ac01a804d24720a8c498893d0532352c57f82ff1e964a4c1f3812f03e616d461b8fc680a307a40158035009a3ac415183071a960a644988265058d01367328299005600d4023ce79018501062b3846d01ae40549e68d510cb615e434a81f91a7100d601581e905463ab4023859b0b42159c0288137009a0bfc16580411eaa05240a98cd11a0a303c078803507de0d44743866100e202a405590af0d1210346a8404180563ab4020404d9d5a07a4151804c80a307a4183804d8082352a024c8a903b222fa023c2a31d5a00ac0f48d570083399479a836280570a8c0f48df51ed22bfc581802b008225044b8804398e245b2020cdf50546352c17f82cb060e04dc1f785670082275463980430d421d0c34a82190baa196c06b93cd229233ca021cc730d661a8460f8214808300cc6aa8b8b0fc23ac44fc84ff097612e44f78cd11a9e0e5c02a810f07c500ce63986d91e8d00ae6fa81e91ed20a8c6a582ff133e281c5658e2d017a2a5a014cc1918f2379463582131add00560068029180602e400a808f011600ac2d790408057022c04790c301ee1ec200ac015001a00ac1838153002900ae81c803a802b00a400a8073005615942af840b0fa637a2015c01500e600a460180b9001a16bc053802b0ac21aac2f28537025a2e0c26a8433081e32dc7be8d5c805700340148c03017200cc38582350082102c2e0802a806700a400a80730bde00cc20a840b0aa2010c30385c318fa0bea021c029002a01cc019840b082a16bc7cf8c03014e18a403a80b9001a010c0e4804720c607ec0cb850b07bd011e2d780b904121be40648373091637d46a58dbb195e36f421d8f7c8087036c10340338ac23d4429c8042802b00a460180b9001a00cc02385610aca3d448a3853925d617149b483730029011e0718ee680870d2c1034033805200cc773914720724eac151803b835a0082019c0e5275500a63fa8033075a0eec84d8029001a39ec0a98583007600fe0d8802080770a8c00782ff1bea3702019c7f50052012c6f48f6f1c5e40e401980211da2487480240338bde012c0148de90aba40e420d83e10c52012c01784c70a4e0082014c00d00ba1c2c0148033007e102c80385c105fe00ea01fc40b200e003c11a40338bde00a42ad83bb006500ee01580408067407474780208057))) (q (q (ReplayFast.packedGroup 6 0x2b646e84ff196a237a03dc07b11ba02b40e880290eba19543b088e683a301ec46e81d111c640e427f88de815b0d54474407b83a2238c47488e701e603d403d91d908b62394213926080f7239c47480f303d6237c3be877b0052137c03d91ad234a21ac24b848f030e099c05641eb83a249ec47141d191d235ac02840f381e60d52091d0f32581040e0ee81031dda4cec473410391b23a0447b4029920a040c46585b90052228c96087431d8a4a1402841038b7200a445181d125821d0c391912d01da040c4818da906f623aa081c02911464b043a686df0e8607c40e88825258e236c10d8ec1056a23ac95880e5865e0f92014c1d100521904194884700a2074407691cd0e561b0476085c7119500a6475802903d603b2014c32d005207442c885af0f0a47cc0c98020805323ac14c81d10bda039448185330b6e173c3a187450e463b140f887250b4e34cc10d88cb0c0a01448e6846501da0cbc2d78c0d0052074c79082c11e7e236a014c5af06ce40bc01440e591d603942da81f911d601440e8817903a60a643c28d2f0246236a072c1d10c020a642f687850b7207ec2c391c503d603b42d7938d02f2391c07281d300a20e2c0178eaf1a5e040c46588db056a44fc192873b1eae370a0f5c5b903d507ee2dc853503f303b40f5d33903ab077402841d1920e0d543ae87550ebe195472786df0aaa23fc0d6916b11d506060b181808393144c01041bb898613040d7c16909b5064e81c84c102b63c6a0c8c1d3020a41bc05c4189a4f602e20c0c109098105e629a8d6482b70eec1764159a7263b520a6c5ed0c7e3c9c6d141238a6a17bc2d7938d01ca375490b82b50b15046679281d3020a0132088caa9052a25fa051c0ed014604445158119146e02e41aa87571d8a053208cceff0c7e13fc0918a2d216a13040d689470ab20a8c17e8466822303b493d815f128e07642d68111143a38b45078327001e28dc8f980208223057c4a381d90b5a17bc0ac40a38fda17bc08c815b022216b4051815f128e07640acc159146e43440108bed141d05663208158814704640ad8a1d02be251c0ec8e2d0146283a0adca2b024713fc7588a2c8233046451b85f50c221d5c7628123017205360e98f21141e0c9c16482c1020a0ab40b1878704920c7a091c8cb02be025c4a38a2d03b2413208cc119024605340acc5ad0bde445c507815f128e3af451a414d8232048c50e82fd077e28cc7c1928b26b1048e31f8a2f09f6025c51641199456111477f40ed82462a8c0768a3102323b0457841198bea04645708123154627740a68a6f069e3b5a0a6c0ed1462048c4388aa2823303b4518812315463b0457885f50c221d5c3aa81f11c9e0464537889306662bba08cc123154603b45188ec115e228fc4ee40ed823203b428089dd209613d453781570676099483241198042048c0d68aa281db048c5518f390596277428980ed14de04643b58ec5029a4842076c51302462a8c16580ed15e219042f687db1d21048e0918a31053247ac577412382b2048c0ad863f0c0a17b415a884302f22b84888903f0bd505e615a84ff15ae02fc9e4834c82b3048c0ac8af08247048c537415b86ba056c15a8ae71086008427e85f115ae058c39483270fb645041e18431063e42e4690415b95ce277453782b1066a13f456b85a912f2090c57741598bea18443aa8e4f056a208c197873515dd048e19a8aef0b720a64232410b8a3a05e408581231d822802091c12302aa27ea091c10b02f2048c6d48a0102b60592091c1650b5e05e40ac92051401042e0c08a0113621c444fe812313f606242c9810b02c906264d8818114024ecc3ae8655024627ec38889fd02ca16bc01093a921ca276c3b089e6830300840b2812313f616bc0bc83290c824eea091c17905a228042a089b11f0a048c4ed818113ce46fc254839d03120f2426c8e20831305e43208622830305e432085ed02ca16c40109117098203d41cc833b0bfa260a091c17905a2280432089b11f7227f42db8123073205da0bec6c7004105e64e6817913620a648f5851c82f314742dc8165139a05e473c85cf08ca28043a1832f212617b40f88325056a0c6410d93410a5244520bcc299139905de260802082cf07a46ab4165813a05dc0b28a0102ce273449c851d01ea019c4fd86410fb105de4fe81651402059c4e689170a3a24e476089b11a661c943a292c082cf24e428e816713fa395404e80f482cf147449c8917094a27ec0b28a010b220d7415182930042439481c89e70952276c2488ddc82cb14749748938821717d44ed86110eba19540af810b13cd056e1aa875d0caa14d42f787cb02be279c28e876113b6164c9978e2e82b327f4381851c82ab0d543ab872306ca0082020c20d0081039e6d08fe480ff44dc03f939701cd050e7988f2082530a4c0ec8f31253103d60a1812901ea003454940f5802203d44df4011829a0554549815b002229e44df8129004240e454681dd0532163416487430d7e1754393843f0a950046094815900222a320acc155152605640adcec114c5056601089bf02aa2a4c094880903ba0a6434e8c830e862a3c2e789570b2a16d429e4155804204a40aa9039151905566b589be829b099401041298042053409441358532350a094c1551526050c758860311c2202409a8129151d05560a68a150286) (ReplayFast.packedGroup 6 0x67c2178900832b027c40982e70d9e1ccc0ca885902be222c8138898832b027c08484ff10dd033604f8089010e226406686d903e2417a066c09f019a1ff40ca881305c640dc419419585c6027c41987df032a1ebc4418085010e3a848d886cb03a61b6472582c6832b027c04280870fbe06546168812832b08cc04e40cd813e1f7c04f8883010206543d781c51026008427e8859014a41cc7ad81630236044c06641c5813e0b8c41981c5058d065604f82e31066020c043928520fe1afa04fc2e3013e065404e8195010a08fc177879d16ce1e6211fc1950f3e20040428087185a1eea115d05f105d065603c8020813f027c0ca8505045506562f6863f279206544f0823f06d50656178808901060cb48f9824b1942091c659863f01020654293819f041a329c13f849f00f20bb20cac08301120bc4346832d23e6091c65981950356148471b8cc50b96331a178c32d23e6092c123808501060bc464a8c8f05ee44d41068c9085ef06ac0cf863f044a0e4c70c852685e317b431f93c9047f0e4427891c6813f0b8c04f863f0a0a149a04fc14d045a148417d84c305ee027c11f82f109fe1484042904b103e2d9c40242fb82d205cc82583d3010a020c0438c930d1a39642e48c91193a15a464b840d19350bde9c191f2813f027c3dd823f0f3247cc19382f70f69027e31f85ed010e1fbc17d879f0f3a027c3d542fb85f62004177c2ef20f10bee042808718590bde0428083010e40ec3578f1106210bc6041808710321e8481d82efa65a3d1a176c5ed003a4f24176883b10d2217c4269027073a480a176c089010e13fc41c884f235e2152171c1ad05c50bae043808920be2262173cea10fbd0b8e1118089010e1f7c44c82e310263a843ea86ce85c722641958883013a21c43fe85fd02c602140448083010e16e427e919d10b20cbc0528729063a27dc64e42c789fa216215fc57525d50736084802082ab49fc0aa41938aaa14720bcc4fd122504262618193035e3ac47458079004e0424182800f06a628a461d8de7039a00a449588d7080605e20e6c35314521a6c6264109832613040d78e8b00f2009c2f881090f2a0afc1d9838b0c0e19642cc8525032f06b42544109833a0cb474b89e902261fd401784c10276449408480a51b6600920c9c4c102260cb474b89e91d62009c0c981a91af9064e1968013019a0e2c7a685e70fee065c3d441798bfa289a03cc4c11d62130c0138603190e0e2c0898223065a3a5c4f481af0be20b1c31f92bb0552033449f81cd0f2e01e40bc819285bf3b4c48942c7865a43dc0d788470c450b1668d8c3f027a37ea15ec3031bf906be26184c10d8e06ba012cf5904bd008e0128023055103360178d1d1af5009e2f8860b004e3a0c064925503d9009e75880c9057a182c2f882c7019a009c2f540cd858a13041d589e50986044c30585f1005e072c16284c105be056c06691010812102c18393f085c305cc12a40cd85be056c15e860b124a0b1436384c113ca0eac2618113005e0b1c16f80c902b60af430585f1026613240e6860b065a0c1c74682e1063e03340b782550b362ff4424912685c30d5c7a78ee718210b7e26182c701920af48608027058a1b1c30585f1121a07346568395211605bc2878a44858f0b1433a8131057a17c43fa93b708090b1626180c9057a182c2f890c1058a072c163853f1eee1302162c2c5058f0b1c2d880c9057a17c4818900e858b03240ad8599058a444c60c42c581920b1c0ad85b105be166488982e105ea0c1c073893705890b862e08d490d310b7e2f8860b057a032416385b11ffe498c26042c7858e130419681d7057a182c26a910907164d9c38e90c0858f0cb40eb80c9057a182c2f88131098201547bb83cd1ca200ba0adc2c7019316bc26082bd065a4304064855303ae056a163c2bd0c1617c4163812f0fea0be417781cb1c690b1e65a82bd0be2182c26093b709863ddc11192b71d6a34840e6879724c60b1c314861d081243048ee8e9d05be4b4c12a42df84463662163c32d0be2182c26192b709824edc15e8f7704463ad469081cd23e6366412b42bda76e0af2162c59916110af626182b702d2344427c42a9a57600ba150c20f1ac1089e113809c851b015c025841c8413082431e8f870ce90a265bb86328503181c7894209840e082400b8fd884fb0fc4801426b837e09aa137c2e3245909b686c91828417082c6cb86f90249094e19d811c8463155c2ce4127a72e049a111c641065606b4111802082033ec40809216845f13fc58542299f763f1412f42238bda13042618169021218ca10fc66f20c107f692492c083f7380442d41f99ad614720f5c29911e50746149829912dd05de14992f0824f444c26240f59e4203d2081d0cb0a3902b6028807b0206236476088c7055e02b407a802109fa23743d984c1098649ec44f8399020a238c75288e68207014405680f50efe040c14c81770052125401085d5098613043a2810507320b7c83e88e28207040c1ae80ad01ea231c09383530a2a38520bbc0ad01ea13f401086c711b9040e05680f5020600a424a8eb2820701ec30181030a0202b4267840902ed040e03d81030052165447285fb03a1040e1f7805106ba1dfc8a988c703d6040c16f88e283d702b401041d180f6165c471807b0b2a3ccc47240ad815a01ec31f85ed1e4d)) (q (ReplayFast.packedGroup 6 0xac08881090da904460158111020a130c36a4111833e04444bf92df05921afc76286b50db208f40908e9b04360cbc3c8402b835229d40cf8aa9036603b4015907315ee041405487390e7a1af436f8eab06c23e3451b402b8366067c01541b3835229d40cf928b0f5a19120d4c19f15520cd42d4936112fd068639c876d24662d8a0cfc1ad034229d404e819f209506860d68aed13c606a457b81a102be13f456e41a992fe3af457b41a185623a14076419f8a1e14440b1809503523762059c1e9016504560d981a1022a2bec1c9906881eb1da407a810a830b11fc38b41798c1a3e2a065c185033d028e05189aa809b088460f4041904201040268abb03b605e455f83550eae3b1411c822d0bde14d405c81e51396074c0f18f2114c20ad4065422d845a2ae211cc1db045a057c55c422d939605e46b58abe82f3013455d822d004205e455c863f04722a7c2f681db1cee2af45418aaa8473272c53082b1004205e455c81dd22c62af20bcc04d157616440bc41db847e08e455c8967009a2aec02082a30526076c4e581e9074231cc6a585950d420be41258a9e847f08e455c896722ee2afa11cc96704723c5455f4239809a091c55d422b8a6a4942026c5bb009905e602080658c0a216a026c0651572013455f8179003a00820bcc96702f2298496082390e8505e60bc896705260c9c1158abc82f3010415a832502f242ac3b5876d0ede07c43928655157a185c1458065157216bc0268abf0bf6159c0208533258e170410d825b04ae31dc2b58831042208fc54f8fbd07ee31a211fc5af170a165c7378c6a82f30c9455e822b04ce05e2115c041056a185a0bcc04105960c2415a832f157a14cc092821b0b4e1ccc3b79155030e0d0436981f10e86206c06cc5cd00eb03642358178809b0104165881b06aa394c3ae832f0caa013418482b500ea259c0928ab7157901d68f08187021e4a44133829708d608ac1a0404d86aa1d7432a804d2582259a026ca6106aa1d5c36580651572272c8688f2f03a6041402680b880cb15042b3823f00ca01d211fc5fb0b76016485540658b76019411f85cc80cb16ec03285cf047f0b1c3a1406588d6061c02085fb0b760b2c40d826701b205e43698341047e1afc0328df30e5e0b1e391921f139501961068064847f17ec2dd852b0e4e1cb48e48852808308fc54f81231576010455f85ed05be2ae429580210c7e0b1c2dd8a57155639dc356896685bf048c55d8a1f03ee0b7c5558123157608fc54f82f30e8a1c943628a1f0bfe12447a485010b7615b42b785db07aa0b4e8ea82d285bf048c55d815f12ce287c77c89ca858f048c55d8a1f04a62982020ca1f13960abc11f81231576183402041238246003c55f412382460082125d33511dd048e2f68247157218fc55e8a1f0bfa08fc54f852d0b72295c555824b12ce048c896424b8b6239dc65186c2848f3c64010423f801e2afc0068ab9047e230c55f423f847e2aec116c22d004108fe55c8a1f0c42272a11ccec526aa272a032cf21139501063e68ab90ace2afc2cf922f0eae3b1416081d31d7e14a455e85b70082019211bd1c3135107960f29199017108ae3698178829717c474188851d521312040c081029507160408ef6833f02047704195810219e20c5c0811e0105e6040867682430d7c55440cd938e24cc14a8e790a39032e3e28dd4813f37bc8b48df6813720fc102409197ea0e744c7408990b60082043c32723e50216042823904762ea2042cb89046e2e2a041c18b1b9901d655c8f37157500a6014892102f201d44938d03005224ac053809d0c3e383c6f64075805224ac028815f115e027403a4029805206b447c407b9e4202b203acebd015900a6014807b0f5a00a403d832706ba191416f8075013900a619a805105622c7445780290b52244a014c051066a0ac458e88af1c5a3e0c14c8eb71dda074c11a86dd124e13fc7d48655123a0eec6a180288103020c0448855013e1d5c04084ff10d102060488089013602041ae800f010a021c39186cb09820e64090854307a614a42ed860906261de440740838122026c04190cd204d020e04d808106ba18340428083010e0d543ab86b10d9640ec18887ab101e16c4065864502c602945b2912a8197026c0408085010e0d543ab86cb0622203c04186b12076067c3d5409181220f4c04d80810bea16ec14c8ec88123026c044888901020d740078085010e0d543ab86cb0622203c15a85dc8103026c04086110bea026a045c0270041020606580810eae024404d82d11112022c3ab809126fe21f427e815f10a9022e3ab808b012307c40e2408b81360b443ab86b10106021c44487ab0482074c05c86cb0136022c0484081819621c43ab808103e2409c3658091832a1472040c0890102022428e40818eae03342f7822b047e38c43d58081163221f2040c09b0c1a020427e809110a908fe3ab86b10106021c824422b8d960656750880e819b2224044c09b0112021c810835481970224043809f0eae07c4115409f86aa026e04d86af0e32027c175409b813e026c3d782e320f220ca04dc09f010a020c043819502c6226404d8c930d1a27dc2dc8c9c8137027c0ca82e311320714399876f019a0cb441980810136412c28085070a12402406587fd044a495a0e2c089010e417a0cfc0a50102058c0d5868d13c2) (q (ReplayFast.packedGroup 6 0x28c5df40cd8bde17c42038f888147015c01f85ef0c5e17c431681e9005a405c1e884550049001601f85ef0bda2eac5a78bc70b42166c206856717822f1405182110009031e32d86eb1891028e01f8bab01aa18bc313862d050e028c5e4828908ee04fc80a40bd88022f4a057c039006e2e3a051c053280902462dc8a9a808f056417a403f812200fc2f180470bbe3cf41b68090808f011c0518579199202bc09b803f0be20b7409880bd171a41849fe40bd814617bc2f681d30b4200fc317809105ba03a402380a30aea2f240988133015e07fc13c85ed0be218b415281d71c260ee417a8bc50b72351a057c0a3008e00fc0ff827903e6024414585ef0bda02f40978133026200a402880af03ba074c024878f05ea0ee42d040bd808e028c2bc8cc8815f3d2c01440a381460242054c5ef0bda07a405e403f815202442f8803e815317bc05481e9012217b42f88303171a3da402482d11cae138c5e240a98152024414f829d0fea17c405780c71c260082057c0910fea06746d940a9812217bc2f685a101470de45e34091815e028c0548da10c5a18bc46a8f5d0bda011c2f785e104f650947f88fa5099a3f1c0488f63246102be0518da1008e17b417f8bbd0bde178431786270c5a003c51480af208e3d947e340a99eba17b417f85ef03d22e34732892d206a0cdc5de40a38bbe178c2f68f3b04f609e474640918bda17bc01585a117c62d7c3268116808f17bc2f6859b008d01e62f785f10fca247a023c0470bda17046a48bea808f17045f580790b7617045f585ef008e022e2dc8b36808f29345cb828b008d01e62f885c117d62c9414585ef0b7616e428e8b3724fe17d43c489a1091a13fc58887971bd645ea019cf6916e100ae015814d00f200cc010808b13be00ac2f68f450f82255c72140798066022c015807901223b045524091812200ac2f680331e8a008403c8817014613f44ab8a9c80f300cc045811100f229c4010802b02b6027203cc021006602a401580cd00f2010c0764079815200ac0e9908d00f1044671681d3004200cc04580a9005607740ec80ed211a056c4bd40a3805600cc0458ae9004202a405180ed019b04e472340a38216028c55081dd18e21d0c4cb90ec814700cc16580cc806702440198aa1022200ac0518123024203b42c8809709fa2a72090c1110066028c09189c7143a048452f87bf0d7248b408489628243044401980a30242048a051c0330fcd01e60ee80ec8067028c01983370056008408582af00f22c744bb40a380660cdc8a982991d6e1b7432a85170ba900ce0e68947014600cc4d54111811628cc08880ed01222a940108109066e022c4bd927d13bd0446045802124f643ea066c02b1d8228ba045c08b04a6022c06680a9005604444aa8c85225e258a088c08b015200ac088832523e60732088c2cb015200ac08e92051d85022e066802b0222022c11189628117033404581111c2e2552088c0a9005617b472e802b0c7e0732045c0cd015200ac2f68c8501ca258c50e90450c7e022a072c5bb01c30a6464040cd8b761e0c054802b0222321407085bb019a287415a92c10e861d043588e4f249e464c10d80e4822303840668d750b7600ac35692c10526076405187430e8a1d0476286a31c9e4d5416093572326297c15681f3065e48ea070c0e10b7617ec01589bb01fe088c4e340ff852a4e52070c0a9005632146ba89c6819b17ec0fb85bb25821d143a086c50e4a393c43c856f22aa176c1ea850105a502a60668091138e0a6406680a90122271c070851d0b723e3423240a9819a147406689ab0122271c3188629015203b4423849d126502a606689ab012203344e392b30ed607c405480e1819a02444e38299019a02444e389bb0a3a0cd42dc8464819b02443188629022203b442380cd12c62a9c0708ebd14bd038608880ed0b5a02440668a9d0c6218a442384ff0302076a066c631022203b42d68629108e03fc27f80cd037625d2066c63100560444076829501fe13f42d68629108e02440ec82a3019a13740518c6d01c21f642ab85c115e6356207fc6310c5204440768847005616b456d89730b720a548f580a301fe0ad430b822b15b1044608880910c6205544b181e1154e16e497790cb055a1764158871f0342297a0aac111006625f42dc8ab3267103860fd8624819b25dc5718aa101c20332088c5b102222b8c08885b1012207748e687230e8616e461390ed197504460a6802a819b02747864091844600aa031d2c9021500ae015806301da0d543ab872303e20334081851d0bea442c8a689d9012223c47d340cd80560444031c02b00c603342a083550eae3b140aa80b903a63c3c86882c10146176c0d683550ebe1b7c3ae86550eae07c40bb85b90f860dd42d28439153905de553903714e50556015806302be06b41aa81771cf225f436d8aa6819b06b406685ef0b5e0cb428e864306ea271a031c1cd02aa03b401583550eae3b140318021013a49ec05c906d1e19018e015806306aa1d5c358802102aa03b42f787c112661474721809d078226ec1ad8751043a419c0e98d230482024c673406382aa03b4010802b014617e4308875d0eaa195472780630326042a031cf0f0322018a0aac02b033e0d543aa8e4f0eba19540aa897d0aaa25da0cfc08b11850486084809c822335ac076402b93c6) (ReplayFast.packedGroup 6 0x11e0238fbb0009011e01b80050c5e189c316815102b900f601b800502a6038c01f85ef0c5e17b4316803d008a08a47dd8ee7060e2424231841917cd011601b8cc1000900f601e8037000a054c02386ef008a25a2023c03d006e00147c88153007e177c317862d00f23e3c267825f04ae12241418cc2808b00142ef8edb0ddd00f62da8501232900de0d18005178e104400280e30bbe01dc26a402587fa00aa00dc0f10195001602380370ace006c002803f0bde18bc2f6862d007a07a412d805300ae2d645a48b4f16962d7c2d083ef008a009403083e716a901861cc83d5083900961f78b5327a64f545aa8b5b16ae0e240128149168501162b385ed06060b2c60f869f0dea172c5b085730089015e316803f0c5e17bc0f4825b005a17b42f8821117462e9c2d08057026e087c5b9813f1749015e2b38057173e4f3432d86eb04c60f9c5d040578bde17c402b4053808e18b401f862f0bde006c01e81e904b600b401b80050bda17c45da8b4d17522e6c5d58b6d177216840298baf00af0294a0040538ace00fc2f683e7176211a413190150de604dc32783030596307a023c005007e17bc02381e903820924119901700ae014c0308bb5169a2dac5d78b7508820ffc3f8813f176d018602381c1202e014c02b80310bde07a41198249006e006c00285ed00c208445d18b69173e2dcc5d3900308820ffc1d287f1174204fc2e5857317d1018600280470492070480b8057006217bc0f48233006e17b45ac8b3f16a6172c801844116be2d841d2857316a9011e00d803c808b2d549118263280d00f601e8045008e2d1a022c21305d100f601f8b4d008a2e2a01bc0050bda17bc2cd8be3007e2ee42e585c117d5006e01f85ef0bda006c2cd90bf16be2ee4051803f0bde18bc31681bf01d9006e00d800500c2020401e801b000a17bc0f480370aea028a01bc5ef03d200da040c01b000a15e42c08be30b962faa01ec01b000a00f4030cb5f0aea2d842e58b58807b006c002803d17ae2f742ba85cb17bd00f600d800500c215d41d3802b083e00f405140618466006c2b380050bde17842ef85ed0b0a16841f78061010202145ea82630dda199c801821316de09ac5cc40858b96006a040c03f16da17b45f28bcf04d211dc80a8081026e2f0c18182d905ba2f2c0c18b8080c300f401bc03704262e4a01bc5cb04262e6200dc567000a00fc317862d17722ed45a685790aea035c5d88bbb07f202bc01b8b6b0036095c8238bab0cd60b745d68b7d04ea060c040876300c22eba00dc03f000a159c5a68bb90af22ec42ba8bbb176a00dc5b580af1716375c2f785ed00063da417a8bab086a02140498baf27aa2ecc7b687750dda2ea4783801a8127016c06b803f0bda098c80a8efd026e0c0c16c82dd0b7a2eb45be818303150216002803f176a2d345d883f90056159c20e93d517663db41c486ed0dfa4ba42154037807e2ee45da80d7015e2e2c01b83f90bde18bc2f685f10c5a024c12f80031ed20bd421a8e3d0132021413f81150041026604c82b90cd102be01f85ef0bda00f4a02826b03d22ebc0188b6b046609f2030d3d5176500f602b9404800b177c4288005007a03445ca403d815e001401f803d00c2084c0224061807e2e2c023c211170d01161078b9a807b0014030803d015e02f406681210826011402380eb19ed011e142841307de00fc317862d04ae031c32d81110bde17b4316818d19863da40238002818f104c37580c707de2e446248b8e818f1bac1f7803f04262ec46248bae817b02bc002803f01d2159c99040af807a17b42f78b5f0b3601849fc86751e0a2d3a030c0050bde17b42d08b5f172e2f9c05e8132807b02bc2b38005019a00f41f78061168e2e5c5c88b95082601145c780c7022300fc5c580d50bda08440388b87026e04f45c6830305ba2dea030c03d07de03340578567007e177c0888b4d16be2d445aa841300c22d4c1c1820d169215d45b0847707b23bf4267803f169a11f408b9119167e063c66193f904021a6c33a411788fa18b40bf8b4501d6148427884af27f205cc2304111819a00fc098803d007e04442098116822302bc066803d01a200fc210811104262eba088c3ef0ace00fc1098bad041e2eac5cd85751776044413a8477007e020480a8183027e2df45ba80f90e61034601f8b5b04262eda01ec0cd000a17bc2f6802b025e3234015803f0bde17c40998b4d16a22d54133806107e62d4c1e4844708aa10d45ab8b3f08de00f4068823b0eca061c7388b5c826700ac01f83fb0263084c5d8412f968e2e441fd8b94819b02bc06685ef0bda49da066cb5f17ce0f9c05ec62f0c4e18b401580bd019a0154091c10d02b904865cb803f022f084c5dc4111822205cc0868b74822300fc06a80cf16d502be002803f26420442022c0af16a601145a3411196be03a65dc80a384262e5a002c0a301d200fc2f7862f0c4e18b4002840d16be2ee4088815d277e08445d3411181d2001420693fa800b03a4002842081db40940f44083829e087a002c5ed0bde00142cd81e901d200fc2f085df0c5e18b407683030cea0b742c7808304b648c4290870502d613e2076c5ed0bde00142cd80e9029219d2012c5ef03d200fc31785f10c5a04341ed8b410de2087c80d8e87026e009412c816f168903a65bf802b16be02f45f34005800a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0594029801e00a206dc00f01b50606007823482ff003c5ec417d801e4d320bcc00f160d05de0078df482e7003c514416b801e22320aec00f26a5056e00787e082b3003c5344155801e2c020a9c00f130d050e00789ee827f003c58a4135801e2ad2098c00f13a9048e00789c4821f003c4db410d801e27e207bc00f15a103d60078b2881e7003c52e40dd801e226a065c00f133103260078970818f003c4d240b9801e1ec204fc00f14a1025e0078a9a812b003c540408b801e2582042c00f143501fe0078a8a80f3003c40a4077801e254203ac00f128100de01d8109001e14744d28075025e07843d28a9b0526416401b81430e8617540d6843f07fe008407b8b1480eb06b40078b35004213f481c8b15078641bc04b871b022601e48334069801e16e44d240658b5a0ec406e40538b76022a00fd047040e1be400f401585260a644b6401185322512007c0530042005400881ad02a6003a00ac01100ca02e40e98069002a4b9c2da90f106aa1d7432a82930baa4b6c97487570d62110c588401580d2019400880b903a600540d685f512de074434b810f03e61c2c4d0401580d200441aa875d0caa0dd438187c3091a06b44b68593002a4bea034c065002202e40e983550eba1954015806900ea0dd43b081ad12c901d600880b90056074c1aa875d0caa261428e813521a225bc3d2895e80d300ac1aa875d0caa1a9414992e91a86086403781a712210196008815f002216b40328081001d019603285ab00210196008860d00ca39341c383c500d215343fa80c680d300442d6855f232217943fa80691a29019643280110b5a183403f8081060e40740e980110b5a0d543ae86550eae3b143059005013e079c4319189010a12342a780cb055a0b043e1851c80a7014c00880650d8e01dc3058c4b03110196363806480a7004481c801100a60196064807680a7004405c92550fea014c03b901d1da21f22029d039002301d4029887100ca01d409f80110a3a025454a401180ca01d402981ad01ea0254079801081eb03cc085409586aa1d5c3658ec521a20434784406580ea06b41aa87551c9e1d7432a87571d8a02740aa80f50aaa04fc28e93551339014e03a81ad00ca01d4029817d1211014e09f805300ea01940988a950c1a048c1978095166e30f4825412386aa1d5472792ff0c75014e1aa87551c9e014c0ac409582c602544118729044e48542f489f704063f1a029c3550eaa393c3ae8655254a39e43e18053024505662fa813f0c1a30e439a8501209621ea091c13f024504c609f8a5506760acc32b8131166d055609f8a9525d2257203ac60d000601d41aa87551c9e1d7432a813f02b20554564407580ea05662fa800f06aa1d7c36f82990ca63d0c19780bf02b101d62fa800f06aa1d54727875d0caa1d5c76282cb027e2b244138aaf139e39e43818f7f0f861cd4952828f0ec22b1c560818700ea00ac0d386d311e60d041a78f25157204141904159827e2a541ba8a6482af009c00141558f8639e402992a482a7057c582414d864e20dc7e4414786720cf44dc413f86aa1d5c0f881f90b724c1485188968273266c75e8a0282670e6c0154131a462201c33a412f825e281c09c8acb02622a5c8d585a9026504c63d68130827306b409c81ad039904e6099809d152d04ce4cf8a071d7a2cea097c549161e13fc0978b228263073404e412f965e130c26093b7020a281c09786b91e4a2a5c193816320961ca42418d11071a0aec883831f0356338a097ca071e221eb49c08a9702ae06b49be8aca825716e41af91510db21b742eb81f10caa1742091c1230b7217d44a68a7b21ae407a091c5b90bea435c27e83591479048623982cd0255039e07382230b41045e14c8116823305448894117a6323ada08ac2e5083a00aa088c5cb2391043608c8f20820307c4391852d0692442a07bc6c700550016002810081e3001452040ed800a15da074c0050fdd038e002857e81a3001495b40cd800a4f22065c0052229031e0028d22817b001494e40af800a3d12054c00517e1029600281ca814700147bb409f800a3a0a04cc0050c65006600285ea802f005c00c853e81270014305934f0bd50216015855d1476027c29b853508ad02060028b1880f3001486381e70b3e070c71440779d6201e4015800f00ee147402884eb0c2a1d7432a87c3035a018a03bc07703a6099479682c880f349ec032407780ca02e403b80f71a7a4f8458640779f460082032c00f034a06b4168860d241616840bc40618b8231a2021c1dd008501760d3802080af139c01540538516123428081de808f12440154045873e00aa01fc59700c900f60028e76806f07746384033894e001601e80050c5e189c3168f530246001401980450bbe13ba019c005028e00142f08033008a011c20885df0bda17bc01f862d0832166c2c7805d006e18bc7dd846304be000c104890905ba02a2023c03d000a18bc313862d1ea6048a01bc0450066001401f8417082a00da01ec5ef0bda32340198be9007e2edc0028be70832172c5f0403797d62ee42e58be28067001401b8f910066043401e8037000a00fc2f7862f0bda18b45ca8f691f2a097a019c045007a00dc00285df008e10447788005007e17bc31785ed0c5a3eec7a9825f0065011e0028f530c5a00fc317804704be00f42f785ed0065) (ReplayFast.packedGroup 6 0x3c053803680af07dc167402980020722013c0010041008e3a1874103e2393c06e40198a0a3bac279401380e6050a001c4ff026900060848001035e008c0098019000600a40318057001e009c1cc84c5020a3fdc296803680c703dc065405781ee042a014c1b10b4201da013c0f7004d008e0148023035e13042238e7109e5000e00080190212000a014c001002600a408480570262019496e807480af000400c84c10732130c08281af201e003c0098eb1007a0a04042826d030100a601181af032d008e758800100260c0c0118dfc804f042c04b80ca8047000400c81af0b410066261927b098200047588019035e004c2ac855b00460af40be816506020622011c001035e004c0118178803300040d7802700261fd48f7817909523ac400c8029024e0c0c1624027835a00040d780191d624aac014801306a60c140b991131899008e18181648033004c34d40018986004c3018eb1190e00640008223276e0bf403e874901a216742bc81090546304200cceb10c06088c0098c870982102417e87488003000475890390c06004c1f640019d62180c11180130fb2164429a82810c5218fc26191210abe008c00040138032046c0098019078e131200cc4c30226004c26083b30fea1f22009c02700f2088c03180190fa21e9c4148013219e3894405401980f2015c2608fd109860154049801880af018c03c8223011a273c013893b1e8e1b7432a84c3013a14744e0805701821c7409c408d80c6130c03c8223020a009c046809d011e0a8c75680a502cd023e04680a10c16009c0a584c300f2130402a809d00c6088c08282a31d5a02946a5861b0032026438e808f0ca102967568e652746031a050c4c300f2130402a862b02e23b3400c871d071e1674363813a811b130c03c808d01271c740ba860b10b6009c8f9859d011f1b1c2d9408d80f213047e884c300aa0066305801880c7018c296808d0a39006600c80930716347a046c0630bb6130c08282c30d7e1c9c29684c107320faa031c02703d2023426180790982088c30582a30fea028404780570e3a0e3c29f80a500c6444c2ce8c1880c7023401380790446023c28e86c7021613f486284b71269015e3058057144a006202bc07909820284028810b09860154305805700320adc68f89570316018c0a28dfa81434ef4339840901e1023e261810518fd023603c84c10c1618fc42d8fd1011a051428289ea811b009c03c863f03d2130c08984c10c16143402a83990446041436380e922220a8c050808d011e02ec7ee85470f361ef464f87b681430ebc68f80a880f3055c26084c302d2028403c80ab07564d7a055c079098605a493284f880f3130c01e8027022606b4050839900f23ac401486c7015605fc02b80af0b3239c407b8e3e814305a427a4079801e01e40b58bd102b501de18180b280cb043c19b8130807b00f43ee401f832200f4193801f02a60a8c0bb80c90172000c2d680a10a6a01940698d1d056a063c03b82ff062a045a069c03d032203240bb80d3065e01a61af86dd0caa01a42e740d3807a064415181770192034c03b82ff022f0cdc6dc40d3864e0c6401e81910eea034a032ced100c9028601e8327032203240bb81811f060284197819300ed007e00f8181007a064406482a30282000c17f816305320c9c0a681170576066c3ba903d0639066e9d58c110b263c0c73980471b79045e18d831f065e411c9d581170b26011a0a0c2b5007a06440648299006e0c9c0a0812a803f00f40c880c9003e01dc15a83271f060506197928c803f159c0c882cb03ee007c0a04191835a06420c9c2b5063242fc0694191807a02720c7cccd106e158a01ec16309ea07340d68013031e06ac01e418f864e0c74112887f0a0e13d201ec1cd035a00f42838ce3031d00f601e81cc831f0cbc01b8163064e0c7c2f385e9056a13e427a84270722063c7b19253050a163c0c0418f864e0c7c18e819b0555063614c8134807b00f40b1852309e9021604282c281030204309418b87560ebc25441899bf20c120bec3bb137905960b2852118ba13ca0b2cdfd272e310c0798e0280cf245c033407187de01c209fc3ef07ad00ae1fa802a825f0fec015412387fe00aa036c06d00550436200802a80df01bc01540ff89c200aa07bc495005503d61f9802a81e7100c01540818a8214ea039c4ff0219019e039803702460434079813100ce13fc00781430b5a02040104073806e048c0798131035a01cc01b40f381fe0cd42ec824280e705f40b28917024603cc08784fd02861b1c01584950b9a1d0c0f88b63258e169c00781810a52182403940f385660cec0e340dda682408c39a4017802e0062063c1d912b9027e4e88ac714ce3a9c566409784de027a042c2b1055e021201bc0f50212025c01b80f7018e0a541af86d71c9e464c0c086dd0caa1b64762812f027e03d406e8d430056243426180af020a3de40794097806e03dc1978335066e025c05f80f2825f00dc07b812f066a1f7404b412f81ea04bc93d800e825f00dc07b80c7052a0d7c36c8c730a3903d601b80f70312031c07a80f3025e025c0108291006e03dc19b835f04e21b6207ac189018e03d401b80f709fe04fc0e78097066a00dc0da80f6831303d4097851d006e03dc04b83350b5213fc09f412f8f5a0082007c00f025d024600780908167)) (q (ReplayFast.packedGroup 6 0x2ba04fcc4f1b2200b410880d11b91018e02e800880a706dc0dc901b1829013e602810d1a4900be0868d94803f007c020402d989e0a846c8401f808a04cc04a401781420082003c00100123d4c00f8009000e005c610803718c630cc106802d1829005e00f8009002e001c06780831cd23194145800d00a6018c0ee804e802f003400b401f801200dc00f81510d2602d40008f9b094603f410280e301f2332200fc009000e0004006802f006e027c041809d04f24efc00f9047014a18a4315807701a6097200fc037013e09e4059832d006e0b6416a80a70106007a04fc2791b36081405384a28027004c04f40118026004200ac0130029021e00981468007021c00140f7802608da078c0131b5503be3ec800281bb004c0f540db8026380206ac0131d59034e0098fa481a3004c12840cf80263682065c0131ba503260098de0818f004c8d940c18e96000a00ec01d000502f600989528177004c73240b980263c2a05bc01313fd02ce00982a6815f47cc00140ab93da000a054c0130f71029e17c8002814b187400140a38c36000a050c63f0005027630080028083004c020409b8026272204bc013156102560098aae8127004c4764091802623ca047c01313a1023600989ce8117004c47a408980262b1a042c5910005020e2ca800280ff004c4a2407d802626a203cc013144501de00982a280eb004c17e40718b2e000a035c0131261019e009896a80ab004c450403f80262592018c01314cd00be00693bf182a30cc63180770006165485f82e0802f00dc000814f043e019c6b440078006005c003401f884a000c00982791f4a0a8c0ff860510b6015405182a90bba038c33780fb208621148ff4017800600c400480370b2e165401f806b05f2005c9df90bf1b2e0b7416c801f1aa6369c6e2802f0092049412a80ad02de34c200fc279003e0812017cddb027a344a00bc003002600dc03582f90b2a165c30c8d771b3a36ac038813d0002342c8fd84a301f20b5c00b802e80e3000c009803700d60be402885970c32034469f81dd1f0223ca035c013006e053c17e403f806200240358003041e16542cb803f00e217543a18723020501c63c589b2807f000c0098597006e0be40288001043e00fc6cc8d5280d7083c018804f8b1a440a018c2110061001e000800680970224001403f800600dc17c806b0c7e00fc10f85271ace04f468380f909924c6c08a4039802600dc3c9802680630004004804b0006002401c8055006203541458037042635a469f86190b2a102415f8ef3217e365c1038d671ac6357c6a280a305960b7404d8d0701de04f40c181c4807300c4027803880bb053c01b40398006035401b82131ad234fc6b0859526d200e46b382071abe0b2c16e8d07027a060c76f8070809f0024025c05d094500c60048037001a020a016c0030c32165c0684009800601d403285970b2a01e403f808519be002467c803100962fe401681ed051a1204196821119ae42fc0bd90248097000c018807f00ea01942cb90ac806301fc01b80311f222fe2018c07f037e335c042821119bd00260428cdf00fe012c5fc8009037e084466b4009800601d4032859700fe012c5fc866f010a337c06a842700f208cc01b8cfb03da40cc018804f19de00246a6873f0cd2197c0388211027a335c3988cca8097000c03f807500ca165c02581ed000601d4032841119e211bc0458f0700fe01e41198595036e070466d8e7d00f9022e03a8065082233c420b8cef247e33ea042c003002601fc03a80650b2a42f466b8079049a09142cb80371e1633fc016808517f210445fe804b1d2a33c413d8db505f215a450c8cea810b004c001807f00f2093c004824d00ea094452580cf010a01c409b91f31b310216009800300ea01942cb807f005a16547858cff217a335c03c824519b606f412780091b4208cc32d865d0d52199c73e873f023e33e203fccd300fe337c001801300ea01942ca85970002018c78581dd00a633fa03fc0030516334c03c807500ca165401b8213041a2fe466b90bf1f2a095203ec5c119fd01e6009800300ea01942cb82a319be07a4669807780260a64732406580020194010407599fa33ec03a8cf1025e2fe4751807680eb004c03b8cfd00f22fe403e807500023dac66982131b42337a03ec001000633f42bc8cd70b2201dc03c8bf9071649148c0407980060e2c73680b71fde164400083ce80ef00dc67d8cef021a2fe473a807719be33f467d8cef021a2fe407a8cf11db2335c025820d19a501de677803719f604348b08bf8801b0034001407599f604340978cef1fde33c2039c0131d660102034c01305fa00da031c1c900c5019e6cf8037041e08346318fe71bb9018e0858eb300c50196222800280c7004c0018063006e0be4020805100ca03fc037863d18c1019600180130c7e3ee429384b313a1018e0098793006d00f600989a7241100ee00982a31b9500de0018fd1004d007e00084a28027088c001400f817a4c6a001c001007600dc0018013003e003c01e815502ba0a64095403d8b72000c009801f001e13fc04a8335031a1192009c0130007010400780028027003c009803d02c201fc27f80948027004c007c03700c6057c053800e80c7018c01e817700ca032406d806880cb00dc75e806680c700f40ac8063011602443c1406382be) (ReplayFast.packedGroup 6 0xcdc02b402b800200b4020802b006635d44ac4033802e000402085bb004a159c94581e91cae01dc14c930e805b000470b8040805716ec0128009005600b400080410b7600240ec894b0532037c1978335017e2562016c001008216ec2fd91db005a262c5218a8505220ad405880de805b00340008041008e3aca015c00100821e0c4c040258012009400080410ace487c3918743164a43b2012c0170072002401281070b7600ac074921f0e461d0c876800709fe024a015c02b0b7617ec01c80070012009408381dd015a01ec8ed86bf248e0152015c017019a16ec2fd8039000e0024012810703ba00ac056807b23b61afc0498727033100ae2dd80390012077415a80b10ff1009682a8008804701bc00dc01b01724f94634401b9bc63e6461a400b8b3a0192004c009122e0382004c00b0012003e04180648013023c004806b00160034356808c80170004004806b001602341498065010a023c03b8041110e1d143a086a31c9e4554280800f042e03dc003805101fe00947af802c801f0024035800b011a0194042808f0526221c3a286a3001e1c941078c770a39003e004806b001602341498065010a086410a806f01ee001c028400b80020104022800900d6031c2a587230e861cac353854103d201dc1498d55043203cc2ea4009801600240328085011e17ec2dd851d0a66173c3a287410e4a393c43c8e1b0c6e01f41ea850122010026000808d0016010428e8009008a442c391874310cd002628e808d0002002c02080650012020c2dc832d011e173c3a18723033200cc04d400b801e002c002808e8017002c046400f80ca0214047832d0035002e149806b00ca159c2a0859d001617ec2dd80592156021c196800f0a39006e00085af00ca01c42b38041001616ec01e85c1000e014401a806f01fe31a2007c5bb0bf63cdc295829901520a4c035829b051e0a2c007846b032a1bd400d80230e5e15ac0888a09071204fa011c5bb020207d42d8809a803714ac3a187450e461c940888852801f000402082db0b9a026c3a185b103e9002e0008299011e16ec2fd80a9052601ac020828f06120c94005807d000e0ad4028800f005614ac79b80592326061c1a0851d0da6008c06c400f864a019403885af00de03fc01a806080170a6404785bb052601ac14d828f059607dc034800f026e170428e805d001620ac0618cd91a1a11c400d403d807a0a64025401980ca00240028019002a01c420c841101aa014c05b804f0a4d014e002806500e2035400a84d1009f140479b404da37a0b2425d84bf1aaa3e846e5404b811e3e0c08e807c806f13fc04b402b85320232012c06b052600860378c34803f003407f4019998200da007c20b006d002e0a48036800f029c01b4005800200dc007800b0096020c66080850ace0f2404f81150af215c4003801f004a008401580771cd603c40678ccf04ee08cc13083910032311c6148a47009a0b2c16680051801006602f80f31c4638246d78e1d037a168c239804d00da0062015cc2f01e63722012cd9101e63072010c037000e012c0418cc10016021400783c9013e084462785cb18a5007e01b80070096020c660800b010a003c1e481150af231446c9801f0422372a00fc0370096020c660800f010a0f2404f80071c4e002c08a85791b2609cc7108c5101ae016c2368567051601dc73580f1019e333c6d882331c1606f41c88e1f0b46013400cc33f0ce1001e01b804b010633040058085001e0f2408a8579013e006400f8007024630d46118c6900ee39ac13b823318560e440de8c5f0af6210473e4007806e007c02580850106003c00c8cc100160f2408a8579013e001c6ed8c611b3a390473580f1019e333c037806d1b6e38440408391029238e4090804e803f012c041800b004a001c25e8072801f0004007801f09e5003e01b800f0002012c051844d013205b4010400f806e012c05180cd00ee000400580831982021408a857900a6003a010c4f5003f1414010400b800200dc02580850106002c07580c51982039c1e4802b00321c5c23c84a9030a39c40d3809d006e01d4041801f015e03fc0ea805117a213dc05640af806e31441088d9305b232a200fc083010a037403780ff18a1006614c801e801702bc01b804b214e020c2468cc1010a006400581e9016635540868c0e801700dc00c804b214e123404281e90166012c04180eb1ce2353c00584f281673e0405d4019809602cc042809d03d200dc0258083214e11ec8eb8579198202d40648149003102d607f8a768167012c0418e7123cd02be01b804b01460332052c06b020e015203dc07b00a1012e000804a813b0a64020404b813a012a050c06f17f62fcc07f80ca813f020c2b981850229018e0ec807e80a732c40f4402f80020102016c0c10041005e0008016805700b40178c3500563742017c0f5021a30c2016cc2f1b8e04bc6e5400f94ee003c01280f3182630bc1068c1c801f001c03984bd005900260518036800f009c0038063001200bc01b800101b604640078115014247ec9b38526801f02840528bff0a9a003a017c0010142027405280ef0ace00dc08c821f17fe045405785730af2027c0178c65184201d4076827300a60b2c0b482d718161a2c02740af806e0284077821f013a029408c81150af200b40178c21182a08346198077065a))) (q (q (ReplayFast.packedGroup 4 0x2b200fc0ff0045006600685670192006400f806f00c1004600d802d00720a440084039802e00cc00d8009005a00ac2dd80df007207644a1928b09fe252201cc01b00ca00ac03b804d001100ce00d8009005a16ec2fd8025006624b44a791db0522285c06f832f00720b041568822807316ec6204033803600ac0128009000e00cc197833501aa00ec08380388077019401280d500ee0024024804c8073002401a81d9017e4ee201ad1bd059100ce2dd85fb01be18e4148876b0eda22a47628725020e0b0c16485db2391006e016802b0b7617ec012800900660cbc00d80bb00f2001c048810724e5006e019832f005616ec0048039000e006c08380c90e8e464a019c02d005616ec004803300ca01dc01a807f00c60a4c0fe84bf097600ec2ac8d54806b00cc01585bb0012001c00d8107014a03240ec85cf0e8602fc762807a8037000403b800d0ace002401a81d303b2015407f806f003600640508c6914ee128c9754035801200d40fe8054806b000403b800d0ace03fc037801b0032028460b84a3203a431c0f74033805a00ac2dd80250012019c05d8079000e024408381fc805b16ec0128009055e07dc2e9802d1df2019a016c0091df2005c004811d0b760abc0fb85d3059600ac05e928b09fe00fa015c0010b760024020802b055e) (ReplayFast.packedGroup 3 0x5400c4003800a0024037802700ca02140088299003218f400e8077003e04a40ec82b1181e004c118800280430a640ec80348033002408380ff003a01dc00c401d804e00740024017802e0332000c0011231007e000898c8037000458f401380022a1a005c001002e019400d801f008200440058045010603a4009400b802e002400d8065003e004482c8005010603a40184005800a002a00fc0050016000403280410022020c01b401b8022001404440118002005c072801b004a0044066809509fe010200dc017216a004200ccce11d160082008c02b0b76159c00d8033001a0044003801901be0cbc19a801f017e)) (q (ReplayFast.packedGroup 2 0x2a002c001000600a400580090022003c002812d0036041c010899b002e08ba002c003025a2cac0d3892280070034000c027034e001403280850022000c009800102be243a000c011000a0194042800309fe0002009c0110012022c14c800100ca01dc45581d90099000e0028065010a0044001802f003a) (q (ReplayFast.packedGroup 1 0x294c76582af0bfa0cdc75b820f18f5004e001802f0036010c004400b8022009c001800b0012041c74c800109fe14143d680ab14f9003600180090086) (ReplayFast.packedGroup 0 0x40078003000a0044009800b001a022449180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29870 : (runProg 6 (evenMask 217) (s29870,get4 s29870 0) p29870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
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
  intro h20 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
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
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4371,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z961,(R Z5401 u90 90),Z961,Z961⟩,⟨Z1833,Z6756,Z1833,Z1833⟩,⟨(R u121 Z3046 121),(R (R Z7763 u28 28) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z194,Z4666,Z194,Z194⟩,⟨(R u71 Z1169 71),Z5540,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3417⟩,⟨⟨(R u65 Z427 65),Z4843,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1443 u90 90),Z5715,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,(R Z7167 u108 108),Z2401,Z2401⟩,Z3668⟩,⟨⟨(R u7 Z720 7),Z5258,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1654,Z6214,Z1654,Z1654⟩,⟨Z2658,(R Z7589 u28 28),Z2658,Z2658⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4432,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5436,Z1046,Z1046⟩,⟨(R Z1868 u108 108),Z6813,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z3120 u108 108),(R Z7808 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z291 78),Z4771,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1229 u84 84),Z5591,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2067,Z6953,Z2067,Z2067⟩,Z3509⟩,⟨⟨Z514,Z4887,Z514,Z514⟩,⟨(R Z1499 u125 125),(R Z5775 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u80 Z2489 80),(R Z7276 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3775⟩,⟨⟨(R u80 Z794 80),(R Z5303 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7628 u52 52) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4490,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5466,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1937,(R (R Z6844 u28 28) u108 108),Z1937,Z1937⟩,⟨(R u126 Z3303 126),(R Z7845 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4794 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5632,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z7017,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,Z3570⟩,⟨⟨(R u80 Z573 80),(R Z5206 u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1574,Z5958,Z1574,Z1574⟩,⟨Z2560,(R Z7497 u108 108),Z2560,Z2560⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R Z5334 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,(R Z6542 u28 28),Z1755,Z1755⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7695 u28 28) u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4568,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z5511,Z1129,Z1129⟩,⟨(R Z1975 u110 110),(R Z6874 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3355⟩,⟨⟨(R u71 Z364 71),Z4819,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,Z5666,Z1379,Z1379⟩,⟨Z2257,(R Z7124 u108 108),Z2257,Z2257⟩,Z3620⟩,⟨⟨(R u109 (R u78 Z632 78) 109),Z5233,(R u109 (R u78 Z632 78) 109),(R u109 (R u78 Z632 78) 109)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6026,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2610,Z7541,Z2610,Z2610⟩,Z3866⟩,⟨⟨Z882,(R (R Z5359 u90 90) u117 117),Z882,Z882⟩,⟨(R u107 Z1793 107),(R Z6674 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2951 121),(R (R Z7728 u52 52) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4396,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R (R Z5408 u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1847,Z6772,Z1847,Z1847⟩,⟨(R u121 Z3059 121),Z7771,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5547 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6899 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3425⟩,⟨⟨(R Z461 u14 14),Z4849,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u109 Z2431 109),(R Z7217 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3690⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5270,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1672 1),Z6354,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2662,(R (R Z7593 u28 28) u108 108),Z2662,Z2662⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4448,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,Z5441,Z1060,Z1060⟩,⟨(R Z1893 u45 45),Z6821,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z3201 126),(R Z7821 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5596,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z6973,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3517⟩,⟨⟨(R Z519 u43 43),Z4896,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5784 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z7287 u108 108),Z2507,Z2507⟩,Z3782⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5314 u90 90),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1739,Z6450,Z1739,Z1739⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7641 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4498 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5471,Z1108,Z1108⟩,⟨Z1953,(R Z6852 u108 108),Z1953,Z1953⟩,Z3321⟩,⟨⟨(R u71 Z332 71),Z4800,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5639 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z7043 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3589⟩,⟨⟨(R u80 Z578 80),Z5211,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1584,Z5978,Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7510 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z851 65),(R Z5341 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,(R Z6566 u28 28),Z1759,Z1759⟩,⟨(R (R Z2877 u117 117) u127 127),Z7707,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5519,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z6880 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3375⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4824,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1388,Z5688,Z1388,Z1388⟩,⟨Z2261,(R (R Z7135 u28 28) u52 52),Z2261,Z2261⟩,Z3641⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5240,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1637,Z6050,Z1637,Z1637⟩,⟨Z2632,(R Z7559 u52 52),Z2632,Z2632⟩,Z3881⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5367 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z6698 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2962 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4414,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),Z5420,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1854,(R Z6796 u28 28),Z1854,Z1854⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7787 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4702,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),(R Z5568 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2042 56),Z6919,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3443⟩,⟨⟨Z470,(R Z4855 u117 117),Z470,Z470⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5743 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7238 u28 28),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3732⟩,⟨⟨(R u71 Z742 71),Z5275,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z6374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,Z7607,Z2694,Z2694⟩,Z4030⟩⟩,⟨⟨⟨Z35,Z4462,Z35,Z35⟩,⟨(R Z1075 u117 117),Z5448,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u109 Z1902 109),Z6832,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 Z3208 126),(R Z7827 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4784 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),Z5603,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),Z6983,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3528⟩,⟨⟨(R u107 Z535 107),(R Z5195 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1554,(R Z5843 u117 117),Z1554,Z1554⟩,⟨(R u57 Z2516 57),Z7348,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3787⟩,⟨⟨(R u80 Z803 80),(R Z5320 u90 90),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1744,Z6506,Z1744,Z1744⟩,⟨(R u126 Z2818 126),(R Z7663 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,Z5492,Z1115,Z1115⟩,⟨Z1960,(R Z6859 u108 108),Z1960,Z1960⟩,Z3328⟩,⟨⟨(R u7 Z337 7),Z4806,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R Z5648 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z7084,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3596⟩,⟨⟨Z586,Z5220,Z586,Z586⟩,⟨Z1600,Z5994,Z1600,Z1600⟩,⟨Z2592,Z7515,Z2592,Z2592⟩,Z3835⟩,⟨⟨Z859,(R Z5347 u90 90),Z859,Z859⟩,⟨Z1763,(R Z6614 u108 108),Z1763,Z1763⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7714 u108 108),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z163,Z4584,Z163,Z163⟩,⟨(R u7 Z1146 7),Z5527,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z6887,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3384⟩,⟨⟨(R u1 Z389 1),Z4831,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨(R u109 Z2336 109),Z7153,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3647⟩,⟨⟨(R u78 Z684 78),Z5245,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u80 Z1642 80),Z6114,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2642,(R Z7568 u28 28),Z2642,Z2642⟩,Z3886⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5375 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1819,(R Z6727 u108 108),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7747 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5426,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1863,(R Z6804 u52 52),Z1863,Z1863⟩,⟨Z3106,(R Z7799 u108 108),Z3106,Z3106⟩⟩,⟨⟨Z270,(R Z4715 u117 117),Z270,Z270⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5579,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2052,Z6926,Z2052,Z2052⟩,Z3501⟩,⟨⟨Z481,Z4863,Z481,Z481⟩,⟨(R Z1495 u125 125),Z5769,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2459,(R Z7248 u28 28),Z2459,Z2459⟩,Z3757⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z6398,Z1712,Z1712⟩,⟨(R Z2713 u120 120),Z7615,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4471,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,Z5454,Z1082,Z1082⟩,⟨(R u46 Z1926 46),Z6838,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7833 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4788 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5611,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2147 46),(R Z6995 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z3563⟩,⟨⟨Z548,(R Z5201 u90 90),Z548,Z548⟩,⟨(R u63 Z1563 63),Z5855,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2542 121),Z7490,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5327 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,(R Z6526 u52 52),Z1751,Z1751⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7688 u28 28),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4261 u90 90)⟩⟩,⟨⟨⟨Z88,Z4547,Z88,Z88⟩,⟨Z1125,(R Z5499 u117 117),Z1125,Z1125⟩,⟨Z1969,(R Z6865 u108 108),Z1969,Z1969⟩,Z3341⟩,⟨⟨(R u7 Z344 7),Z4813,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5658,Z1372,Z1372⟩,⟨Z2253,Z7106,Z2253,Z2253⟩,Z3615⟩,⟨⟨(R Z620 u14 14),Z5225,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1604 u127 127),Z6010,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2602,Z7521,Z2602,Z2602⟩,Z3860⟩,⟨⟨(R u20 Z875 20),(R Z5353 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1788,(R Z6638 u108 108),Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z7721 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z189,Z4655,Z189,Z189⟩,⟨(R u71 Z1161 71),Z5535,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R Z6891 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3390⟩,⟨⟨(R u65 Z415 65),Z4836,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,Z5710,Z1430,Z1430⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z7158,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5252,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u80 Z1649 80),(R Z6162 u52 52),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2649,(R Z7584 u108 108),Z2649,Z2649⟩,Z3990⟩,⟨⟨Z943,(R Z5380 u90 90),Z943,Z943⟩,⟨Z1825,Z6743,Z1825,Z1825⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4380,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5403 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1836,Z6757,Z1836,Z1836⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5544,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6896,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3420⟩,⟨⟨(R u65 Z430 65),Z4844,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5732,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2423 u43 43) u45 45),(R (R Z7168 u52 52) u108 108),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),Z5261,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z6226 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4442,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z5437,Z1049,Z1049⟩,⟨(R Z1869 u108 108),(R Z6814 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z3121 u108 108),Z7811,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z292,Z4772,Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),Z5592,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2069,(R Z6957 u52 52),Z2069,Z2069⟩,Z3510⟩,⟨⟨(R Z515 u43 43),Z4889,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1530 126),Z5777,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u80 Z2490 80),(R Z7281 u52 52),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3776⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5305,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨Z2735,(R Z7632 u52 52),Z2735,Z2735⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5467,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z1939 46),(R (R Z6846 u28 28) u52 52),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z3306 126),(R Z7848 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4795 u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5634 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),(R Z7020 u52 52),(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,Z3572⟩,⟨⟨Z574,Z5208,Z574,Z574⟩,⟨Z1580,Z5962,Z1580,Z1580⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7499 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R (R Z5336 u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R Z6550 u28 28),Z1756,Z1756⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7696 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z5514,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u110 110),(R Z6876 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4820,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1381,(R Z5668 u117 117),Z1381,Z1381⟩,⟨Z2258,(R Z7126 u52 52),Z2258,Z2258⟩,Z3632⟩,⟨⟨(R u109 (R u78 Z635 78) 109),Z5235,(R u109 (R u78 Z635 78) 109),(R u109 (R u78 Z635 78) 109)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6030,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7547,Z2611,Z2611⟩,Z3868⟩,⟨⟨Z897,(R Z5361 u90 90),Z897,Z897⟩,⟨Z1794,(R Z6682 u52 52),Z1794,Z1794⟩,⟨(R u121 Z2953 121),(R Z7729 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4400,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5410 u90 90),Z969,Z969⟩,⟨Z1848,Z6774,Z1848,Z1848⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7772 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4687,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5549,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6900,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3427⟩,⟨⟨(R Z462 u14 14),Z4852,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1461,Z5738,Z1461,Z1461⟩,⟨(R u107 Z2432 107),Z7222,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3691⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5271,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),Z6358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z7594 u28 28),Z2663,Z2663⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5443,Z1070,Z1070⟩,⟨Z1894,(R Z6825 u108 108),Z1894,Z1894⟩,⟨(R u126 Z3203 126),(R Z7823 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4779,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5598,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2078,Z6976,Z2078,Z2078⟩,Z3519⟩,⟨⟨Z522,(R Z4899 u117 117),Z522,Z522⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5838,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u57 Z2509 57),(R (R Z7288 u52 52) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5315 u90 90),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1740,(R Z6494 u28 28),Z1740,Z1740⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7643 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z5488,Z1109,Z1109⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,Z3322⟩,⟨⟨(R u71 Z333 71),Z4801,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨(R u107 Z2234 107),Z7048,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3591⟩,⟨⟨Z580,Z5212,Z580,Z580⟩,⟨Z1585,Z5982,Z1585,Z1585⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7512 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3831⟩,⟨⟨(R u65 Z853 65),(R Z5342 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z6582,Z1760,Z1760⟩,⟨(R u56 Z2888 56),(R Z7708 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4576 u117 117),Z141,Z141⟩,⟨(R u7 Z1141 7),Z5521,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z6883 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4826,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1389,(R Z5689 u117 117),Z1389,Z1389⟩,⟨Z2262,Z7140,Z2262,Z2262⟩,Z3642⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z5241,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1638 80),Z6058,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2634 u52 52),Z7560,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3882⟩,⟨⟨(R Z913 u84 84),(R Z5368 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1808 107),(R Z6710 u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7742 u28 28),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4415,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),Z5421,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1856,Z6798,Z1856,Z1856⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7789 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4703,Z247,Z247⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5570,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2044 56),Z6920,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3445⟩,⟨⟨(R u78 Z473 78),Z4857,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5745,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z7243,Z2454,Z2454⟩,Z3752⟩,⟨⟨(R u71 Z745 71),Z5292,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6382,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2695,(R Z7608 u108 108),Z2695,Z2695⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨(R Z1920 u117 117),Z6834,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R Z7828 u52 52) u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4785 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R Z5604 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),Z6986,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3530⟩,⟨⟨(R u107 Z538 107),(R Z5196 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1556,Z5845,Z1556,Z1556⟩,⟨(R u57 Z2518 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u80 Z804 80),(R Z5321 u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1746,Z6510,Z1746,Z1746⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7671 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,Z5494,Z1118,Z1118⟩,⟨Z1962,Z6862,Z1962,Z1962⟩,Z3333⟩,⟨⟨(R u7 Z338 7),Z4807,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1365 u28 28),Z5653,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z7090,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3611⟩,⟨⟨(R u80 Z589 80),Z5222,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1601 u127 127),Z5998,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2596,Z7517,Z2596,Z2596⟩,Z3854⟩,⟨⟨Z864,(R (R Z5348 u90 90) u117 117),Z864,Z864⟩,⟨Z1764,(R Z6622 u52 52),Z1764,Z1764⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7715,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨Z182,Z4650,Z182,Z182⟩,⟨(R u7 Z1148 7),(R Z5528 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z6888,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3385⟩,⟨⟨(R u1 Z392 1),Z4832,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R Z5698 u117 117),Z1393,Z1393⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7154 u108 108),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3649⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5247,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1643,Z6118,Z1643,Z1643⟩,⟨Z2645,(R Z7578 u28 28),Z2645,Z2645⟩,Z3895⟩,⟨⟨Z917,(R Z5376 u90 90),Z917,Z917⟩,⟨Z1820,Z6737,Z1820,Z1820⟩,⟨Z3018,(R Z7749 u28 28),Z3018,Z3018⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4429,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,Z5429,Z1023,Z1023⟩,⟨(R Z1865 u108 108),(R Z6808 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3115,Z7800,Z3115,Z3115⟩⟩,⟨⟨(R u78 Z287 78),(R Z4716 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5582 u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2057,(R Z6930 u52 52),Z2057,Z2057⟩,Z3503⟩,⟨⟨(R u78 Z484 78),(R Z4864 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1496 u125 125),(R Z5770 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 Z2465 46),(R Z7252 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3761⟩,⟨⟨(R u71 Z751 71),Z5298,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z6406,Z1723,Z1723⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7616 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4475,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,Z5457,Z1088,Z1088⟩,⟨Z1928,(R Z6839 u28 28),Z1928,Z1928⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7835 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4789 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1279 121),Z5612,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2149 46),(R Z6996 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,Z3564⟩,⟨⟨Z550,(R Z5202 u90 90),Z550,Z550⟩,⟨(R u63 Z1566 63),(R Z5858 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2547 121),(R Z7491 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5328 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z6530,Z1752,Z1752⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7691 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4562,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1126,Z5501,Z1126,Z1126⟩,⟨(R Z1971 u110 110),Z6866,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3351⟩,⟨⟨(R u71 Z361 71),Z4814,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5659 u117 117),Z1373,Z1373⟩,⟨Z2254,Z7113,Z2254,Z2254⟩,Z3616⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5228,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1605 u127 127),(R Z6014 u108 108),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2605,(R (R Z7527 u28 28) u108 108),Z2605,Z2605⟩,Z3861⟩,⟨⟨(R u20 Z877 20),(R Z5356 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1789 u43 43),Z6642,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2946 57),(R Z7723 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4658 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1163 71),Z5536,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6892,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3412⟩,⟨⟨(R u65 Z418 65),Z4838,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1439,Z5711,Z1439,Z1439⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7163 u108 108),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3661⟩,⟨⟨Z705,Z5253,Z705,Z705⟩,⟨Z1650,Z6178,Z1650,Z1650⟩,⟨Z2652,(R Z7586 u52 52),Z2652,Z2652⟩,Z3993⟩,⟨⟨Z954,(R Z5397 u90 90),Z954,Z954⟩,⟨Z1827,(R Z6744 u108 108),Z1827,Z1827⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7759 u28 28) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4383,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5404 u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1844 u52 52),Z6759,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z3048 121),(R (R Z7765 u28 28) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4668,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5545,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z6897 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3422⟩,⟨⟨Z440,(R Z4845 u117 117),Z440,Z440⟩,⟨(R Z1445 u84 84),Z5733,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z7204,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3671⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z6254 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,(R Z7591 u28 28),Z2660,Z2660⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4444,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z5438,Z1051,Z1051⟩,⟨(R Z1870 u108 108),(R Z6816 u52 52),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7812 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z293 78),Z4774,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5593,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2071,(R Z6961 u28 28),Z2071,Z2071⟩,Z3512⟩,⟨⟨(R Z517 u43 43),(R Z4890 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1535 126),(R Z5779 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u80 Z2500 80),(R Z7283 u108 108),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3778⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5308 u117 117),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1735,(R Z6434 u108 108),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),Z7634,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4494,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5468,Z1103,Z1103⟩,⟨(R Z1947 u54 54),(R Z6847 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z4797 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5636,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2187 u105 105) u110 110),Z7022,(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3575⟩,⟨⟨Z575,Z5209,Z575,Z575⟩,⟨Z1581,Z5966,Z1581,Z1581⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7501,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u65 Z847 65),(R Z5338 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,(R (R Z6554 u28 28) u108 108),Z1757,Z1757⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7700,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4571,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5515,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,Z3372⟩,⟨⟨(R u71 Z366 71),Z4821,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z5670,Z1384,Z1384⟩,⟨Z2259,(R Z7130 u28 28),Z2259,Z2259⟩,Z3633⟩,⟨⟨(R u109 Z641 109),Z5236,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1634,Z6038,Z1634,Z1634⟩,⟨Z2612,Z7551,Z2612,Z2612⟩,Z3875⟩,⟨⟨Z909,(R Z5363 u90 90),Z909,Z909⟩,⟨(R u107 Z1796 107),Z6686,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2955 121),(R Z7732 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4403,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R (R Z5413 u90 90) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1850,(R Z6775 u108 108),Z1850,Z1850⟩,⟨Z3071,(R Z7780 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4688,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1183 20),Z5566,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,(R Z6915 u52 52),Z2030,Z2030⟩,Z3430⟩,⟨⟨(R Z466 u14 14),Z4853,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5739 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z7226,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3696⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5272,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),(R Z6362 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2664,(R (R Z7595 u28 28) u52 52),Z2664,Z2664⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4451,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),Z5444,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1895 u45 45),(R Z6829 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u126 Z3204 126),Z7824,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4780 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5601,Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z6980 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3524⟩,⟨⟨(R u107 Z523 107),(R Z5193 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5839 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2512 57),(R Z7322 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5316 u90 90),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1741,Z6498,Z1741,Z1741⟩,⟨(R u126 Z2815 126),(R (R Z7648 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z5489,Z1113,Z1113⟩,⟨Z1956,Z6857,Z1956,Z1956⟩,Z3323⟩,⟨⟨Z334,Z4802,Z334,Z334⟩,⟨Z1358,(R Z5643 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2235 107),(R Z7051 u52 52),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3593⟩,⟨⟨(R u80 Z583 80),Z5215,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1590,Z5986,Z1590,Z1590⟩,⟨Z2589,Z7513,Z2589,Z2589⟩,Z3832⟩,⟨⟨(R u65 Z854 65),(R Z5345 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z6594 u52 52),Z1761,Z1761⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7711,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4582,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1143 7),Z5525,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z6884,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3380⟩,⟨⟨(R u71 Z370 71),Z4827,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨(R Z2264 u43 43),(R Z7143 u52 52),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3644⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5242,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u80 Z1640 80),(R Z6062 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2635 u52 52),(R (R Z7562 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3883⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5369 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z6713,Z1814,Z1814⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4416,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5424,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1857,Z6801,Z1857,Z1857⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7792 u52 52) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z4704,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 Z1197 56),(R Z5573 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2047 56),Z6921,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3498⟩,⟨⟨(R u78 Z477 78),Z4861,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1485,(R Z5748 u117 117),Z1485,Z1485⟩,⟨(R u46 Z2455 46),(R Z7246 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3754⟩,⟨⟨(R u71 Z746 71),Z5293,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z6386 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,Z7613,Z2700,Z2700⟩,(R Z4036 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5450 u117 117),Z1077,Z1077⟩,⟨Z1924,(R Z6835 u108 108),Z1924,Z1924⟩,⟨(R u63 Z3231 63),(R Z7830 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4786 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),Z5606,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z6990 u52 52),Z2136,Z2136⟩,Z3531⟩,⟨⟨Z540,(R Z5197 u90 90),Z540,Z540⟩,⟨(R u63 Z1557 63),(R Z5848 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R Z7381 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801⟩,⟨⟨(R u80 Z809 80),(R (R Z5323 u90 90) u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1749,Z6514,Z1749,Z1749⟩,⟨Z2825,(R Z7676 u52 52),Z2825,Z2825⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4539 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,(R Z5495 u117 117),Z1123,Z1123⟩,⟨Z1963,Z6863,Z1963,Z1963⟩,Z3335⟩,⟨⟨(R u7 Z340 7),(R Z4809 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z7097 u28 28),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3613⟩,⟨⟨(R Z596 u108 108),Z5223,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1602 u127 127),Z6002,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2598,(R Z7518 u108 108),Z2598,Z2598⟩,Z3858⟩,⟨⟨(R u20 Z866 20),(R Z5350 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7716 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨Z185,Z4652,Z185,Z185⟩,⟨(R u7 Z1149 7),Z5530,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z6889,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3386⟩,⟨⟨(R u1 Z396 1),Z4833,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1426,Z5700,Z1426,Z1426⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7155,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3651⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5248,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u80 Z1644 80),Z6126,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2646,Z7581,Z2646,Z2646⟩,Z3915⟩,⟨⟨(R u20 Z924 20),(R Z5377 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1822,(R Z6738 u28 28),Z1822,Z1822⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7750 u28 28) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5431,Z1032,Z1032⟩,⟨(R Z1866 u108 108),Z6810,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z3118 u108 108),Z7803,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4768 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1210,Z5587,Z1210,Z1210⟩,⟨Z2058,Z6931,Z2058,Z2058⟩,Z3505⟩,⟨⟨(R Z490 u90 90),Z4866,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1497 u125 125),Z5772,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z7253 u28 28) u108 108),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3762⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5299 u117 117),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1724,(R Z6410 u28 28),Z1724,Z1724⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7623 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4486,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5458,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7843 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4792 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1280 121),(R Z5613 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R (R Z6999 u28 28) u52 52),Z2151,Z2151⟩,Z3566⟩,⟨⟨Z555,(R Z5203 u90 90),Z555,Z555⟩,⟨(R u63 Z1569 63),(R Z5864 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2548 121),Z7494,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809⟩,⟨⟨(R u1 Z823 1),(R Z5330 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z6534 u28 28),Z1753,Z1753⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7692 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1127,(R Z5504 u117 117),Z1127,Z1127⟩,⟨(R Z1972 u110 110),(R Z6867 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4815,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1375,Z5661,Z1375,Z1375⟩,⟨Z2255,(R Z7116 u52 52),Z2255,Z2255⟩,Z3617⟩,⟨⟨(R u109 (R u78 Z629 78) 109),Z5229,(R u109 (R u78 Z629 78) 109),(R u109 (R u78 Z629 78) 109)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨Z2607,(R (R Z7529 u28 28) u52 52),Z2607,Z2607⟩,Z3862⟩,⟨⟨(R u20 Z879 20),(R Z5357 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1790 u43 43),(R Z6646 u52 52),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7725 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4659 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1165 71),Z5537,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6893,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3413⟩,⟨⟨(R u65 Z421 65),Z4839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5712,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7165 u52 52),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R Z5254 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1651 80),Z6190,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2655,Z7587,Z2655,Z2655⟩,Z3995⟩,⟨⟨Z956,(R Z5398 u90 90),Z956,Z956⟩,⟨Z1829,Z6745,Z1829,Z1829⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7761 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4363⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4384,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R Z5406 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R Z6760 u108 108),Z1845,Z1845⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7768 u28 28) u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4675,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z5546,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6898,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3424⟩,⟨⟨Z456,Z4847,Z456,Z456⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5734 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u109 Z2429 109),Z7210,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3689⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z6350,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,(R Z7592 u28 28),Z2661,Z2661⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4445,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5439 u117 117),Z1054,Z1054⟩,⟨Z1871,Z6817,Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R Z7814 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z4777,Z296,Z296⟩,⟨(R Z1232 u120 120),(R Z5594 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2074,Z6965,Z2074,Z2074⟩,Z3515⟩,⟨⟨(R Z518 u43 43),Z4892,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5781,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7285 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3780⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5313 u90 90),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1736,(R Z6442 u52 52),Z1736,Z1736⟩,⟨(R (R Z2741 u54 54) u61 61),Z7638,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1106,(R Z5469 u117 117),Z1106,Z1106⟩,⟨Z1951,Z6848,Z1951,Z1951⟩,Z3319⟩,⟨⟨(R u71 Z331 71),Z4799,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5638,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u107 Z2232 107),Z7026,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3579⟩,⟨⟨(R u80 Z577 80),Z5210,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1582,Z5974,Z1582,Z1582⟩,⟨(R (R Z2584 u52 52) u58 58),Z7503,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3829⟩,⟨⟨(R u65 Z849 65),(R Z5340 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R (R Z6562 u28 28) u52 52),Z1758,Z1758⟩,⟨(R (R Z2876 u120 120) u127 127),Z7705,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4574 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5516,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R (R Z6879 u52 52) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3373⟩,⟨⟨(R u71 Z367 71),(R Z4822 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨Z2260,(R (R Z7133 u28 28) u108 108),Z2260,Z2260⟩,Z3635⟩,⟨⟨(R u109 Z644 109),Z5237,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u80 Z1635 80),Z6046,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2613,(R Z7557 u108 108),Z2613,Z2613⟩,Z3880⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5366 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R (R Z6694 u52 52) u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2957 121),(R (R Z7737 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4407 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),Z5419,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1851,Z6795,Z1851,Z1851⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7785 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5567,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2036 56),Z6918,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3441⟩,⟨⟨(R u78 Z467 78),Z4854,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5741,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7236 u52 52),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3729⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5273 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),Z6370,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7596 u28 28),Z2665,Z2665⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4455 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z5447,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u109 Z1899 109),Z6831,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 Z3206 126),(R Z7825 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4782,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),Z5602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),(R Z6982 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3527⟩,⟨⟨(R u107 Z529 107),(R Z5194 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨(R u57 Z2515 57),Z7337,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3786⟩,⟨⟨(R u80 Z801 80),(R Z5317 u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1743,Z6502,Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z7662,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5490 u117 117),Z1114,Z1114⟩,⟨Z1957,Z6858,Z1957,Z1957⟩,Z3326⟩,⟨⟨(R u7 Z335 7),Z4803,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),Z5645,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z7066 u52 52),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3594⟩,⟨⟨(R u80 Z584 80),Z5216,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1591,(R Z5990 u28 28),Z1591,Z1591⟩,⟨Z2590,Z7514,Z2590,Z2590⟩,Z3833⟩,⟨⟨(R u65 Z856 65),(R Z5346 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z6610,Z1762,Z1762⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7713,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4583,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1145 7),Z5526,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z6885,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3382⟩,⟨⟨Z387,Z4828,Z387,Z387⟩,⟨Z1391,(R Z5694 u117 117),Z1391,Z1391⟩,⟨(R Z2266 u43 43),Z7147,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3645⟩,⟨⟨(R u78 Z683 78),(R Z5243 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1641,Z6098,Z1641,Z1641⟩,⟨(R Z2638 u52 52),(R Z7566 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3884⟩,⟨⟨(R Z915 u90 90),(R Z5371 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,Z6724,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7746 u28 28) u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5425,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1860,(R Z6802 u108 108),Z1860,Z1860⟩,⟨Z3102,Z7798,Z3102,Z3102⟩⟩,⟨⟨(R Z269 u14 14),(R Z4714 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u56 Z1198 56),Z5575,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2049 56),Z6925,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3500⟩,⟨⟨(R u78 Z479 78),Z4862,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1487,Z5768,Z1487,Z1487⟩,⟨(R u46 Z2456 46),Z7247,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),(R Z5294 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1706 u105 105),(R Z6394 u52 52),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2706,(R Z7614 u108 108),Z2706,Z2706⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4470,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨Z1925,(R Z6837 u52 52),Z1925,Z1925⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7832 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4787 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5610,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2141 46),(R Z6993 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,Z3534⟩,⟨⟨Z546,(R Z5198 u90 90),Z546,Z546⟩,⟨(R u63 Z1560 63),(R Z5853 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),Z7387,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803⟩,⟨⟨Z811,(R Z5325 u90 90),Z811,Z811⟩,⟨Z1750,(R Z6518 u108 108),Z1750,Z1750⟩,⟨(R u56 Z2826 56),(R Z7678 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5497,Z1124,Z1124⟩,⟨Z1966,Z6864,Z1966,Z1966⟩,Z3339⟩,⟨⟨(R u7 Z341 7),Z4811,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,Z5657,Z1370,Z1370⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7102,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3614⟩,⟨⟨Z599,Z5224,Z599,Z599⟩,⟨(R Z1603 u127 127),Z6006,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2599,(R Z7520 u52 52),Z2599,Z2599⟩,Z3859⟩,⟨⟨Z873,(R Z5352 u90 90),Z873,Z873⟩,⟨(R Z1787 u43 43),Z6634,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2939 57),Z7717,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4654,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1158 71),Z5532,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z6890,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R Z4834 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z5703 u117 117),Z1427,Z1427⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7156 u52 52),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3656⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5251,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u80 Z1646 80),(R Z6130 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2647,Z7583,Z2647,Z2647⟩,(R Z3988 u90 90)⟩,⟨⟨(R u20 Z926 20),(R (R Z5378 u90 90) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1823,Z6741,Z1823,Z1823⟩,⟨(R u57 Z3020 57),(R (R Z7752 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4431,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,Z5433,Z1044,Z1044⟩,⟨Z1867,Z6811,Z1867,Z1867⟩,⟨Z3119,(R Z7804 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u78 Z290 78),Z4770,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1222,Z5588,Z1222,Z1222⟩,⟨Z2061,Z6950,Z2061,Z2061⟩,Z3506⟩,⟨⟨Z493,Z4883,Z493,Z493⟩,⟨(R Z1498 u125 125),Z5774,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2488,(R Z7256 u28 28),Z2488,Z2488⟩,Z3763⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5301,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1726,Z6418,Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7625 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5460 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R Z6843 u28 28),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z3302 126),(R (R Z7844 u52 52) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4793 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1282 u90 90),Z5615,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u46 Z2154 46),(R Z7000 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3568⟩,⟨⟨Z561,(R (R Z5204 u90 90) u117 117),Z561,Z561⟩,⟨(R u63 Z1572 63),Z5954,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2556 u117 117),Z7496,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R Z5333 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R Z6538 u28 28),Z1754,Z1754⟩,⟨(R u63 Z2836 63),(R (R Z7693 u28 28) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4567,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1128,Z5509,Z1128,Z1128⟩,⟨(R Z1974 u110 110),(R Z6870 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3353⟩,⟨⟨(R u71 Z363 71),Z4816,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1378,Z5665,Z1378,Z1378⟩,⟨Z2256,Z7123,Z2256,Z2256⟩,Z3619⟩,⟨⟨(R u78 Z631 78),(R Z5231 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6022 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z7534,Z2608,Z2608⟩,Z3864⟩,⟨⟨Z881,(R Z5358 u90 90),Z881,Z881⟩,⟨(R Z1791 u43 43),Z6650,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2949 121),(R Z7727 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4660 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5538 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6894,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3415⟩,⟨⟨(R u65 Z424 65),Z4842,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5713 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7166,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),Z5256,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1652 80),(R Z6194 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2657,(R Z7588 u28 28),Z2657,Z2657⟩,Z3996⟩,⟨⟨Z958,(R (R Z5399 u90 90) u117 117),Z958,Z958⟩,⟨Z1831,(R Z6754 u28 28),Z1831,Z1831⟩,⟨(R u57 Z3033 57),(R Z7762 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29870 ok29870)
