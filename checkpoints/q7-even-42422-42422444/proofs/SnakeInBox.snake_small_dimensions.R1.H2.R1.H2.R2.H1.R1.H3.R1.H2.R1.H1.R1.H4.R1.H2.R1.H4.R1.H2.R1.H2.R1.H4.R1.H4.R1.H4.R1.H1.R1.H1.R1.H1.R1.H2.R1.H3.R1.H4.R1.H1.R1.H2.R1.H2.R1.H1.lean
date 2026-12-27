import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s38890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 7453340383171314171946) (lf 57349)) (node (lf 56628540203047) (lf 864791188308672552) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 8412670172889455689804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 765688905285681164) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209030) (lf 3473791) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114897932) (lf 1103492968776024076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007267) (lf 6125012668180596998164) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 139652204838996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098995421161226388) (lf 134703731900490) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061708850118846) (lf 101166210138134) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 172045) (lf 1008926172627337306) (lf 172045) (lf 172045)) (node (lf 7084410014100092207262) (lf 9371810782835944980538) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913288357932668928030) (lf 828753600028393480) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3408169) (lf 7305658340891777351716) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335429) (lf 3375457) (lf 7453367408067613327408) (lf 1335429)) (node (lf 1333091880732508168) (lf 981894675969933352) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15503794375) (lf 9371954912317672259668) (lf 15503794375) (lf 15503794375)) (node (lf 2040009) (lf 693631313797922828) (lf 2040009) (lf 2040009))) (node (node (lf 1400971) (lf 900803497418096664) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (node (lf 6375989323) (lf 134700107169812) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 7305649324896429572116) (lf 2023543) (lf 2023543))) (node (node (lf 5704425477) (lf 17046790270) (lf 5704425477) (lf 5704425477)) (node (lf 11585104751532957843482) (lf 7379535399074901999670) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426865689) (lf 134706147213392) (lf 66526426865689) (lf 66526426865689)) (node (lf 3252619) (lf 909834881834975254) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 94568200896536) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118384) (lf 9371981919621785370682) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114587295) (lf 792708306576998408) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 101166076330020) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 107764488208452) (lf 4630585349)) (node (lf 1417261) (lf 1026943867054456872) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 1103458883646619656) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438291535) (lf 747674509863337996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647185) (lf 123154362794024) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 126456320278586) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 1103492969715548186) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 792714904183635988) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 1026922978950807610) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 7822320307239519846454) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 6493920521460625080328) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 738675007189975066) (lf 3244301) (lf 3244301))) (node (node (lf 3422904355) (lf 7379517368183718068248) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 9371900858127027437632) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 882780299124572168) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3473785) (lf 104459510874174) (lf 1105927)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 1103512759717183496) (lf 13758980291) (lf 13758980291)) (node (lf 2105583) (lf 882782498684698636) (lf 2105583) (lf 2105583))) (node (node (lf 1695879) (lf 12482723851) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 125357748158536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 1103486373450989606) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 999880487445594132) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 954875280517398604) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 9371927874227233570870) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241820749) (lf 999873890375352328) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 101165405241370) (lf 3375389) (lf 3375389))) (node (node (lf 55528357437477) (lf 11543085096) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342723) (lf 9150539933640156676168) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076771388835266596) (lf 5682263784414951669772) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457353) (lf 855775194571587622) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548869) (lf 3227993) (lf 909820588586516522) (lf 548869)) (node (lf 88859811120685952352403462) (lf 864793387331960872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167501956) (lf 9371927886321861476428) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 909804095509020684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 684626317392527492) (lf 9060024331) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 121509793800333) (lf 1103512759985618956) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 7231817312605183361044) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 136354072559706) (lf 136902151184537) (lf 136902151184537)) (node (lf 16577716423) (lf 134702925742142) (lf 16577716423) (lf 16577716423)) (node (lf 2105599) (lf 792726996127137814) (lf 2105599) (lf 2105599))) (node (node (lf 253979) (lf 1144034161448697946) (lf 253979) (lf 253979)) (node (lf 9371810785588483047582) (lf 8265042167208377647162) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862875) (lf 7453232278088559411208) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 828755800930730020) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3514795) (lf 891809488611885104) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1144024264971190312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 8412724223781565628506) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 6272631652368769122316) (lf 16040681643) (lf 16040681643))) (node (node (lf 81000834017446539126980612) (lf 1008889888475185176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 123157516910646) (lf 35737416622121) (lf 35737416622121)) (node (lf 13893198023) (lf 134701985955862) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 8781388850795878055956) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 918834388870463542) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 8412553067204515938358) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 5682227753418909384712) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 108857557303318) (lf 3449251) (lf 3449251))) (node (node (lf 204817) (lf 105563317338136) (lf 204817) (lf 204817)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690018385) (lf 891813890416492552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473719) (lf 8191210142822503530532) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 111063023091786) (lf 4630683653)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 1103466580228128776) (lf 13490495625) (lf 13490495625)) (node (lf 13503584176538181550126) (lf 7305703363693911605260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 139646432772107) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 112163071557696) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1103473179177041956) (lf 1728595) (lf 1728595)) (node (lf 206716307144792) (lf 7453340371076686266388) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 48929945346057) (lf 900825487650652224) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356244535) (lf 8486403093894271664182) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253867162) (lf 7453151213295266594824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 747682206444732442) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 9371783742546483036184) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 9371972915721065496640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 891787498916200456) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7453277330577507614758) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3219847) (lf 8191246189211708604484) (lf 581639)) (node (lf 103915460059277) (lf 7084387488397454164012) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 134699569823756) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 909804095912099852) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 12886040640) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 116561923440716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972369429) (lf 134701315194918) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753864720572) (lf 101165404733462) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 120407194820755) (lf 1026932874555457612) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 9371954895824997842998) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832853205) (lf 693629115311538184) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7453367395972985421850) (lf 3244321) (lf 3244321))) (node (node (lf 125905692565637) (lf 12482723880) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 8486484168583169130568) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 6493920523659648335884) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 891803991053746214) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 93464394596394) (lf 548875)) (node (lf 1035927981531652230) (lf 1008908577555300392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12027628456416746422278) (lf 9371954907919625748556) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16711999717) (lf 6125012663782550487052) (lf 16711999717) (lf 16711999717))) (node (node (lf 900803498022609030) (lf 123154362793995) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449600047) (lf 9371927868729675431980) (lf 7449600047) (lf 7449600047)) (node (lf 990904631520952460) (lf 1103473178103300116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 693635712381304852) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 136354475212896) (lf 136351858475160) (lf 136351858475160)) (node (lf 16510501062) (lf 134703328395332) (lf 16510501062) (lf 16510501062)) (node (lf 17249018081) (lf 909823886718533654) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 1035951068658057312) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8043699252721969889338) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 6494019600652427411464) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 7305703376888051138596) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3457381) (lf 882809992917844030) (lf 1335443)) (node (lf 102816082665643) (lf 1026932871938015272) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973564586) (lf 7453223273088327909388) (lf 15973564586) (lf 15973564586))) (node (node (lf 112711552835717) (lf 1105960) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040714439) (lf 16442327062) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 7305658332095684329492) (lf 2040055) (lf 2040055))) (node (node (lf 116558434312324) (lf 1008906381149601846) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911211163) (lf 7379562420672666271798) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961290) (lf 7231754255613330292744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 5906235414) (lf 3178761) (lf 3178761))) (node (node (lf 794641) (lf 119856968712216) (lf 794641) (lf 794641)) (node (lf 5033730115) (lf 9371846814931498893376) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 7231979435594699227144) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440955) (lf 891802891542118436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 50032947060803) (lf 1103478674856214536) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958063) (lf 855785093665898508) (lf 1958063) (lf 1958063))) (node (node (lf 1302673) (lf 900814488306286603) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 125357211287616) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1103489671851704356) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 882786896194338836) (lf 1040507) (lf 1040507))) (node (node (lf 5972893705) (lf 954873077803057163) (lf 5972893705) (lf 5972893705)) (node (lf 69823350956063) (lf 8043699250522946633782) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 747672307484508168) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 15235080355) (lf 7822320290746845429784) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 8043699260418551283784) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 8191264170624869285896) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3441021) (lf 8781560015069509140550) (lf 1122313)) (node (lf 103915460010125) (lf 7527136367765052981292) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 747674511809495052) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 738671705165316116) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 126457528238156) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632900) (lf 1103512761998884906) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902529118) (lf 765702099425329174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 1008922874092453972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117023) (lf 7379562422871689527354) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 6493992579054663139336) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 891797394520850458) (lf 3195173) (lf 3195173))) (node (node (lf 125355399856260) (lf 14227767336) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713432342661) (lf 8486511190180933402696) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219142) (lf 7305577262904345001996) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211601) (lf 8191264187117543702566) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1116998268757737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 9371981929517390020684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711999689) (lf 7010456379322219577356) (lf 16711999689) (lf 16711999689))) (node (node (lf 352267) (lf 10201686040) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 9371972904725949218860) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 1103486372243030036) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 6493992585651732906004) (lf 958549) (lf 958549))) (node (node (lf 945853788618653843) (lf 16644104312) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 134703731048522) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 12348751894) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 774702701744554008) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 8265123232001670463546) (lf 141300197744825) (lf 141300197744825)) (node (lf 17114587355) (lf 828759097586614280) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 855785095276511268) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3408231) (lf 104465953390654) (lf 1089541)) (node (lf 12550774955) (lf 1026937269984591912) (lf 12550774955) (lf 12550774955)) (node (lf 48933166948361) (lf 9150621011627589025888) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 7231871351402665394188) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401546) (lf 100059182333963) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 765696606900404250) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783927) (lf 6494019607249497178132) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256632915856673923078) (lf 1035927978913873974) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855787295844155546) (lf 8412580088802280210486) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350219) (lf 666607513118081032) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 828752501724708890) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 140752589668572) (lf 855758701897170952) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244351) (lf 8191264186018032074788) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 891817185193279550) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 125355869110316) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175256455500754599946) (lf 1103490769484300296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718439) (lf 101164465717260) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 1144008871808172043) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 112163608428616) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1103512761596231716) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 909808493958610964) (lf 893021) (lf 893021))) (node (node (lf 12349284500) (lf 1035937874518523976) (lf 12349284500) (lf 12349284500)) (node (lf 69823216672815) (lf 8486457137089800208438) (lf 69823216672815) (lf 69823216672815)) (node (lf 761947) (lf 891787497707847688) (lf 761947) (lf 761947)) (node (lf 3326231) (lf 792718202718519322) (lf 3326231) (lf 3326231))) (node (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 9371864833728054919240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162274341) (lf 999873890375893000) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 130849266401360) (lf 40134926082057)) (node (lf 846771849111306380) (lf 7822320301741961707564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 134702523580428) (lf 59928551661581) (lf 59928551661581)) (node (lf 811059) (lf 909808493555531796) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 14630838362) (lf 5435957257) (lf 5435957257)) (node (lf 855785096552530086) (lf 123159530176596) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 117112149942421) (lf 134701986283568) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310388959) (lf 909817289648668694) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 221205) (lf 1117009264881107028) (lf 221205) (lf 221205)) (node (lf 140200551866543) (lf 8265006138411358617658) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 7453223270889304653832) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 8781559990880253329434) (lf 3227943) (lf 3227943))) (node (node (lf 30239321546787) (lf 15435874344) (lf 30239321546787) (lf 30239321546787)) (node (lf 117111747289221) (lf 9371972920119112007752) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 8191020978444014092300) (lf 15504007367) (lf 15504007367)) (node (lf 3342673) (lf 7305703380186586021930) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7453376411968333201450) (lf 90117)) (node (lf 88858040197222780681601030) (lf 954863182198259752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 9150539935839179931724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 792710503452557324) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (node (lf 4228259887) (lf 9371846803936382615596) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 134699570298892) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 6272586620770541846548) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 106115288719513) (lf 123159932829786) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 16443179088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708849987774) (lf 891803990382395414) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 761877) (lf 1026940568519524363) (lf 761877) (lf 761877)) (node (lf 9371810785588751548590) (lf 7527172404258653405242) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12913288357382577569822) (lf 7010510420318724866056) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3424553) (lf 7453232293481722200100) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597573) (lf 3408225) (lf 882802289357127728) (lf 1597573)) (node (lf 1333091880732491784) (lf 1008916274136809512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15503777987) (lf 9150611997831264501844) (lf 15503777987) (lf 15503777987)) (node (lf 136354878750920) (lf 693631314334793740) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1663115) (lf 918817895927611416) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 112162400469046) (lf 16040452263) (lf 16040452263)) (node (lf 7449731147) (lf 134700107235348) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 7453223277486374420500) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235091) (lf 837769595577647158) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104749883086422042) (lf 7527109351664846848054) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526963769417) (lf 134705073340504) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260675) (lf 107757508788246) (lf 3260675) (lf 3260675))) (node (node (lf 122058542669978) (lf 7379472332187444281368) (lf 122058542669978) (lf 122058542669978)) (node (lf 9445602264933595545776) (lf 9372062984415078187066) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9371954918371161129118) (lf 792708307113869320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3359031) (lf 1071957877390688292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 107764488273988) (lf 2483134469)) (node (lf 26941055131685) (lf 1117015860944044072) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 630578722877046792) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291503) (lf 828755799320117260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253963) (lf 125353386082344) (lf 253963) (lf 253963)) (node (lf 12953460881) (lf 136351925076026) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502292496) (lf 909811795379175450) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583256) (lf 855785094202769428) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346069) (lf 1035930178205564986) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 8043681236124437119030) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 828743704423596040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 87650737709102135901454371) (lf 9371765728147973521432) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15235342531) (lf 9371927879724791709760) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 882780299661443080) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7453250308979743342630) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3506553) (lf 999903577189777470) (lf 73735)) (node (lf 103915728511147) (lf 7084369473998944649260) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 666609718516678668) (lf 14698520779) (lf 14698520779)) (node (lf 1958065) (lf 7453376395475658784780) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 12483387450) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 126457259802696) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 1071938082557263892) (lf 2007261) (lf 2007261))) (node (node (lf 3959644179) (lf 981896878281670732) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 761941) (lf 6051225685288554807304) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 999900282681540634) (lf 3391773) (lf 3391773))) (node (node (lf 10773096719422698307588) (lf 918828887084204072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 117111478853827) (lf 9371900862525073948744) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604257418382180388) (lf 6051198665889813790732) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162443) (lf 7305793449980110340134) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 909820589123387434) (lf 548871)) (node (lf 819750800901554310) (lf 900822184887795752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 76971182833676) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7379382255801213173892) (lf 100064886702087) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 120960038027460) (lf 134700106694676) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023603) (lf 7305604288900155785236) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 139652607492186) (lf 105565532897432) (lf 105565532897432)) (node (lf 135254830104774) (lf 134702925807678) (lf 135254830104774) (lf 135254830104774)) (node (lf 17249067233) (lf 909820588183601174) (lf 17249067233) (lf 17249067233))) (node (node (lf 253975) (lf 1026943867054456839) (lf 253975) (lf 253975)) (node (lf 9371806279240076607646) (lf 8412616119798322495546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025195679) (lf 747672310303211528) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 7453250307880231714852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3375461) (lf 909823887121399856) (lf 1204363)) (node (lf 10994466657705893576714) (lf 954875276826345512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933166964805) (lf 8486511200076538052698) (lf 48933166964805) (lf 48933166964805)) (node (lf 15235375275) (lf 828752500785184780) (lf 15235375275) (lf 15235375275))) (node (node (lf 95117487743109) (lf 1026904286984699928) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 134703328296982) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 6494001592850987663380) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558434312338) (lf 954863185621057590) (lf 116558434312338) (lf 116558434312338)) (node (lf 103916399583387) (lf 8486340043499488362550) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210304249880) (lf 6051162634893771505672) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3514795) (lf 111056043720726) (lf 3514795) (lf 3514795))) (node (node (lf 532505) (lf 109961363914776) (lf 532505) (lf 532505)) (node (lf 1153027620096901296) (lf 8412616123096857378880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6510338137) (lf 909828288926007304) (lf 6510338137) (lf 6510338137)) (node (lf 3522871) (lf 7305793448880598712356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 111063023157322) (lf 4630814725)) (node (lf 59926403964965) (lf 102266124582956) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514207752328) (lf 1103472077786349576) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958119) (lf 7453277316283856453644) (lf 1958119) (lf 1958119))) (node (node (lf 81605370723245044590002182) (lf 11543085067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 116561118134336) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 1103478676735262756) (lf 6107603027) (lf 6107603027)) (node (lf 16712130745) (lf 855765298430066708) (lf 16712130745) (lf 16712130745))) (node (node (lf 1677893641) (lf 981890281211904064) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956091) (lf 9150485880549023481910) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253801626) (lf 666607517010395144) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 9150449835259330035736) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9371981922920320254016) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 8191246156226359771144) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 792724799788285990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3375485) (lf 909834882237677636) (lf 1122439)) (node (lf 103915728511141) (lf 7379535393577343860780) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1103466580496564236) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 909804096448970764) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 13422878792) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 119860458373196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 46734814781461) (lf 1103512761730449446) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 891797393312530454) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 1144026463994478603) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691372703) (lf 9371972910223507357750) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 8191047997842755108872) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 882790194729222170) (lf 3277089) (lf 3277089))) (node (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 125908377182403) (lf 9150566955237920948296) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 828743704692031500) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 891803991590617126) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 855785096081817648) (lf 286739)) (node (lf 8486322024707295297670) (lf 1144016568389681192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 8486529206778466173004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023753) (lf 6272586616372495335436) (lf 15504023753) (lf 15504023753))) (node (node (lf 1138699) (lf 126452897726475) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 120960037978252) (lf 1103475377126588436) (lf 120960037978252) (lf 120960037978252)) (node (lf 1108019663920054450) (lf 8781343814799604269076) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 139653010145376) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16510599366) (lf 134703328460868) (lf 16510599366) (lf 16510599366)) (node (lf 17249018049) (lf 96762392346646) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 9371864826031473524794) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862863) (lf 7231889363602151653384) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 7453277329477995986980) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3506533) (lf 891817192172601406) (lf 1597587)) (node (lf 11745468587) (lf 1117004865827602472) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 9150621008329054142554) (lf 48933166964745) (lf 48933166964745)) (node (lf 15168258218) (lf 738667310608580620) (lf 15168258218) (lf 15168258218))) (node (node (lf 774698310208405636) (lf 327691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 16442392598) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7453232284685629177876) (lf 16712130743) (lf 16712130743))) (node (node (lf 84022336846697872777953286) (lf 1008906381418037302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816351084699) (lf 7527136373262611120182) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 7305541231908302716936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 6125057707475405668378) (lf 3211529) (lf 3211529))) (node (node (lf 794689) (lf 123155503644696) (lf 794689) (lf 794689)) (node (lf 5033746499) (lf 7822338327135587500096) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668572) (lf 7305766411889671651336) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506491) (lf 891802892078989348) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3473779) (lf 882809985938522174) (lf 13221568645)) (node (lf 59926672416781) (lf 116559775957036) (lf 59926672416781) (lf 59926672416781)) (node (lf 99739700883462732043010058) (lf 134702523547656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 882806691430170636) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433745) (lf 954857684640038923) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 126456722931776) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 1103492970386636836) (lf 6107586579) (lf 6107586579)) (node (lf 1007707) (lf 882786896731209748) (lf 1007707) (lf 1007707))) (node (node (lf 101715094446217) (lf 1008916276754251848) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638576148511) (lf 8265060179407863906358) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321755) (lf 792708304429301768) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 765696604954247194) (lf 3227927) (lf 3227927))) (node (node (lf 12013887651) (lf 8265042148516679974936) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 8265060189303468556360) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 8781559980984648679432) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 909828290939273254) (lf 3162439) (lf 3162439)))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 108857557385286) (lf 22541666230281)) (node (lf 846773498580123812) (lf 7822284272944942678060) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 1103473177566429196) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 747678904554274836) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 13691347020) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 136353133035596) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632852) (lf 1103489672657010736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529086) (lf 792723697592205334) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 981886983952621706) (lf 1026937269984591883) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911309487) (lf 7527136375461634375738) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008927827197329612) (lf 828752500516749320) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3309861) (lf 909811792493494298) (lf 3309861) (lf 3309861))) (node (node (lf 1026915284114751620) (lf 14630469672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377215173) (lf 9150593976835685220424) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 7453151215494289850380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244369) (lf 8781559997477323096102) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 7453340386469849055280) (lf 1106053)) (node (lf 26940786647049) (lf 1144019866924613672) (lf 26940786647049) (lf 26940786647049)) (node (lf 113812943986883) (lf 8265123246295321624660) (lf 113812943986883) (lf 113812943986883)) (node (lf 2040037) (lf 7231817308207136849932) (lf 2040037) (lf 2040037))) (node (node (lf 614411) (lf 819738704125280280) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9371981911925203976236) (lf 11745452199) (lf 11745452199)) (node (lf 6376005711) (lf 1103489670777962516) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 828752501322055700) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 16643981323) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 136354877866086) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 134703731114058) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 909831583300042774) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 10200875032) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 9371927876426256826426) (lf 141300197744817) (lf 141300197744817)) (node (lf 14967070879) (lf 7231916385199915925512) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 891813892295540772) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3424615) (lf 1071961177267748926) (lf 872488965)) (node (lf 12550791339) (lf 1144030862041055272) (lf 12550791339) (lf 12550791339)) (node (lf 48933703852041) (lf 9371981940512506298464) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315497005) (lf 7305658327697637818380) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 102263909990440) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 119859250413626) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 1103489671180615706) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023655) (lf 7453250299084138692628) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 918836587893719098) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 8486367065097252634678) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 5682263782215928414216) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326217) (lf 7010501423015074758682) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 139648178307096) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371864829330008408128) (lf 14161584323) (lf 14161584323)) (node (lf 17181712606) (lf 8191210127429340741640) (lf 17181712606) (lf 17181712606)) (node (lf 3277119) (lf 8781559996377811468324) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 891817185730150462) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 126455380754476) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 120410416455883) (lf 1103492968507588616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7453340366678639755276) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 12214919222) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 116561655005256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14295916691) (lf 1103478676869480486) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 8191264177221939052564) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101165338624136) (lf 1117002668079775816) (lf 101165338624136) (lf 101165338624136)) (node (lf 69823216672799) (lf 9150539923744552026166) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 909801896485765128) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 855785094605422618) (lf 3195163) (lf 3195163))) (node (node (lf 24741763391523) (lf 9150539907251877609496) (lf 24741763391523) (lf 24741763391523)) (node (lf 97926681079912863791333380) (lf 8043735289215570313288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 1071931485487562760) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293511) (lf 1071957877524906022) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846773498580074636) (lf 8043681230626878980140) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947140) (lf 101164466003980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 81369229344788) (lf 679987) (lf 679987))) (node (node (lf 401425) (lf 14630469643) (lf 401425) (lf 401425)) (node (lf 1107989974287311026) (lf 125358553464916) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510330671253) (lf 134702926594110) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310257855) (lf 90165322481686) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 221197) (lf 1144030862041055243) (lf 221197) (lf 221197)) (node (lf 140200551866527) (lf 8412580091001303466042) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451407) (lf 738665111048454152) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 84668301574170) (lf 3260711) (lf 3260711))) (node (node (lf 30239724216359) (lf 16643981352) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 9371981927318366765128) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 8781316788803793485836) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 7453277332776530870314) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 891806190077001770) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1035927976698888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 8486484170782192386124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 882782497342144524) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 134699570364428) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 828747003763834900) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 15033524320) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653250196) (lf 16443179096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153061708313116862) (lf 909818389160312854) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1279072873453092876) (lf 1026940571136852058) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 9371810785588751548574) (lf 7822320309438543102010) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101321435) (lf 7231871349203642138632) (lf 15101321435) (lf 15101321435)) (node (lf 3457321) (lf 747687703466000420) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3440993) (lf 882802289893998640) (lf 1204359)) (node (lf 1400875) (lf 1026930672914726952) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 9371981933915436531796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040878283) (lf 8781343810401557757964) (lf 16040878283) (lf 16040878283))) (node (node (lf 1155085) (lf 954846692946640920) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1103512760522489876) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 738671708118220820) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 900819990092513334) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559979) (lf 7822257256844736544822) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287234073) (lf 134706147213400) (lf 53332287234073) (lf 53332287234073)) (node (lf 3318163) (lf 909835981346619414) (lf 3318163) (lf 3318163))) (node (node (lf 532511) (lf 100065759117336) (lf 532511) (lf 532511)) (node (lf 1153027620231151800) (lf 7822320312737077985344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 855785093397463048) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 7453340379872779288612) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 108863999836230) (lf 4630618117)) (node (lf 26941055131661) (lf 1144037459110920232) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1103463281693196296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493358686254) (lf 7453250294686092181516) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385055) (lf 126452897726504) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 139650460008506) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 134700509823002) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307161204) (lf 909828289731313684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1677910025) (lf 1144016568389681163) (lf 1677910025) (lf 1677910025)) (node (lf 105565801365676) (lf 8265042165009354391606) (lf 105565801365676) (lf 105565801365676)) (node (lf 120410684874907) (lf 7010429355525432049672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7305658335394219212826) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 7084387477402337886232) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 9150593972437638709312) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 7453376393276635529224) (lf 1876195) (lf 1876195)) (node (lf 3408193) (lf 828759099599880230) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3539321) (lf 891820483728162884) (lf 188423)) (node (lf 97318390292621) (lf 7379517379178834346028) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 1103463281961631756) (lf 13893198019) (lf 13893198019)) (node (lf 2105521) (lf 891789697402585100) (lf 2105521) (lf 2105521))) (node (node (lf 1695903) (lf 12886007872) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569875) (lf 1103492970520854566) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 999880487445659668) (lf 2007229) (lf 2007229))) (node (node (lf 6107389979) (lf 1008918476045942860) (lf 6107389979) (lf 6107389979)) (node (lf 106115691405471) (lf 8486511180285328752694) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 7305604282303086018568) (lf 761933) (lf 761933)) (node (lf 3522845) (lf 7453340374375221149722) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 1026915279751708712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571876035) (lf 8265123239698251857992) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789637) (lf 6124985642184786214924) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 882796791798988838) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8191264189316566958122) (lf 155659)) (node (lf 1035923583015338118) (lf 954865381221548072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56629748359235) (lf 8486511192379956658252) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 76971719704588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900799099506311300) (lf 100064618266635) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243495) (lf 8265123224305089069100) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 1103466581033435156) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 15301959780) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 125359358771296) (lf 136352328261814) (lf 136352328261814)) (node (lf 14899888326) (lf 1103490773510832196) (lf 14899888326) (lf 14899888326)) (node (lf 17249067201) (lf 882802288551657494) (lf 17249067201) (lf 17249067201))) (node (node (lf 516127) (lf 1026943867054456843) (lf 516127) (lf 516127)) (node (lf 1581121) (lf 9150485882748046737466) (lf 1581121) (lf 1581121)) (node (lf 15101321423) (lf 747672310840082440) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 765702102512386084) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3391845) (lf 909823887658270768) (lf 1335435)) (node (lf 10994520702001000833034) (lf 981896874993221672) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 40136939708425) (lf 9150593986731289870426) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761226) (lf 7231862344203410636812) (lf 15973761226) (lf 15973761226))) (node (node (lf 112709673787525) (lf 1035911486239457304) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416572945) (lf 126456051843126) (lf 35737416572945) (lf 35737416572945)) (node (lf 16040714443) (lf 134703462531094) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 954863185889493046) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 9150422830154240180278) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 111056580591638) (lf 3547567) (lf 3547567))) (node (node (lf 794649) (lf 112160387203096) (lf 794649) (lf 794649)) (node (lf 1597507) (lf 8486403099391829803072) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 101164197216264) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 882795692287361060) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 12348751952) (lf 9463472261)) (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 792710505600253964) (lf 2089199) (lf 2089199))) (node (node (lf 1187979) (lf 11543863340) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 119859653066816) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 134702523777060) (lf 5704933443) (lf 5704933443)) (node (lf 17249018041) (lf 855765298966937620) (lf 17249018041) (lf 17249018041))) (node (node (lf 5972893717) (lf 918844280247222279) (lf 5972893717) (lf 5972893717)) (node (lf 35738356211759) (lf 9371846809433940754486) (lf 35738356211759) (lf 35738356211759)) (node (lf 990912328639266970) (lf 666607517547266056) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 9371810764144247308312) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 9372062987713613070400) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 909801896888844296) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 855785095410728998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3391869) (lf 909834882774548548) (lf 1368199)) (node (lf 97318390243469) (lf 9371783753541599313964) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1103472078054785036) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 13690830855) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 123158993305676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 51133264076821) (lf 1103492970789290026) (lf 51133264076821) (lf 51133264076821)) (node (lf 69826975227999) (lf 909811792090447894) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073868947) (lf 981901276328181844) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117047) (lf 9371981917422762115126) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 6125057697579801018376) (lf 15101305045) (lf 15101305045)) (node (lf 3326241) (lf 7453376403172240179226) (lf 3326241) (lf 3326241))) (node (node (lf 125355869642914) (lf 13422362664) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111747322053) (lf 9371927884122838220872) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 909818389563260966) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3539291) (lf 909828291610361904) (lf 548883)) (node (lf 26940786663461) (lf 954868679756480552) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027736542807803314182) (lf 9150611993433217990732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040039) (lf 6493947545257412608012) (lf 2040039) (lf 2040039))) (node (node (lf 106507) (lf 83571943735320) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 9371954890327439704108) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 6125057704176870785044) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 15436177510) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261784) (lf 126459138850916) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104774) (lf 134703462613062) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105569) (lf 96762929217558) (lf 2105569) (lf 2105569))) (node (node (lf 6375596059) (lf 1144039658134208523) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 8265096210403906191418) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862815) (lf 7453250292487068925960) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 792723699739787300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3539301) (lf 909831590682116158) (lf 1597603)) (node (lf 102815948431523) (lf 981901273039798312) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852101) (lf 8486529217773582450784) (lf 48933703852101) (lf 48933703852101)) (node (lf 130857051963562) (lf 8781388846397831544844) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 918813498284261508) (lf 1138728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132681310224) (lf 109963645616186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1071978770998051014) (lf 134706147213334) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114783975) (lf 747678907372978196) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256524826167014998022) (lf 1026920777309929483) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221098) (lf 7822284278442500816950) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357895706) (lf 7453115184498247565320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 6272631660065350516762) (lf 3227913) (lf 3227913))) (node (node (lf 6510092313) (lf 125354526933016) (lf 6510092313) (lf 6510092313)) (node (lf 6644359235) (lf 8043699256020504772672) (lf 6644359235) (lf 6644359235)) (node (lf 15101313244) (lf 7453340364479616499720) (lf 15101313244) (lf 15101313244)) (node (lf 3522875) (lf 909817290051633188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 882809986475393086) (lf 10000375941)) (node (lf 59926403915789) (lf 119858310889516) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175202411205714526218) (lf 1103486371437723656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718415) (lf 909828289194442764) (lf 17114718415) (lf 17114718415))) (node (node (lf 1695889) (lf 1008900880973791243) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 1745107) (lf 134701180911652) (lf 1745107) (lf 1745107)) (node (lf 1007675) (lf 891794095449096212) (lf 1007675) (lf 1007675))) (node (node (lf 101165338624136) (lf 1008916274136809483) (lf 101165338624136) (lf 101165338624136)) (node (lf 69823216705591) (lf 9150503894947532996662) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869909) (lf 101164196741128) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 7305703371390492999706) (lf 3277079) (lf 3277079))) (node (node (lf 15235113123) (lf 9150485864056349065240) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8412634141893413404744) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 74772696924168) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 101166210482214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 3506557) (lf 999907975236354118) (lf 40133852274697)) (node (lf 792728653582860428) (lf 9371810775139363586092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928551710733) (lf 747674512212148236) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007667) (lf 101165002047508) (lf 1007667) (lf 1007667))) (node (node (lf 139273) (lf 14228185172) (lf 139273) (lf 139273)) (node (lf 135802505339063) (lf 139651667968076) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 1103492971191943216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902398014) (lf 101166075904022) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 981886983751221386) (lf 1026937272601968724) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911309471) (lf 7822284280641524072506) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 909811793030365210) (lf 3162407) (lf 3162407))) (node (node (lf 125355869642884) (lf 15033172008) (lf 125355869642884) (lf 125355869642884)) (node (lf 117111478853765) (lf 9371954905720602493000) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238163494748198) (lf 666609716033650700) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3260753) (lf 91265371340838) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 855780691592855600) (lf 1138821)) (node (lf 1333091880732508196) (lf 918844280247222312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13490512067) (lf 9371927890719907987540) (lf 13490512067) (lf 13490512067)) (node (lf 1876169) (lf 7305604284502109274124) (lf 1876169) (lf 1876169))) (node (node (lf 1155211) (lf 819738704393715736) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (node (lf 7449747535) (lf 1103490770289606676) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 7010501419716539875348) (lf 2007269) (lf 2007269))) (node (node (lf 5704425491) (lf 16644137080) (lf 5704425491) (lf 5704425491)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426865737) (lf 16442392656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 104459510726678) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 864774695634141208) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 9371954898024021098554) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202699612367) (lf 7305703361494888349704) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 909828290805055524) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3457383) (lf 891820490707484740) (lf 1409359877)) (node (lf 12550758563) (lf 1026940568519524392) (lf 12550758563) (lf 12550758563)) (node (lf 12101460473106039095364) (lf 9372063005305799114848) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1639370194458083372) (lf 7453232280287582666764) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 253969) (lf 109960223064104) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 123157785346106) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 1103490770692259866) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 7453277320681902964756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 981886979388424203) (lf 1253401) (lf 1253401)) (node (lf 855786745484361882) (lf 9150449851752004452406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439179) (lf 6051198663690790535176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 7305649328194964455450) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 6863008534118911098904) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 17181712604) (lf 7305793433487435923464) (lf 17181712604) (lf 17181712604)) (node (lf 3309887) (lf 90165859713060) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 909831583702794302) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 136350985551916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893214411) (lf 134699301863432) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7453367388276404027404) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 12214255627) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 119860189937736) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 134702523793446) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 8781559987581718446100) (lf 2105589) (lf 2105589))) (node (node (lf 12349284488) (lf 1144024265575612488) (lf 12349284488) (lf 12349284488)) (node (lf 96111964126363120197550110) (lf 9371900852629469298742) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321741) (lf 74772159578120) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 891813891624452122) (lf 3244315) (lf 3244315))) (node (node (lf 55528088969251) (lf 8412697165899917639704) (lf 55528088969251) (lf 55528088969251)) (node (lf 97926681115943859833552900) (lf 8265096218100487585864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134604257418382426148) (lf 8781650052977196253192) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342663) (lf 7453340380972290916390) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 8265042159511796252716) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1103489670241091596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 111830139851395718072385586) (lf 81369766215700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 663569) (lf 14630871130) (lf 663569) (lf 663569)) (node (lf 1107986675685277862) (lf 126458065109076) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1098999269653364932) (lf 134703329247300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773386943) (lf 90165859352598) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 761883) (lf 1144030862913814612) (lf 761883) (lf 761883)) (node (lf 140200551833775) (lf 8486367067296275890234) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451359) (lf 738665111585325064) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 1071941381092212762) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 17046683688) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377182341) (lf 9372062992111659581512) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 693631310174011404) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 792726998811541546) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 891806190613872682) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1144014369366392872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 891789696731103244) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 110511187435657) (lf 83571943604235) (lf 110511187435657) (lf 110511187435657)) (node (lf 3154468903) (lf 9371864818334892130348) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1103503963892465676) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023651) (lf 7010456383720266088468) (lf 2023651) (lf 2023651))) (node (node (lf 96766755176584) (lf 15301640199) (lf 96766755176584) (lf 96766755176584)) (node (lf 136901614297241) (lf 126458467762266) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967005383) (lf 1103492972131467326) (lf 14967005383) (lf 14967005383)) (node (lf 17249067257) (lf 91265370996758) (lf 17249067257) (lf 17249067257))) (node (node (lf 1302559) (lf 1144034160575987723) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751483038) (lf 8043681238323460374586) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 747687704002871332) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3490145) (lf 7453376415266868084784) (lf 1335431)) (node (lf 32438613270563) (lf 1117002666804314152) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 9372062998708729348180) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 6125057699778824273932) (lf 16040878251) (lf 16040878251))) (node (node (lf 5167751181) (lf 954846689523597323) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 134701180551190) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 738671708655091732) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 900819990360948790) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 8264979114614571089974) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 5460866824533992112136) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 108857020432406) (lf 3350935) (lf 3350935))) (node (node (lf 794655) (lf 102264782405656) (lf 794655) (lf 794655)) (node (lf 1153027620231151792) (lf 8043681241621995257920) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338141) (lf 882806691161735176) (lf 6510338141) (lf 6510338141)) (node (lf 3424567) (lf 855774094523088932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 108863999901766) (lf 2483200005)) (node (lf 59926672416811) (lf 1117019159478976552) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512009) (lf 134699301388296) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740299874350) (lf 765688908372852748) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 647199) (lf 126453166161960) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 134700509888538) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1693419988264583256) (lf 101165002588180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972893719) (lf 900825483422728199) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 8412616117599299239990) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 7305577260705321746440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 7453232287984164061210) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 7379535382582227583000) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 9371954901322555981888) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 891787498379329544) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 7305703377987562766374) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3187075) (lf 891820484265033796) (lf 319495)) (node (lf 95119232770189) (lf 9371765739143089799212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 666609718919331852) (lf 14698537163) (lf 14698537163)) (node (lf 17181819056) (lf 891789697939456012) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695919) (lf 12885426187) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 134701315129382) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 738675003700232214) (lf 1810621) (lf 1810621))) (node (node (lf 85232590957989897410068490) (lf 1026932871938015243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 9150593966940080570422) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305051) (lf 7453178234893030866952) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 7305793443383040573466) (lf 3178785) (lf 3178785))) (node (node (lf 125905692565667) (lf 12214255656) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 8412697192288196706376) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789605) (lf 6272559594774731063308) (lf 15369789605) (lf 15369789605)) (node (lf 3342667) (lf 882796792335859750) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 8781559999676346351658) (lf 286731)) (node (lf 1035927981061849222) (lf 981886979388424232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630151028807) (lf 9150593979034708475980) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 6051225687487578062860) (lf 1892581) (lf 1892581))) (node (node (lf 900803497552822404) (lf 102263909990407) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468967) (lf 9150566939844758159404) (lf 7449468967) (lf 7449468967)) (node (lf 120960038027404) (lf 1103472078591655956) (lf 120960038027404) (lf 120960038027404)) (node (lf 1859763) (lf 693635711844433940) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 126458870415456) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16510599378) (lf 1103492972534120516) (lf 16510599378) (lf 16510599378)) (node (lf 2105593) (lf 891809487940616214) (lf 2105593) (lf 2105593))) (node (node (lf 778271) (lf 1026943869671735392) (lf 778271) (lf 778271)) (node (lf 4362592305) (lf 9371846811632964010042) (lf 4362592305) (lf 4362592305)) (node (lf 17114603743) (lf 8191102041038283653128) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 828759099465662500) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3424613) (lf 96762929479728) (lf 1597579)) (node (lf 10994520702000933650442) (lf 1008918473160097832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933703852103) (lf 8486529214475047567450) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761194) (lf 7305649320498383061004) (lf 15973761194) (lf 15973761194))) (node (node (lf 112711552868493) (lf 1116976279532273688) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966972615) (lf 134703730999318) (lf 14966972615) (lf 14966972615)) (node (lf 17114800375) (lf 7231871355800711905300) (lf 17114800375) (lf 17114800375))) (node (node (lf 116558232961156) (lf 981884783653765174) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911276699) (lf 9371783759039157452854) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 6493884492663606050824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1071967769371164694) (lf 3383707) (lf 3383707))) (node (node (lf 532497) (lf 116558433779736) (lf 532497) (lf 532497)) (node (lf 4765294659) (lf 9150485886046581620800) (lf 4765294659) (lf 4765294659)) (node (lf 6510288977) (lf 101164197281800) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 882795692824231972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 130854232637520) (lf 10000343173)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 1103475376321282056) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958095) (lf 792710506137124876) (lf 1958095) (lf 1958095))) (node (node (lf 1187975) (lf 837764098019508268) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 123158187999296) (lf 3959840787) (lf 3959840787)) (node (lf 5704933395) (lf 1103486373316771876) (lf 5704933395) (lf 5704933395)) (node (lf 1153058410315284664) (lf 7453367392674450538516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48929945329673) (lf 954873081225707592) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956087) (lf 7822338321638029361206) (lf 69823350956087) (lf 69823350956087)) (node (lf 999919527894007962) (lf 738665108095549448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 7305676349792728727578) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 7527172385566955733016) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 7822338331533634011208) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 909801897425715208) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 882806693175001126) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3416479) (lf 107758045757508) (lf 1630343)) (node (lf 103915728511117) (lf 7379562415175108132908) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 738667312957390860) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 76971720179724) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 13691314252) (lf 139277) (lf 139277)) (node (lf 105015777091763) (lf 125358016593996) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 134701583630378) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438225983) (lf 84668301131798) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 837756402512576650) (lf 1008922873824018516) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117039) (lf 9372062982216054931510) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 6272631650169745866760) (lf 15101305037) (lf 15101305037)) (node (lf 3359011) (lf 891797393983979546) (lf 3359011) (lf 3359011))) (node (node (lf 1026915284114751620) (lf 13690830888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 8412724213885960978504) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 909818390100131878) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 101166881636400) (lf 548899)) (node (lf 22542605918217) (lf 1008911876090232872) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106405347334) (lf 9371972922318135263308) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1892553) (lf 828747003226963980) (lf 1892553) (lf 1892553))) (node (node (lf 221195) (lf 10201653272) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 6272631656766815633428) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 16643981319) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 134703462678598) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105537) (lf 111063023042582) (lf 2105537) (lf 2105537))) (node (node (lf 4228112407) (lf 1144039659006836836) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 9371900854828492554298) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 8781415865796572561416) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 792723700276658212) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 104465953325118) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1008922871206674472) (lf 11611234467) (lf 11611234467)) (node (lf 44535120437257) (lf 9371972933313251541088) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693645) (lf 828753600296828940) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 100064618266664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 112162668904506) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 1103472078994309146) (lf 44535523156041) (lf 44535523156041)) (node (lf 2089207) (lf 747678907909849108) (lf 2089207) (lf 2089207))) (node (node (lf 10256632912558071889926) (lf 1026920779927552054) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855787295844221082) (lf 8265006136212335362102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584816600607743361050) (lf 630578719991365640) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 6493992588950267789338) (lf 3260681) (lf 3260681))) (node (node (lf 10625756967207314849808) (lf 126454038577176) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 140752589668572) (lf 855758701360300040) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211583) (lf 909817290588504100) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 7453376422963449479230) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 123156845821996) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500821782538) (lf 1103489669972656136) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718383) (lf 101164465651724) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302667) (lf 1026915279751708683) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 139650862661696) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 134701180977188) (lf 14698586323) (lf 14698586323)) (node (lf 1007725) (lf 891794095985967124) (lf 1007725) (lf 1007725))) (node (node (lf 10268868744) (lf 1008916277022687304) (lf 10268868744) (lf 10268868744)) (node (lf 69823216705567) (lf 8265096208204882935862) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869901) (lf 855758700152012808) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 7453277323980437848090) (lf 3293463) (lf 3293463))) (node (node (lf 8338730055520019054755) (lf 9371846792941266337816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021381) (lf 9150503904843137646664) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930162520133) (lf 999873890375827464) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 101166210547750) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134926016521) (lf 3539325) (lf 999910174259544138) (lf 40134926016521)) (node (lf 846773498580123788) (lf 7527172396562072010796) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388872717) (lf 792710508485935116) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 855765297221779476) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 14227767307) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 134701986218032) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544365527102) (lf 891802890870751254) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8043618172539877081226) (lf 1035944471588290644) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200551866551) (lf 8043645209526441345082) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701915) (lf 7305649318299359805448) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 8191264180520473935898) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 15301640232) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9150611991234194735176) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012120989734) (lf 666609716570521612) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293521) (lf 828759099868315690) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 7305793455477668479024) (lf 1204357)) (node (lf 1333088032240467976) (lf 954873077803057192) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13893181639) (lf 9150593983432754987092) (lf 13893181639) (lf 13893181639)) (node (lf 16711983305) (lf 7453178237092054122508) (lf 16711983305) (lf 16711983305))) (node (node (lf 1269899) (lf 864774695634010119) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (node (lf 5302214727) (lf 1103492969312894996) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 7231862348601457147924) (lf 2007253) (lf 2007253))) (node (node (lf 5704458261) (lf 17046683659) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957909018) (lf 139654620758136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972287513) (lf 134705073340496) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 891820483057057814) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1008889885857480728) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 9371972912422530613306) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587343) (lf 7453277314084833198088) (lf 17114587343) (lf 17114587343)) (node (lf 3244337) (lf 101166076264484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3539303) (lf 909834889216999492) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1144034160575987752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12101460469257547055112) (lf 9371981942711529554020) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1957999) (lf 747674509326467084) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 116557292929064) (lf 385041) (lf 385041)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 909811794976522266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 792714903646765076) (lf 2023607) (lf 2023607))) (node (node (lf 1677910037) (lf 1026922976333217803) (lf 1677910037) (lf 1677910037)) (node (lf 12953559227) (lf 7527172402059630149686) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 6124985639985762959368) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 2886000675) (lf 7084369463003828371480) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7453367386077380771848) (lf 1859683) (lf 1859683)) (node (lf 3326271) (lf 999889283538616356) (lf 3326271) (lf 3326271)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 909831584239665214) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 139649520484396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 120410282221763) (lf 134699301928968) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 882782498147827724) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728707) (lf 101166210834470) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 81369766690836) (lf 2105565) (lf 2105565))) (node (node (lf 101165338624136) (lf 1144024264971190283) (lf 101165338624136) (lf 101165338624136)) (node (lf 96114251522628260181950494) (lf 8412697182392592056374) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794717) (lf 74772696449032) (lf 794717) (lf 794717)) (node (lf 3326235) (lf 909828290133966874) (lf 3326235) (lf 3326235))) (node (node (lf 24741763391493) (lf 9150593950447406153752) (lf 24741763391493) (lf 24741763391493)) (node (lf 97926681115943860034904068) (lf 8412670170690432434248) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134604253569890156580) (lf 666609712141336588) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424585) (lf 855775194034716710) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 8412616112101741101100) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939107644646129676) (lf 1103490769752735756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 6051225691885624573972) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 15033171975) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974287311014) (lf 136353669906516) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1098999269653364884) (lf 134703463465030) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153061708850118878) (lf 999889283538255894) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1812111373) (lf 1008926169741606923) (lf 1812111373) (lf 1812111373)) (node (lf 140200551833759) (lf 9150449853951027707962) (lf 140200551833759) (lf 140200551833759)) (node (lf 12913153249393756454942) (lf 8781388844198808289288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247))) (node (node (lf 56628540153895) (lf 837769590141796392) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172896167502018) (lf 8265096220299510841420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 738667307118805004) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 909828291207708714) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p38890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a28f3c2c101d11f4e3e988670fde13128f2c06d052a03a28f1c437097d4786040916da2da06da8eec193012e47728efc2e10ef9477608682e122a5476e01d80a88e97032c3a591d9903a211c32451d7a2d61e328e9c49700c60ecc8e951d580c6474e2188412a39b473406551d190ce1fbc26051cf80c610c420b511fa23e032a8e6c74722d601fa3a6c74d0195472e3c688570ea647222c1c6ef0b050d7e377835ea393018c0a28134a34f16b48d342e3a2d61fca16fc2e305be1cba8e3c7430195471630781eca387090415841f583ea0812427c86f109e19f28e0c34b13fd46fe0318217007e01ea8dec31b06b946ee8b5879ea283018c03e91410e6146e60a280f504320a043be51b7871e0ad2892c5ad09891df6031915d103a1df41018013000e44928aec0630e721d5c8ae51b580c6051409c47bb908a1eea89ac0cb226a06da8d9c24105891d768ac875ca3630ebc24c91378032032c89b871ca35f20743c847d190ae1f428d6c1c704ed1f763e087dc8e7b1cf406551ab80ae099c8d4c1c703d51d163a280caa13b032c84e84bea34f032c262909da13a1d0a8d2c1030589468e15f8276a28b07148a251a1a2d61d028cfc10d026508a618d8228a21f01b4887519d813208a23c2c785230d466e8c48860a30f1a548c347858f0a21828ccc34b07211e1642587850439465e43e87af90de1eba3b4d1590ed14656081826d0589464e12082b2a3230274081826d2255463e14a820aa31b1b148c5c6db10b621bc436518990961e128bfc09f22fd440634a84cb0a421554880472b8e56200a887c295221d461e35186c4a30b08ac896d12d0f19203e437880ea30715d4287514fa2b21e3242ec85f10b9430e3a580ca8d8f1a5435186c70996155442d84f30ffb21bc3fe47898f12430c15750f3837e453c88c47ad872243cc3d65181833a0e2a8bfc10f02e945f61648355063d21e643d887921f545ee25985a2a2f304043935177845645d606591370f1545ce4338788a2e30e3415a516f90ae1de28b6c76922d7215c39a516580ce08648b2516980ca04d28a9c06522a5456e43d87ac8e7f456c39f51678f16456e8ad82b0a2cb00f403d509790d21cfa426d11705611cbe33e86db212e213237ac72f0de9457e34a872f21f5453e1158777229721a43c5477580ce457a39ec74310ce1cf2393c09d22951c963ee80cb0e4e1d3238dc7750efa1c6c39287310fb6453a8b1c7470195453e8a7807ea2c3215c3eb515f837e08128aec07b000a04ca8adc8690f39455e8ab80caa2ab4554065515990ae1d4a8abc75310ae1d1a8aac749216a04ca8a9c0cb0e8e1c86390875302754546065874b05661e8639287a0a29f00242095113813a444a8a6c8670e9d452e02680b2a26301948984089827a02228a4c065007e03d40a2914780f6445606591150e614516150806d05e6082a890d1210ee9450e0c88132a2831c6c3a78134a27f219c3ba513d80d602223adc8690eb544ee43387d2a273032c3a387210fae104289bc8690e89447e88f874aa26b44543b3513381a20b12898c10d225f032c3a3912d8e421d4c09a512b80ae02ca894c1530111449e3aa88450ef54496099807b22471d3c890c8670e61447e101911d8e4a1df288dc04d011107d63be80cb0e4a1d2a0f6c1ed004207d20b9c09f02e544660df8202a22f032c3cd911590ce1d0a889c0550165444606880d30715443e0e2820a811f01ac047510d8d4643fc379510b804600d40f5508b8de61cbe43c872f10d721ac36d4177813e05da1c2c6a321150e0e1c280e30705442638486530e01441e35f830305a60bea3d5c69f07da15c427e472d8e5a1eaa882c69f0d9d440e0e781d10d25440627988030d8e1cae3958862a1ff21e439788590d8543f635286c2a1f71a8c87550dda1ba1eb2394c85d0e521f1c1c850f9854e0e4287bc6b30d361c4c18286cea1eb42bc01b50f38e5e1f0a878c6ab0de943be3e187a390f61e8a876c5b10ffa21bc41150eb8da21bd2874c6950d4e1b12873c1ff05cd1ffe42f87fea1cb1abc38050e3822a1a4a870c05b03dd1ece40988290f65437e3fd880d90f6203286ec87b10b12146299867d1022217c42850db85860aec07450d9853a08fa86bc57107ee122a86ac56b08c6122a869c5b121a3217442f8824a19f1aac1a782e6a19b007c0198400839307240e3833aa19701ac0828088a1930444093509b877e426a863c127006207c2862c2b10eea430e433879aa1830d0419d50bf81a203542d186b70a2142f61a186e8a17701bc35d8424a17300240028001093210bc2088135216f1f6485ac8450ea9180621285f90c021a4a859c6970bc642c636d882f10be21c2857c1c903961a4a286c6bb0a1a01bc2548424a15b12cc07450ab8ade123a854c6870d1a143a853c4970985205e4338816a14b15bc24950a38d361abc36750a180d60414046509f80d61124046509d90ce1fba84dc0a3095211aa289c5130d12143284cc6db072221b443787c4a12f21ec4355095839a08fa849c6950d8a177442d882d90de20b2848c2590f2f1b6c3cb884b10e5423e2b786e8a11b154c299508b8d8a1bcc844c859210f21ec43c5085822e05c2841c6950a461b22840c6950d4e1b1a26dc4d909b600da83fc6d505920d2418e507d839a0a6c109507b83fe0872361c6950d85) (ReplayFast.packedGroup 6 0x13de34c84f689eb1a6427a44f38d3213ca117c099045d116604d84588d8b1a5436246f18da21bc218ec6d5063914de36985368a671b4c29948458da64232191c6d506450c8636a8320863f1b5418f46c98d2a1b22278c69909e11bce36886f28def1b4437b422d813208b22f1c6970bc5176e34b85da8bbb1a5c2ee483b90be20ea3efc85f0fbd1e9e42f87a68f07217c3c1482f90be20ba414c86f10a51fa643787e88f2b21bc3ca476390de1d8a38fc8570e3d202642b88088fc7219c8e347cb90ce1f8a3e4c7cb0f911ed63e587b48f331f2c3cc47878f961e1a3b2c7cb0ec9209e4148826902720a440948039052200a3f6c8290fd920f6425883c8fd7212c3f547e190961f82418c84b1061070e43d81c2906f21ec41b47c18f82212240fc7c1103d1fe63e087f8903b20744234773903a1dca40dc8451035202e422880a8ed721143b5471d90d21c723e7c8690f9d1dc643487708db721dc36d485590ea1b6a429c86d0db5210643986da8edf21c436d467d90aa19f2391c8530cf918f6420863c83871dbc0e140198e46006238fc71f00311c7638e8018a3ef0c6c0c9828906b947b603391eca28704340329142a3e30404026913ca31f01b48c751058d62441286cc0a121b1432602d90c888d7028c23540bb813a02ea05bc09d016d082e036820a842701b4109420f80da083a106c06d041908460368210847f028411f50958142425227fc69f09fd10960378424811701ac045409180d6024205ac09d016902ce04e80b28173027405c45eb8d3a17aa282c69f0a09140634f850089fb1a7c27e45038d3e140a046c06b01191b3e34d86cea10b027c8424171813e05c20b7c09f02dd05d604f8174a1430144850507d80da41f28f7c70b0dd14786035849501d20a947f9849d1fd91e263c4822a9c97392c7ab51cb82f634d28dec5af087647828dbc5d1006d1e7e0a8900a8e6b1cd442b879f0569459607b9164a33f1c542d95193868609ca725c17b1c9546162238f7309323db28aec17b1ca93b160bd81791be504d614181348ea705e4762413581f60e3c1574089826a1d4c7ee901b1eca400478d8089225705ec72d40899eca04340c88097225a0134080806b011244aa896c10123ed44ae0df828100ce46123c5c21505611d4e3a98f571f923fec788809703260c6c0868067051a06fc17092228ea71c9c3a9878b22533d44722c17b1c891e2e3c58eed21e705ec704478b837e026414190f31c3e03c4122838f04561e2c434879d056543ce1708197037e0264141831b045e1e2c43487b7071e46f23a9cf470e9f05ec71e472780d6040402683a90ea63d44785808902020a0c82f874f10ce1e6c07d838f23261c9a3a9d0f30ea63bb288cc04d020201ac044475385c2065c0df804d02020a0c88c88570ea63d7a88cc09902021e348fb822a8ea7019c0358753241644a474650f3837e0264141831b045e1e3442b8753009a04040358089009a0404035905f1e2e05e48948e78a0bf064c03382e1233d0ea61d48f468f2304343bcc06522590ea6026810100d60224782810d00ca064c7e1831b02020a0c8968778826b0ea47ee901b1eca36d478d810d032204d23a1c10d03221cc4433874f239104d60a280f70432019c82e813520be1d3c21d886723e11c868fd849b0b5a1d0c43387ef09850ea639083a91f923f0c6c48f471e0a0c6c0c9810d02f23acc8e5805501320a0c117822d037206f412081eb1f051de604c809d045e08b40de824122563e0a3aad211032603dc031831b01320a0c8cf874f0eaa1d4c433884510ae1cc43bc878f0f7208b415591bc8ef3018c04c915d103a1e448f7822e87530a341d482e11dda3c446ad8f0b012e086407b831b037e08bc3c588690f3a46da1d4c3a91ace3d5c776819723710ea61468067012e064c879831b037e08bc3c6878b10ae21a43a987790f6e44648de83a9071a486c788919f027a0c2a90dc19300ce4882879c193051a486c7fd4721a43a1c848798fc91f8636247a38f051c7a0a0c04c831b03260434122822d0f1a215c3a98063026a48460a48feea1e70b849088eec8e434874879921d012e064c90f8fc91f8636247828e3d05060c6c031810d048a1c84116521f8326025c033828d243e3fec788831b037e0434911c22f0e431c843c6521f851a019c0c98097243e0c6c0df822f0f1a215c3a987792232488610c8d5b021a04ea90fc28d0326486e7858d950432486a90ecfdd20363d948008db51cb60a0404b81bf043203dc1229167045543ce7a38d671eae387c7a88067051a086404a824521e5486e07b877d0292402a90cc5a3242f13742a652158c9a484e3848704a423025c14682e11e22356c7858e09043203dc18d81bf048a459c11747bd903a1ef2907c6df0dce0e8a1d4d015043236aa1d0c3a90dc20e823f3c7c10fcd483602890caa417042c09f8132a41300cc20352078c420c32902c1c50546480e03685ff04191d2621085108197032c3a48845103615fa900c06b00a202328ffc427098947f630b808ca3f703fc24d80caa3f31d2406551f784821c9a8fac02700421f5e223808c8e7b1cf4054474781961d1c42b87d7239d47ce89d8730a3a3032c8e887428e4b018c04d872523a547c639880808ed31da40db51ef800e01ea8f6c287223147ae3ea87e590d21f928f4c0a10526)) (q (ReplayFast.packedGroup 6 0x3be47dc886705ba490c37586fd248e3eea91fcdd10482459c8dc8fb4a2e300d42014fdda2e23f72864c7e30e9a1cc43ee90c89fbb03ac0df8fdd23ba090402b9220a3ab1cc491f8738a25310ec0404ff19db606fc033827f01323af404e80892252085410c8d791ace373402b818901fe3fc2894cedb037e3af407d91291ace475474680551dda05148b391dd1e7e48b61209220a3ab06fc13f814b22ca459c3988f3f22e6015c91651299db61d9c894805500ae3f748b8c14b028a39e2864c07f001210427eed16702f23a8a76dcf051e8d3af676d8f5723e2054c0bc8ebc9db73b6c7a891f102a63aee0bc8eba9dbb126c76e81a120193b7624a849d01d20a94807467d8f6a19f276dc04d0202026413f8edb1e8e3dcc03381bf01fe0234776818b225a08ac8a587450932111c7b64edb84fe0264026810100d602740448f0500ce06fc07d91f102a648b46e9c18922963b6c3a24dd181f647ea3b3c0fb03123c140df806704fe02640448edd00aa3f7406980d10202356c6e6810d22e204f49208dcf0b5e374486187e3235e1d9c11791d5036d374609e8d5b093612748648dd11ba6090412186fd1af20e2c1c4833f249307240f5517180aa03ec0c481bf00ce09fc04c9249218644748d787a1040608bc16e831722e20e02924cd5b093612746e88dd30dfa490c92081471b9d490e1c58389067e0cec90fc2d9024d3f767828edd0312490c7ee813d1ab6043402a9229219306fc13f91489fbb02247828edd248603ec62d827f243e35e402a81bf0166432412082dd1fba08aa7f8cdc5218646bc9164dc5892a126c24c849d1ba237146e981a100de3fc2921c055247b054c89e4edda48648f476e923aa48f1274922d0c3103a191a76ec13d037e09fc026922d03121e348ac8179244639e276dc179092a3b6424d849d1db63b740d08ff0a487040491d524185ba457c6ad523f8f4245c491b522ba4560e0291ed1f1247705e46a45239804e07aa91bc1bf227e45cc8bec203045e0b7418b8380a25303dc0df827f0166090489450c980ae46e405a90c9026209c419d857122fa1ba20f9d0af03e548d68b5807ea46712c4918c3b7084948be21d9048a45b48a4115516781ee09fc12191669fbb3f743c6522b854a1bfa914c2410165489e35b86fea44b0644911c10d22d148860f581cb0c65487e0df921d84fe090c894521b876e110c20252118fde12fa905d0b522d147f637e82a5071147ee0df91dd84fe44a28e4d0b10bc1457e8f6912722853fc615280e89e0b02248af8ff11b1247743a78ff11b12086c7c180fb04fe015c782824102f23acc86bc84b03da00c409790d7017544962f484049fdf0e341864f059e0a04347f791c90e624494003822b0f1a456443451e388861802892d12500f9478643990c9024e179c089869305ea1b2c18851d5862e0e341c0515fa2be47546c451dd828a3c128eac0fb1e0a47547f751db8bd207b28eac14523921cc48928080a39304348e3d14d10d146f61db8404a37301540988127017600c486b81f2a2fb0e6418787070705459e0de803f0456475c03d515f81123fc63a7809d020247c409e80fb031209fc04c8f0500ca04347f8912ea2931de41154ff1a3c206847f8849b1fd944a68b3822aa24b10ec7f643bb877a0eec349511ba246450a851c7072145417638586b70b1e1bfa3aac07b0e4f1cc417fd14d22d1022617f80891c9508b6027913c81130bfc894822d05020bfc0df872722961e740448f651c3e0e3c077824505650226116808905ba06fc14082ff0e4e1e3c3dd817b0eaa396a393c22b0e4e091470f501b8ef642d409d4fdda2de47b2393c22f04560c6c1228e5a85ff08b404482dd05fe1c9c80d8f571ff6367c144831b037e08bc3c691591e2238f60a291428e4f0bfc116808905ba1c9c6ca88671e151ede35f83008e4f08b417f808905ba1c9c6da88671e351c9e0df828105ba1c9c10c8d67071e0c6c8fb822f22961eda393c1bf05020b748f68777229608bc18d8d6710ce3bb21d4d15902750bfe17f8f5702f23af48f8815320290bfe1168281009a0404033808905ba1c9c78d90011eca0644086809901f647c4046813d088e04cc82e9057216a12648fc42f985f21a2c17f422d81120b747a38fdd1f863f2418d8289075238f4122822d0f1e1eec3aac38f23ed0ea67a38fdd1f863f2404482dd075236243aa8f0487533f741d48fc88e4303fc390510d832a44c2878c06323791e2613f87888e7b025439e41f580ce07d237ac6d10de9180603786008e4b127c392471b80d21c6a863c18b22911436286850e84530264114508d81f2478a43dc49b2249160e253858290ef0a348ee48758da2457a1c2c6d1070921ce02d90c690e3062c905486f80d647f23ebc06f0fad21b6082911a90d3062c8e44867831646e242fc49923a9215e04a91da90a71b548be484b80b607aa424c6d12219211e36890f080ff018c03f407b80c601ea03ec06300f9020603180808a6b1b4c29a45318da614c22efc6970bbd178634b85e08407019c10140a9812a02a2115c0990455059e04b8166882b01a420a441380d2104a22ac09b08a910460348410883301a420c441780d2105a104c067041108160338204840f019c103413b80ca04ea09bc065026d04e603281388267019409944538136114a22bc09b08ad) (q (ReplayFast.packedGroup 6 0xb7437591430c8e198c7974e6d872e0a5c04c82c5048208ac8a587451cb705ec3318e69093a39b23a9c49b0fc50f7e14383df0e6206fc8b9822b0482396c3a981032225396e1ef8731050e06fc8b9822b0482040c14b839705890f7e14b91bf07be0e5c8c88f9c87bf040c14381bf0132019c8ca82c50482198c1158fb51f063eea1a9ce5b1eca06343a78e5b0112060c1a983df1ec93c467b9843b1ee90f7e7ee82171e7e387c01d8287037e3c4403e87310e6645cc3e7822b048206040538e8d00b6212c0f680310baa17a40978f6909ce0f7a788cfdd042e3cfc14381bf1dda0b84788822b048207b42f48f6908723dd21a9cf651fda3ee41a98731237e3e921a9c287037e44fc8b991ed06a608ba7f6cf651f723f7614391df1dd93f261ce86e89f73085c7d2d1911e7d3e4e21d807d1df31cec3fc84c49cb71d3c0c18e5b042e022477c912b0112060c3a78e5b042e3be414381bf063608bc3c6915920be43ca77ccf93050e06fc18d822f0f1a456482f8ef89e3719943744ef9a3223be272dc0890306396c3a74eb3a1de0e4272dc287037e3acc78d831b045e1e348b591bf00f63be401d8e5a9d673acc143877d05c244ac1438eb30efa0b8408687271f2746447d24e5ba32238223a7c1830112396c3a78d671f263bb27dbc65f0dfd3e4e0c5810500d60a5c14381bf0132019c7c982c5048208ac8a58745092a3f0c7bb81a11f6e3ee27e1c49b1ee53ee674680e9013a060470f4fb79ebe374e0828dd29f270e5c7af474f8e9e04147abc10323951d3e3a78f571ab53e0e8a5849d0e893d5e6d591cb072e064414b8287037e02640338f571e0b3c143a24f57813a37146e6474f82f61d3a75ec64d0c611d3e3a78e551d8a374e027923c8e9f374c0c48287037e1d3c120822b0f1a45649118f169ba70a5c14381bf00ce0e5c75e82c5048208ac04e806b0132374a7a3c287037e02640339163218645bc8d7917c9e0b0b148a582410455396e0448e5b020a040c8e58d669cb7060c0448e5b1eca359c7768f051c3e3d1c0c08e8c9e8f0b847828e1f031a3d1c79f920d02a63d7a7a3c287037e09241158f118f1a456409c4f05850e06fc8bc824104561e348ac8eed00ce0b844388e8d1d7a3d7a72dc17b1cb53b762a9876e9db712748e84e5b8112060c14381bf1cb639ae6da831b045e1e348ac905f1ab5396e14381bf1db639ac72d4edb83120a1c0df809900ce45e4120822b22961d1476d81791d9240d475ec06b1d793b6e0df828722f20904115878d22b2417c0268f2b09321f5c7924ebd82a621b2759c19303223c6a735c31b045e38243c68d89a2b2417a3a7d1790166015491d41839e8e1d3c0448103030636240318f47012e3f0c8c88f83037a062407a81791d66015405982410cc63fcc7f6828b093a45da731c49d0fc539760d083809c9715c437441839e8e060c3a74e3187120b4419d418381123d1c0c18fd286cb0d94074474383421d0a6e8c4d50f55367e2d784be9a930ebc2084cc38c9e03a20c1c06b10da054c0bc8eb2811302240c19014997f017c20047918bda10920c1c08903063ffa3c4c3bb08091d0e15290ac85ff1714319418381123d7c0bd80891ebe022472a818301120bfc6d5874302a2412a3a1cf172096086407d8743245e020217fd11901123c5c0c1912d03120a040df8791045502260448e4b0112060c033828101f60bfc7a88e1f013206fc122822b0f1a452c8b58eed03161d143c48d67043200ec0a2807a8f13387c0c08e8d009e054c8c2808e85ff0bfc722817b043203ec704810d028a459c7188789008239742f481ed048237423c4c1451f7201ea17fce4505fe05ec704817b028e39aa17fc2ff21e6019c14081bf042a1e240028189239632fc1229148997f00e40c48e691d8a054c04784471cd642e473149998ae213fa3c4c0fb02f634d47188e091cd201440c48097021a1e2404781531d891e2622484471cba46c473142ffa1e6457c16e809701f605ec69a8ec5037e013c0a982ff1c620c2c1c6922d0f110bfe0ec824304ea26620c1cf471e0a3f0a044cebd01123f247ab8ffb1b3e0bfc0c1902a8ef300d40f842ff828a3c420c1c0f503123c4414381bf021a0bfc10b8f930306450402090210bd207b4120914885ff043417f87310306020200cd0b50031060e21d902c81133af404481831f8636540338281043203dc785886705ba1de480447278e4e46fa3bccf0b028a3d440c88097013a32fc3bc849d0936034c068900f201a1bf41c4838d21e2402a65fc1450fc61cc4040843b20151de676e849900de400a3b3c2710dd11c868ad886a83073b6c0df8ebd0112060c10a82191af2316c6b38057031205e46a48d5b021a1c8409e91e087330e6437447219ab6015c13f87790ece08aa0c1cff101d63b6c0df8ebd01121c8465f8cc31ace060c74680551dda05148b391dd1e7e1d9e12090d6830706fc13f834702964594398913f22e6080c115822f048e0b2418f915b030621aa390cff101d603440698edb04fe02243b38721027a459c6e882411fba475403d8081008210ec83691db1f6d3f766e8824122ce3ed479581ed0bd241ac020874300f53ee68e387308e4303ac0df8fdd0e42051490e8ef923f609048dc47219fba459c6e8923f048201540c480eb01a2034c033827f013202ec23687212372) (ReplayFast.packedGroup 6 0x4a4a94bc193125d4a562c785b49e97384c1278f4a9e6b0274050809f1c1e3cd41228f36a527135c2a64ee79e660b847735291807601ea947c70d0e054a362ba8532a5171c3c92b4cb98d6e3cb2390c6d50142027c1918cb90e4139ae7358278a5130c2492b5287908220c42ed52858cc618c2741c09d0142027c70981811d054a0e4c48355125d4a062e18692a4ff09e493ec01d005a07c293dc2e924da1b128d1c09d0142468a4b4c2ff12d149e6051809f09ba16642a752778daa20a293ac38b24df028c0508ebc9d871a9c9374e87813a3b0c74352738f5e1e92743c09d013e3a1a938d26d05d149be17486c324db1cb4432526ba1420eaa934c02b003a04ba933c6950daa154c0b28721063d496e05180a10c72496a932c57506aa21d2931c02b003a1a7c09752618aee14ca4a5c3491295497e051809f242d252e4a583550e1a262292ec03b00fa468442b525b85fe24da92cc96d0a32260292bc6b10d9d38860c081791c4149561a182bf0755494e84f84f0a4a31934333524f8d2a1b0c42d882d105219c42ee4f5b8d621c4c3674e879d0e060470c4ec382f205ec6f6417f9eb639440bf8ec2a49b3b1c7b0817f1cb1492e14d81cd041928e614a923c943f28e451583d1143d491e26a84fd0a1e14442578e6ca48712bc300524183a60754349523f813209fc861523d838a0832736c3b71cd948ee25183b30bde106291bc5ef082d48be04d84a10fc5078e10b81bb03c548b60a48138a44716a42c0521d833a0cc40b7520d8d521bca8fdc29304c247ce0e3823e90f321e442c51ed89be14241e18692a3cf471c074809f06754786238846f1bdd36ae6d58410a3bb37dc0a48ddea3b70c2c36751d780de144a176c4b10dfd0b96172866f05d902a602d812c8087010c05451d5852e0e028e5c2970589471e050829d01d146e608a832f02ee16641c151b7821604346f0512f80ca44ba8d8d1d72339462e0df919ca30b017c2f481f0a3031c2c37f517d8b9a1af4349473f857a0d0c0578276815311c4127873f0151459e07380d5041a00840464409895210228abc18b22ae04e28afc19d06620a741c0515d866243628a4c36105a20cd28a0c35521024224875512d8ada16f2895c1ff1f9944662e085dca22720dc41550f3904e220a878c7ff10fd43be2b686e8a1af15b427e4131821e05ba095c131003e04aa868c29d071110261df842487ff0ffc0118408a1731c3c37450ad80b212141dc8400a13f200c42a506d8ad2135c27f506b8ffa20b42ed867709e1417e2b083d508fd40d626b8502a05b0d2c190500b8ad61a8c2e284630a8e402c316502b87ee140a810c6bf0a29405626a8500a01f1c642d9500d8e2a16f2805c63f201315d4378500189aa13fa7ffc3f70bd53fee231819285f71afc17d4ff3847243027f8c5c50c593fb61a383369fbb15ac23185469f871afc2874fbba1a21b0a7dcc5770a693ed640188630d853e9635186c29f170a741c34f8390b61b0a7bcc3cb0bb53dde2e485c7006d3da633786c29ecb13742a44f5f8572479a7abc3410dd13c2e2aa8f0a9ea3195c0744f3f847218ba797c23906693cb632687009e2f462c3614f11902221743614f0b899614da782c29d06624602776c01f03d53b262b5854c8e4717cc41e87229d8b016405a4ebb80b607c2746c0f901da03dc7264e79882647cc03f4e6b8d3a07c2731c5cb0c5939160788473008a02a26e2c0f108e6011439e4db5808210b42098daba3e601f26cac04d0169362601281709acf165c6adc4dd0a8d21b62a090848b771adc38045b58b761b7c2da479f820a08b6029909e8353065c1708132832713742b385850a8d060e079804508ee02a2044c0890326060c0d4879f1b2906a67a8813d00d621b47224183830606a40c94183832608b40c1478d8ba646da116c151028a3cb20c1c18303260224116878d1acd1e3e13786e88f1b36ac6e6878d1b6a3d5c0c491cb072e0a5c14381bf00ce026404e8dc51e091e366ad81bf050e0c6c117878f0f760b840d591f6845b02240c9878d027a08b23c6c78d1d1a04fc776478da2323b12393c6b90dfd0f7e1e183c10d2508b6082822c86a715bc245419383260d4c1ef8d9501f240221efc35307be02221a9c19301ea064c1a980fd1ee50d4e0c9818301121c9c1a9474f89aa13f2393c72701fa4122393c297037e02f405f80eb072e0b14120822b0f1a456407e92231e550d4e044818303260d4c39380bf02f61d3a393cdd301fa37321a9c183032602fc0df8353063608bc3c6915920be1c9a3a7c1bf0e9e06fc735474f9caa45e4120822b0f1a40d46c48f168e4f05e473c435382f23b220c9c18301120d4c3a781931ffe3d447228f0b021a06441cb8297232a1c9c7c5419386a63d440c1874f0112064c10b8f8b232239120c9d001051a3d440c991df1e15396e0dd91bf2242080a3a7c353011236541efcfff1ea2374c75d43538306019c0448099050e1d3c1a983df1cb6387c01d8f731e2201f439886631dda3de40c58e629cb70f7c14b8e5b042e3cfc7af83972329396e1ef8f5f052e0a1c1cb91951e7e46fc72d8731030e48da72dc297050e026403391bf0e621f8c91b8fc303423dda1efc189050e06fc03383df1cb64572736c4430849396e73680d11cb60e5c14b80992186458c8d7881d22b208bc18b8381070e)))) (q (q (ReplayFast.packedGroup 6 0x4ab4498851b12ee07fc4954931926207fc4c852ad9182146c45f526780d637549559267060a0c24037802500361ac428884d5025a39f40a586151135499e18283090c2a051444dc89524ce226a955d1d72553038406e806f24ae1c1c2d186b1254b1374288529fa53e054494f92a1828a3c6294fc06b1aab36bc0a38d54a53739d46a1806b252f04fc6aa4e75828a052c73a501ba03608226ddc06b1ac20b846dd528f904e157c2d85283869e211c1c887c9110925264a988a1036a252293cc10b225d499e0ff88aca4cb0984162525b867e0e9a92cc06d06ee0b441804f8f8432085c7c75235924a07fc4ac52218a7e11aa735c6e51cd5482639b87d908621044004807c8e371c6c102514985a20d0419b5109875e10ac2084fb783760a3c1024f9da46a1fca7b1c04d0202022a7a9c4b108493d36302923c9e831c247db4f3b890a3cd61dc846a9deb034c2cc838a9dd31ae438045418a8205da721d10304153866297816686bf066c148835e9c0b01940cc90c29bfb150c84d4d67850e082265cc1970275265e2b5845b1acd263e080808c931308ac3c987c10c89261679a864493030ff402d85ea92fb189434949758b1e1c2c2d94971867e45224b6c9b5023e2bea4b4c06d041a00b4074496590b620b42ed48518ab21b4c164816510a1258e19f86e892c3194c4a1c6b50dfd250626a893b8d7e1a4a494c637125124de38c90bc9267013c047492f8d720db4947492d89ba151c204851492530f442ed492787a641aa275c67709d61782491c4630921233e2e282330c5d22ee31d80a7111f21043f584808a63154c2bb85309117007c904486f8c720784155825e844f016405d41fb9c2a0476471811d119e248c06c80cd013a0074016820b1176089c0fd81ff128621bc307894103de07846b98e2b01da3bd404f8f3901463e744a1888f1246036406b809305c23e641c581910dd6194c79d8fa2844f233c051809d003a02840168fc11c6e3f4c1248f7f03de17a42468fd51f9e11bc49d411d823a089c48e472f8d6a4422390c24f1c8511460f085e2849b0934705846f1c09093623884731e45089e4718f5a823b238c05188cd0e420934499872f252e24b42b1925b11161a5436a809d0126028404f81650db621ac3b2880d1e16227449480a708a2384c6fe8185044e048408e801910e122762b7929c8e5f4a4c49781650146027400e80a1013e3d3470b824924423ce2126c8e3119a1cbc950869501b20274050802d013e15640b282c90daa3d3470b8ee9049a1b6c3da831f05c2082c7a1472f8e42241446688e3113a028c04e80a1013e1cbc17f929d12ea258431c80a70aca385c0b2896d2536152c932897c8e5f2334471889d0ac64a7416486a70d2a1b54051809d0142027c31886330c7e1a342df854d0e5e18ec0538e170c9a21ac0b292831312421c379489d919a1c8444e856f0ace154416486a70daa1a5447180a3013a0074050802d05fe18cc2df81ef0e5e029c94f8e2a8e5f25a44b0872f0996258a44ec55105921a9c34a86d5014602844b8889d0ad6260426582ff0c66263c2df86390e5d22764718965014e25c4051809d005e007405082ff131e101c1ea8e528f57200c2784721919a1a5436a88e30abe24dc390925b125a1b6c9498765125e059426a89270f5606b444e47ab89aa0274050809f1c463d4c0538245049224a47ac8f410f5642840ae49278abe149c291889d124e1eac49480a7030a252e08d81588e4324dc2af85a5119a1a5436a88e30592261431c86db10521ed442d894b2102265c92c816524ce214c1a3872112f9265e051809f24f213744be92650a9d252e47188cd126e1a542af86d5130a18e443590870db61ed416486a701b2035c05180a112960c7c0b289970716135435b850f0dfa18c24cbd2930b4a036c06b80a30142265c2d1898921521bcc31f8634932f1c3465c494ba5260d1c4cb81652506252c65c499791c624dc2af8985068e4a4c2d280db01ae028c05087210b4642a43194721919a0b2431c87210baa036404e801d005a027c38686b70e02196410981ef1c31261605180a105fe169406d80d7013e25d4949926f130a168c4cb81650aee3d8a49bc55f119a1a5436a80a30142146493192a50d4e1b0c42d88591052421c31c926f0c62265c49b92a78c7e1bca952c5190abe1a5492d92a390524a1642d86c8a4c7028c05082fe9d0b3a140bd8dea91c7238c93152758d4e49a634a918ca4c7385446651a3813a0074050802d03e209e270ac3432345238e70a88e28e931aec3a44f4b8ada400279dc4a30e953cd640e90c29dcf05ec6f14e87854e199a741c69506aa0e1249bc93706aa265a70ac0a301424a1470a4e199c3209247738f3a9c3337f470882e11c31385670a86e70dbe036406b9275074d38a634e86e89c2b385438b92629c2b0274050809f073a38a47418f4b013a027c12482431c293a0e1c9816524d23a1c7414e2987260e74120801d005a07ac79a81651c5249a4743c31b1d0d49a693492a1a52623f294fc8b503c2243294ec0a3013a123a94dc0a3013e16242a54e839d0605ec741809d014205e46f34e29813a02840bd8e28a4c7028c04f86e90d06498c2a688fd013a027c0b28c6b030232324b4c0a3014218e44b45299899613ca8f1c69b09aa1ac480a91e30a214a4e051809f0ad2) (q (ReplayFast.packedGroup 6 0x1c5495a52b990f2461a95ac5bd256700a400d84fb255b15bc20052ab80de01ac6d48daf085e36b2954c34102dd4a6e127884ca533135486b528f8b0a05c2944c02900361a7c34e84049b9b37342398d36a4cf0b4419b52598d72496291dc555253148d610b8f9ea26344c47de51eb8ae21d3a794cf291201447e037806d1fd64aec7f44d47a23e01bc0358d471daa10ec76b4e8b9d1605ec6f8515d84322302898c2171181447e88f8433224b10c476f511f80d6447c0358d4ca23f10bc6a54f718fb2458485a9163001a45a2794c5a5112a3dc4794806b0df63752803c68d0d0e1442794c6fb1e5210cc6e79006a0eb17042ed503d851a477a815cfbd042e3fd2803c89512313ca644a8f291ee3148c48c4f298df601bc8394e798d76253a6eec71712c537662b890009b9f1b2494788629b9710b4820492b8052006c89248b7830205e470e46fb916e10ec49586fa9b77051473e4d8f865e0b6a6c4c4d50ae240aa6b5c6a30de12646231862c8df722dc21b843b0df612e425e8427112a26426b4c26f05893586170828d22ad264603780290036419c6b084051322100a6b0c06f1e52062c0368feb004e17542f48fb3042e00fc8df81bb0e621ccc8a6877110d204e40f2800d021a0b8412090c71ee2416c143915d200d26464a783f712731aec31148b78b5e1bec035806f1b911bee25e84bb097210bc21886fb0e2e198438488b7132224e4036806b1b1924e626e852d00d624e42a18ddb1ac2373a49cc0df01ba01bc0358ddd0a2a17bc35f86bb071236ec49c4d61876648ec8f584529a530d2c87d4991897a12e421784310df61b7c38b87090cc222dc7b280dd01be01b40358d5f1b1a4a946b486bf10ee0e246dc48b781c20374036806b00c2168c6c78d611bba0a3c2f788b71ad6025c0c88984916f038406e85a300d601b46c78ddd0bde01bc45b8dbb1322145435f86bb12712646037806d0d121a34348860d060224e245bc02501ba05dc06f806f06620e2435f85150d1a18ba37dc429086210bc03586fb1b85226e1d9845291270644898488d81ba362237dc0290036109c44684050bd2183c34e8401086210bc25c84bd01c20374036806b1322357c6c68daf1afa1bec95285a30d7e15ac37488931b720b8449c88b7257208543318da29127037c06e8d288df701ac0368d8d1abe1bac37d8dcb0dfa4ae4449818b1135372e036806b1b1a06ec6af80611b721c040cb82e1051a198c6d182151112447a446c431085e12e425e806b132236bc69d888c913701b40358d8d00c2376c95c828f0e951bee036806b1b1a357c35c86f90d6a1bec95c889b1b7134ee35b894e911b01b40358d8d1abe1a7c07080df01ba009400d92a50b461afc83685690dd2049c09e888d1b7234a61c98388911b0184170828d111a455a4bbc9771a4e05ec69d4977830205e46944953917e36a200bc017000e39e24a4c46d080d0f6e020807d07b61f3c39944518c721142462c12d00d64a6a45fc431086e40f2458c7312276104244dc2e11271225644a88bf1162228430d889a916322fc30f889711372314458889b0036009c0f892ad042e4aca462c895255522c644a88bf113601ac6ec92a9116218844a448b1916243dc036806b1b1a357c00d802712ee07c46be82151b460e5c6dc82e111b5225645f889b118a1ac4037806d0036009c6e5843112563fac4a988949b97109c037806b0052006c6e484291b86186c95a499180de01ac6ec843120e924ae03784311187051479448bf913623148eb86b1129e4aa4183892b117e186c46192ab00de01ac014801b084e0f4c2028dc30862419a495c06f00da006c01392bd125610c47f589538c36085c0f88fb2925701b40358d8d0c2a254a44dd23512561c4c94486b121ee2644933889a9257372c35992bf0c4224aa95fc06b060e05726e5c621257e231434d80df01ba033c037806b0052006c013861b03e24b0c217843b086a36a46e58dbd1aee1b2c36692a5080a100c10a85711b3a0b1433186e921ca0d041c052c3924a07fc30a8958a583186c2024db5875e36d295fc8c525764af631088ea9f8f01bc036806b1b0e3e067c0821b1f8d4aee037806d00d610bc21d8d86918b231495d86b1129e23d295dc62111d6145c48052358d62230491a92ab8c4222f291ac517129e22fa4bbc6110c3e48d24a9c8db03fe2442462d2ab12ee0c1c8eb895311894abe10a82171b4523160368ff50036009c30d81f10c2a01ac4628fbd042e3752462c8b7255e231295cc06f00d6376c2f78dc8a56f46ec15852b5929e1012957c0dd00de3cc483982e10bde41848fe907892574abc4a7892a92ef25dc44b52af915222844a7851711494a9607080dd00de4a942d149778c361ac4035801b004e07c44bb92af2566375410b88b0a56701ac77e81451af94ac610c814f1d314abe93386211255354e6a981431a81499e358894e92ef006c01292ad24ce25da956c06d00d636340a28f0692a71ac4955806d00d6009400d830912a626446c68f07112e050475b9267929e04b24c8c0250036253c09689771152229428b8621114125de036806b12ee35440a78e7292ef01b40358149028634fa4a9c6b125560c1418492671136253e037893189aa144244dc89b0c3224ac45488a50a2e2282495c92b0a3e146c4a9492b92de14944a7489b9136) (ReplayFast.packedGroup 6 0x1e0288fc031003e07c287fc4051bb2100a838c2f1041d41a60e2820ea0af0044208503d8d220bf238dd12300f904d61218134802f005c38d50278966068437e85a29acf06fc6b3501f8d6e406626e85990a1540162cc8f64a007016c0974ff98ada13fa730ced3030239827e3c6bf05f93e461ea83d31439150608b85409f0310ec2d784c49edf449c09c4f6d83760a341014d95820236527b3c2611ebb17a40e381ee9eab135c2a44131833e04c27a7c0f3093a1cf27a2c69307763cf62e7803693271a8c4c94f278e2e199a229c3b108de114a792c38b07120cfc19d4f1f8bfa3d4a2a2c1170a8a05da78dcf8104323e42393c3870e4e0e02781c4ab0a86168a775c5d108c218b2724c023024d38ee11c82729c471a1c340868d2206381e14a820c8ebb1d740b34dcf84ca35a602c80b29ab310d423b804501e612641d791090faa45843e787f307b2146c25f4d47875e12640c187411a7745842084d0d8c6e176a4b2c6a50b822594362447d8aba11f2067c5c10d8a216c416884f0dae176a030c0cf00c2343421984311e6134360358d5f085e357265ec5710a0532b62aa84cb09e1264e87f86f092f3046c7a5496f8e521b22495c54302e1221e0c58886915307ac2f548958e121bfa157c2dd22bd018621382af019e01842188433085a41bc956900c912306040bc8e22855f4b0c15780611a8e050408d806b112a055c45742af9a8e01840678431085a10cc08d842700de41bc28985751122373c157489180de144c07080dd11510abe0368ff5125644c2030c0cf1a8e046c0358061085e10ac6e08891084e038406e806f0052006c28982af080222a68368d3b0b4522460678061085610bc0358dc11a8e046c2138891123200a400d8f4b25812246030806b1a8e050c08d851d1e96055c45242af80de144c6ec8575112a25bc28b851d13250186067806b00c212646ea4061912201ac6a3811b02ae01b46c6806105ba0b846dc806b1a8e046c0ab80cf084e375421482af1b8622a495692bb0b79221e07d912e80c3221c0c5806b021601844bc915501fa37524bcc06d00d63634140828f1b46198c6ed48c18e121ba2448c13f1a8d2236344869106011e3e08591688ecf06648b446fb832e40f2157c5a50df5033e4bc8d47029603d406e80cf00de01b4012801b030205e41578fe91e4e39947b7818b016605bc12083170ece46441328fb1200a46fc0dd828723611d9e01280dd02de0c5c0378f2700da3fa48148cbd22ca08648ef873120b245cc90e918b20090abe6a381810ece25e40a580f500de033c0368061003610dc446878f195a3c0c7038f1f016a02cc244848504823c6c7928f0f197a026c24b916504321cc439c87e30f420694157478fa23e351c4bc8437111a10ec0c0806f0f1e399a433c56b091d1e3e06e802502e21d9c4bc8d47019e006c05a8867255615ac213889125121e3a448c06f1a1a1e3a433cd59197a033c00d80b501ba00940b8856b031605bc18b8437029603d403784850a86343480f90690dd2086443385ad0936477c16e88c120a24aec4484d59997a033c00d80b501ba00940b8856b031605bc18b814b01ea01bc213848b25121ba46ac88c1093a125c33090709ab3026404d9003204e0cc410c91df20ad32f6037802505020a341439019243a3fe2460c0cf003602cc120818b0216052c07a803d00de01843f1874522aa1cc48a5807b22ca3f1c0fc8d59233a3fe2446c179029603d403780cf00da018400d8cbd116e3d147ae8eeb1ece02d40c58489090a3db43c7809b092e3d548b2828122291d9e4bc8d4700de033c036801b0dc21b9437387670b724a3c0bc88c1086e223445b8f451ece02d4059848504d209c47b68f5d0f1e3d3c79e809b092e3bac7e38287218d23060378e6524723dba446c58511191d9e9548e3b1a8e01bc45b8e3b0dce1b9437089791a8e1d9c72486fb11823f1c1cf8d689c9301bc0bc8f6e9c7725e4037806d24724a3c7328e3b0df64afc8ae8e48a57f01b40378e3b0dce1b9406f80cf073e2304162821704d638ba954c9791a8e052c08d806f00d641140aa86fb11514a3e0c08d46a4730374067802500364aa40594d6981be033c6b44fc7a57e01bc7e38f91842e3e426b2c01b247125e64bc8d468df716b437d4d59819e006c13380b292f301bc0358dc912f2145c035806f1ab2050c08d80dd004a055c0bc88a91aca4a3c289497980d601bc08d80dd004a25e40bc81711ac925e6037906d0a2615d42c2889512df25bc2918978a5970374012832702dd4ab6014801b0ada4ab23b3c01b004e1d9c0f54fc98ae214123c7c0df019e0e7c16286650f1d0e7e1cf8fc889871d343fc84c2a59306ec10152c78e561b226a3cd47258715d48eb52bb81be037438c870b07114ad607b821905024ace3f1912f0e62001403d52ab80de4aac959843308624132959d0471e5310ec8224d0d9a2a10dc6864d47884e351c79492bb256a10c4216843325664b0a962c5ef1f6d4ace959906ea587403479441f5837e07d295acd471e524aec38a842700de4b0c21c843b256a4192961c06f084e41cc21b92b520cd1dd614387749cb7085c72d52478d7e491a95fc2a704323f1a95dcf291a8e109c037806b257e37246e38435257636f295fc06b084e4afc6ea84292576370a95fc06b084e10bc2158dc12577))) (q (ReplayFast.packedGroup 6 0x1c12a0ec717074d506e38b90db07553cf635d86930b9b173479e541987ce140aa0bc67b0a6550563fc876c9fdb216c42c880f210e3fb429948798d4621e2a09c05f03e550463ca87c4a81f1c24380540d8b3e1bfaa05c7091dd150262ba86f4a80f0aac12c54058cda2112a01c7450fca114aa00c3070d9d4ffe3cc8834a7fb07844cd53fb8a2e0f4c65653f987a64fd29fbc1ff0be5106e20d83c8a7eb1ffc9e953f38616495a9f8c50f0a2212bc2d153ef8a4a2f829f6c2ab20f54fae28f8adea7d318fc2ba934ea7cf137c20e83c8a5a31a5496853e589be1a4a408c80d0a651ffe40887ff1959434619d90d1066d4f8e1559282a7c320a443e86f0a7bf20a443e86f6a7bb0c0c17d53b18d6e4ec29edc293074d4f6631f8f2688f7145c1e784bb09e211ec3f58800a7af15d495453d5879e32b2869d0d30d854f4e26588448803008401a8400a7a319b492952818d3a4a02930c4cb24c14f3e11280a504b94f2e9e589d4a79b146428e852113a54f2e28d851f17e54f26610852317c54f1e5b3851716952d5e5ab8bbca78b1a9458e52bf85560e425d2cba515ca2c4428b8afe974b2e9495f852315b52e9656f851d15f12d5e2918ba493b72d5c28e8b4493ab277c4ea851713b5228603088a0a5cf156c97353c3a76e0cd29e0c6a30d4e1a945b653bf8aba154c57553bd866e0ce405093b6a777027c0508338a773135498a50638b5616bc83153b785ae0b6401b53b58b92075a9d9c3350c4e1a4a9d8c70d06ce1c0a9d7c69d11814eb685781ea9e8b1ad47a2534f8e0e4d3a9d5c6d10d4618dc93453a98c722592616cc2d0aae154c6074c2d985a157460345cf8d7a173c34953a795da155c58152a38d2a4a8a9d2c55f0ab22c0a9d1c69f0ae237729d0c4bb0b614e7e1558728a73b1a5478b539b8d1e0cd29ccc2d112814e5e2b484d709fa41b49cac3b927270174201539189ae15a427e4c198d461a9460c538f83c227d29c6c55f16214e2e2b2855f181d302e2af8565181530462af856518214e262af856515d94e1e2b28aeea70b15a426b805f00b6140a9c1c577102221fc7dc8feda1f605847f65381869e42629bfc69b05a21acc349537d81ca05c260dc5590abe306a394c7290d894636352918ca6f7434c7d253798c7220a23d5c7ab10654dde373817106754dd62aa856115d54dce105860ca6e3145c1e984f0a6df017c202536d87aa41aa9b5c51917c94da608f89baa6cf185c5734e3182e238c29b2c56f233d38c67188338a6c700848c75361906e21629afc5c10d4a424a9aec6a515594d6e28c8b0ea1f30d1c87c535983c227c29abc4dd20414bde34c92f6a5031afc94052538d32494a9aac10b110d4bde2ad92f6a6a704ac6475351836606ac4d9534f8d5e1bfa9a6c6ad0d2e46329a1c56326854d2e31f8666a693015c05d43c7806a008c1e3447f814e11fa9a3c3d51a194d163b7882f1a194d0e2b28ae8a6830cfc1688361066d4cfe16293328f2f1e5c12e48a9814e21543f6847e878f0f1c1dc88a8a67b17ac30e8400924b01844924bff8ac6157c2b28bfea67718fc743533980ae02d299bc2a704e54b5e83592d6a66b1a943624e939d2605ec6fd5333895a199a998c63712c9427e84f84f6a65f418482d842920a94cb634892ec9c6305c471851b1a3621c0a995d0c126530cd40ce8170a64f42c42ee5325854a199a991c097012a244c92585ef1c214c8635d8692a63f3744311531d8cca09ea98dc2630ccd4c2e2b8930aa633048c08c531781ca0e22989c0a3262613f298ac6b70d254c4e1dc8037021e13fa988c10f024d4c3e34a8697162d4c3644292a6a33b46743d8495d80c22572985c3f709f94c2614e819d070d4c1e019802302594c1634d87110dd14c0e26f8036a6030c5466652ff8d560d3c37952fd9ebe199a97dc70d0dfd4be635d850aa5c34b8443f52f78a323c5a96dc6d125b54bd62658530a5e700dc16c92f189c21a4a8e8c0ff23a14bbe2bb92b8a5db1a2c2854f118d463c4285cc69b21714bae08f9100a5d3008c0f852e78a3213da43cc8790d854b961fd92e383d217aa970c85d230d4b7e34a869915fd4b7615f8f26a5b720a496cc85b230d455e0329156a5af216c7d252d58a2e14645fb48eb80c223aa969c10f025d465e8cb86f29dcb3b7c2d68ee4a5a31b443518f16a5874b0c68e52cf8d461a9c55852cd888e144a961c5ad1a454b061868d04a57f145c28c8ae4a577146428d89b89177159445d51418d5645027c0c0f91f01482607c9208a44703fc15a51b98936488a70cc1a123711c9607c8724832b065470c49238ad6248a4a0c69f1281078e01f81e2a46f129491b4fb98aa63ee2114c289045121ee07e887a8b07066c2c143858d2a0e12838c1cf20e13d9e02f8f6688a7125c2294f03833e3c0a956c19f1255373e0818dcea4ab1c5c92a52ab869e211a8fec1a123f921c603288708faf04143eb485781da215a8b2c70d22c915060cf85409c4717ec71152a98e1225824c7c04d131d4a3e1848f5a90db067c43650e58e0e439284ac29b2129257e30b895e802f17bc00b528989660a7c07452398da221024c3c6d10da6261a8d8c68b0669467642e86c4a3230714105518b8b0a16ca8b9c1e11165435e26b90d6a2cb0db4774515d83c218e488c5131852a0842893c1e10c72087c88c8781905a) (q (ReplayFast.packedGroup 6 0x4eb2a82c03f2a094a8601f807c9aab35540a892a0aa4300c4093551fa882049aa8ed0af1d75546e02e8126aa33490411f55178956150c79a551589563cd2a89c1cd240554462bf81092a1f14b40b8550d877a100aa85d24121b154261419134aa0f17ec3495505843601eaa81c03b00f953f600f94fcaa030b2418f54ff833e05ba911c099012e384a88bc285222e488aa7ec03308051da60c58768a9f7062ca7d87698ed204caa7dc13f1bd553e60e6829b041553de027812ca9eb135428754f39c4628e42f54d9f885e367aa78c06500ce0baa00cc2eb29c2019400c54ef88c63b22a76c5670b121522a75c2a3042153a62b49004a9cf03dc95b807ea9cb125c26054e38ac6047c27b524f8d2e493c3358669264d538617382eb032e45a2a6fc6b70dfe1664a6ec4ab08d5536e2b88492a9b34ccc327862ca9af0dac1d054d58c7e4b72a69c4e10a2153462ac8828a99f1a542b292daa83b0d0c15f941ca99b017c7c654cb8f6614ca914d2290451473603191cca993440c10754c78c0a39b23c7c1990f1d531624c9108a987127c1d9841083ab08fc0ea862ca983066409d54bf875e10aca5ec4ef07b152ee2e2862ea97319343174f558ad23d52a5bc0f700fd1c6e07a8871007a1c6aa5ac73700f952ce2e58f3ea663157441451d7889a18b2455d3311155242616482e691df058442940e18d622464a5986b70d76038406e891123ae168c9c883cb11d637441f988ef26622422a59c6b1120201ac012801b123223d428c94b3112e04b46af54b380d6009400d94b1825e055a80cc6b700de4062a57c06d0d1e1a1c17e54ada22617d2a55c2c906920b9aa54c64d1fe13cbe1a08f2ea94f3cfc11c939aa94b0c043488510a41312649045223850a488aa10c7092841306e2b18c1a9c770d0471d547b8ace51eaa2fc6d128bd500635987112801033e34b80ce9ac3019c6b0515580ca4552a51c7192259443604b910c9ee301947b852b1842e4ac2a50c437008201f23bdc77b0e6e01ec00382049b5705149048431216a21a400a80051b55527e04b8892a93b014487a53798d2e4de2879c5b121e643aa84fc699213d0ade15e82b701d1526e2ab876ea93315b44ba549782ca14ca7a8c5950b71195632a8f50a92b164c7a0436f86e20dbc07454938aee211aa48c053011d523e31790950c19523604f80a30a99522e204848aa9131444a43d44b0a1d4ad654992b4a90b0bd434954499f861a4417d53bf8d121a2c08c40b7820202da9d3d3bf274d2d6e35f8510937b0d2c4de49db93b62d6a5e6d4491799520e7e682171b4936ee2e48dbaa90317142f5547f84c2199a9f2c6bf27c951f657c8cad16051ffe3ff92f4a8d71944a358666a8f716147b25375a6ea2bdc2ab8ae8a52f27b429189f49ceb02340ab4d439cea4a5c6a154798daa2b12a2fc6d30daa2e6a978c64b0c5d3ff633790ea9fef1aec9784f89813e028419d47219fee1c847c44f8d8146517a727c1a1066d391e7238ffd1c9e09247cb4e479f1a090c1278e469f1b38cc1228f8c94c30d3c1a58a60a8ef0d2c18f4441a0561102a3ac153062951ce06680d9058951c61a48ab0a8df2a4c49dc4dd127551b690c854aa8c3039ca30546b85260a643175469852608faa33c313207151961558222a267038c89951cba78e472aa31c6631fe1518606a82c49ddb00c4776545f877200daa2ec3b9266611aaa2dc46b0956144a9e5d3cb171214745ca53cb8a324f2aa2cc575257136ee01080352679357e6af8dbb1a99515e32387c10f7d51568b4800d0fc5514e15f827a9abf04fc0a58d5e9ec305e47b05451878a11aa4edc9db0a4649c2a27cfc705f65136150820ca89712bc212544997460d245b754458b8a3fc431981c71e2d50de22f848aa6ab026c2519354a4e32d045a285191695291e2f78a46a3831a8c9388fa49e3b289c52184bb14653b3678e8ecc967b1af45498692965b2cb459e4a0986962c82500ca09238228026b9cf171fe130e661c8d731f1e3dfa9f7c63b15e94f2e2918b84a79306842894a3f947632b451f53c781a603441c352b58d7e4bc278bc6330ca208fa53cca7d0a3229e2546ccad1519366634a93c11e2d2a4e16992b4951701b406f943695032a045498517151530e661c8d98a56b0b5401b4a09869e0d545045197854608324e8d19713a2149c5ee51978a4214644e94b7f80ce4ad259ecb7f06aa2cf261ec5af206d27569e589d527de307a61cc21b042a3602619c6bf09c20b543494c278aea50ca5fecbfd288a4f2237bc6f7241a30cc2bb8c38977f0d2c8cb832096b74f1c5ad4b5796ae2ebc5df851717892d5e5ab851d0a322ea25fecbfd184e145c61e54458a3a14645fa4f1da88a3c72a23c34b063927261a489c8a88b05046dc4d999f8a3e3c6cc4b7580ba04b259acb7506aa2cd2596c34f06962cb2a21c7a710fd510608881130d2550fe26f83c8a87b0b24a1dc1ff219d50e652181ff187150de06e838705f14f163629187278950d654f8355156550ce9708d6a86cb0d8c1b254318aea16ca014c01b005201ac0378407089550be4d7852915b550b606980d1071150ae9e086c2a8530a5c1c45427869e0e425ebc3d517ad163e2c792a8a6b34d645294811902221aa9ffd3ff04bd50968ae93ff10dd2f5e1e98bd6a8470f44228542186f2195c380541f8b26) (ReplayFast.packedGroup 6 0x4f49804cbb80821a7c65a807d0e66060484b90030306328265ac69f027a052c05495cc91171a7437282c11ebe47a404e927e817b1a7434d82bf223e571405e810f2b9e0c54186813d05ba222c66b8ca7196e450c3ac90b50ff21cdc66a80f50d3a1a7c21d85af2b765594263488bab8a03d434f869d196a222c00f8033080a1a6c15f95cf062a109c236830d05ba04f4ae2810922364a84398873b229a1fe409b8cb10b5e131a65ad5c5057e1a6cae7830d05ba02f418a813d021e03d488d8cb5197632ac8a190b50e6e55bc9504cb5857e1a6cae7830d05ba0c5409e95c50212446c21c92a10e621cec8a687f9026e198c6588cb5093a3e0288dc2bf0d36573c18682dd062a04f405e810f2b8a331cae98cb322364a82aeac13d0255573e05e95c500e21a7c0ae812a817b0afc34d80bd062a573c68240bd827a573cae280710d3a447c08482bf19ae00fc96082dd02b632cc05e8133216a1cdcae9807d01f23472ae9d5c50066007c34e869f084e101468995d1886e347205ec2dd018a02f40cb8e5b1a160bcc67452c18d364b02ae7d5c500e20afc06781572b9b1a6c18a8c969f2703e47c955c5803e57143eb955cab93033c64855c5ab8a3172ae3cc5f019e3112ae2c2bf0582007cae295cb188e0b7434e911f189604f408480330d361a7cae38427080a188c331818b0266315c2f68c610eae10a488e8c590c0a313414781bb0411571e15f95cb05ba0b0400f95c5027a0424ae3810f188e31240c881330eb21fe4ae455cb8d360c3462955c9ab9203f426385af18bd5726019801f0d3a1a7cae455c78cc6571aae4c46d080e315c23b80b51881571e622868103023104132862eab8b44f4adf55c3a49628e413c55c1862a0beaadfc69b062a314a735c035004639aa8dec059237956f634f813d02560c540a58c96ab7703e495094a119a156e68978f712183005420849bfa182067419a49bd833e14ec0b9499f937a26fa4cec99f13392c9e349832d0c65285e1a5834f164d267e0d681ab142d26764cf81b3133956de2d1946d01d12e5e08a816e94130d3c5044b5d96ba2e5c1a48bc0ab6b18ec12e4a778c6e29da878d0f1195956ce08295b180a60232ad7c105012156b624185392a2956ae010803508094c8626a93209d23224474855a98056007409355a787e61d3aa36c0db01ae028c04f946cab4b0a248aa4f898492091474c4ee7867e3e22240c0a709013a2e7738e7e9ae34584a614d2f85a23e22696c0a1013e0b4486048b7916e3a2a695cd2d1ae234ac1218d2e9ae309141248d70ab47036406b811d0701364605180a10c6535be8b084129a5b34b46b7824f1b21568601a803305b52e562af85631729567e01984e31d9253fc2a34bbd8abe2ef2acec34104ca0a5c19d819d01d12e662ac855f17314ef601b816d2779566e2e2803304720b6479f82ff218212b40b6846aa5c70ff4971559984720d0471d959784f2040c05a55958b32489aac9d24b1c4618baac8c55f1051563e35289b6a343468442b558bab162bfaac6c6850dca028404e8f8904ee0472ac5c3d515e5562634286e5005a028400e809d1f1239ac08e5587883e1442ab0c0f901ee33da7f6cfed15f5033e067811b2ac2055aac2cb1713f6078452e558393ea2c340f08a568ef3017c3bc8404ab0317d4172957f8e5a20faab0c67f0d065584abec4470a21558637186dd0b7a5582abdc181190555de34e805103e2071c0f686e5131e428413b555d8cfe1a0c28852bb8a2213b637284470fae263c13b43198dc61b742de40cf8dc61b7406783190a42149c2de84ec9fdb078452944ed8d3e2be218cc11f2ab9033e067869b1371033e34e86850dca1a6c34f89af257626d44d984ef09d213b428e9577135626ecabc86a30aea16144d88617136e461c95c80cf10b63fb440789a7063214caabcc6e30dba16caabbc6e312e955d611c8970aae7102c28555718342471aab7c43908763442102c281040955b6057827a8f9b44ec3e6556b890a101aab4c5c1250d559e07c94a0aacb11b444555638b3e3d02ab0c69b0d3e2e92aafcbef25aa2f7a8dec69d0d3e46f2aaec69b0d3e2bfaa5fc049297d445e07f9116aab71af418055598d561b441aa908aaaaf172c31753f78d5a4fda9d9c33310da4ecaaaac5cb0cb218baaa9c10f25594cde1a4907f0722089499b55519d9241ae09885469f0741ac7c1554f9af610cc7d85171804245c2aa6c055017554bea979000aa9719648b25025886e409295ad2b5006d552635b85a10e05551e1aa86a7121249b48c352d7879e158431b92d6aa8b12cc2558e629c9f067c727554389ba5142484c1ff1211550603180f704fe47e2a9fc1c51d754c6626b82d102da4c62a9ec4d516b554ee34f85690dd154e62bb8d6aaa6f159c0b855358dce09da05bc04d016d54ce26a8fc2aa633d2c2b6952f80ba13f2a96c35505920c72a95c23906720cd43478115255a18ca978c699135d43162e592f09c2f093c07890c49c23192c7314bcb8302385a5bec18102f23842103c28d040d2cee5e58b7d06aa2cea00bc4a5002d54a60c680fd0e99549e35681ff29551eb683f83490f5950162bb9087101a501437855258d32158c4144e1b82f2060470d4e819d023792748cdf702f63a42744c17b1d113a060bd8e809c2f05e470b55239556078452453ad80a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12a42558df10c1a37e47a085ef070e19146f688430dde45bc53482dd04110f169258df50c0a0f12641d4f90a8b0bcc6f543c58526492c3258dfb093a17b41628263078a31946f886650dd214f42a280e508d611b42418def075e10a420987db22c220743f98645017e13022a2d24b0d1237c4034864b1bf612742f6806d190615146f68de10522025c32287c12a51320e8f48f8b2a8a3d020fac09903e931fe16e8c739bce457c6f04b3b8bde129407f8df70eee10bc59d87f2979b03fc1478219179710c400b4bc98316377a5d0c81d0c892e7e40e87f696f7041c0c687431bd92db66ef91dd23bd2dae1c78dec9677458420b4b39886637da4ecc4431e3d275638486550ccd27464e88dc3086241ba4e8c429085a3752294c9d513a24f34294852313b11bde37986a30ded2a1e31c8637150d2cae99a936118d92ca65e58e8494eb4e3c5204a6996762e841a48b6c94cf2dac5e48349173d298e5318b3906aa2dea531c34f06962ca2530cb3b069e0d2c59549cd939a298c534835514e927365308a67069229b24e4c5070a12440a4e1c99f139227324cfc99f13852cb65968bcc96f32cdc1aa8b7898db17042fa4c6999aa334423b8c6c989f137428749bf868226fa620c49b1f252d4e5a982490486380a5a9cdff048a3bca445c519159d21c64d0811f14a513b6384954884db4784768426584ca3b642398df484cb11dc2378df2817b03e47ce927e804f009c05e869f057e099416e95cb09da09b23b8c59b213509b615f869b04ca0b741868c97019e4b02132c0bd057e099413688710d3e53dc3b8487184ca09b405e869f02b213b6027812e84db009c15f815d2b7d099627680bd0cfe1b9434d8683057e0c54132815704da570c302851084db1a7c65d42659ba613b415f869b061a09b4645818b05e6326418a813d00da02f433f86830582143c2888139095e1d44445914b033e32340bd8c6504ca01346278c93037248a2136cdd30d360afc18a813d09da0c34179806d0482033c6598c731a16062c085887104ca09b44c787510eb233bc66b842722961fe40de8229198e347407e887b18d255ac69144ed804e13b46268ce919ba374cae447718d360c543b844ed89da55723bbc4990b5e10bc26244ed89da009c34d82bf16a60c5409e8777188e310404a80ef18ba198c630828f19051dde2768b531ba61dda63cc02308491dde639877718f2033c6454c7980ce09040c580cf18ca198c3cf87d7194a326c01c828f08ee3d3a639cc850302328a5a9c0270dc619fc34282c1057e0bf4ae58c790302325c027808d1a0a40342228d03092633f42d7847716a5313e037809d0dc601344c78445006e0efc2458d9489db313c13280270cfe1a1415f82fd09da572a627cc7f04ca198c63980270d360afc18a8c4f09db13b4aae4c4f827a311c6278c5d013203f4641c49d22ad13b602684ec98ff198c13280270cfe1a0c630804d257531ce143828f19e131a604c95a490af12747c94771ab9a033c6824027a286009c01f82bf0ee2215c07c8c7f00fa1cc48a68c7318f21a6c18682dd193a31a2639c85701f21dc4013803f18fe01f4399909700e20afc120925d030611b42388c7319060afc63f87710482215c07c8027007e01f4399909703061cc48a680bd0d361a7c18682dd03023224097805d195632760c58138991331fc3b8824110ae03e492e847108da009c01f807d0e66425c0c18731227e1b940ec82790d3a1a7c64d8c9f07fe18a465284430c2e3274ae18c91042e4b12641c69d0d3e33f468083b9080e01740af4c738d3e31ca63fc2bf0d3656f2639c12b0302573242bc69b057e215c09e83151a05215e3b886e5004e076413c80bd0d3e09043bb812f00ba320c076925d2a061cc442b921d02f6331242bc0ed012a018c6848cb5031a05ec6628629255a348468f8291094e1f8a3bbd57b19411dc6013869d0d36090421386630c4617b442b8d210ee2339c3028d15086634723b8c2171f6e1ddc3b881e290af1a6c34e84270c46198c01382bf01f210ec2188c7310ae31fc09e83151a0931fe34d869d0c4646fc67486051a2d215e21d8437084e1a7434f82410e66425c42b846d07fe344a639c5ed1a32322463f813d0c0a31cc10b91bf22423eda68cc69b062a31e265acd1908e63442643c69b260132061d88c7d88de49fc4a4c7f10fca1152013c0f5004e198c4a48c6b99aa10ec66b49498d0209843174027990202f434e869f05720afc120802719aa34448ca826100be32d46418e6b12924972013cc81017a1a7c88d9565004e31f40c090031935009e34e805f03e2009c34f82611cd6101c23680bd057e090465a900324ba319401e807d0e761fe4643817918d5321e43d84c1190e55ae24a819f1115559634f8cd118da060464794e580ba04ba88dcc810d3a1a7c1368cd100b2446c1dc956aa23732041368cd100b20afc88d80bd0d3e334ca72807d007a04bc64754e5892e1cec3fc8f8119ad3206640914384ca1a04331862ea2371a6c88d4cbb80aa04ba640c2bf00820f2c05e86e30d3e124c65d8c8318da10dc1308cb51cd601f439d87f910f6321c8a184b324fe3204235854318d605e48018c64a4ff11bca7251438d0218ba65dc0bd0d3a1a6c15f82411976109c21b862319aa09848624cbb80821a6c65d8cd503061d048b5807d2237) (ReplayFast.packedGroup 6 0x73a1dac0830621081e1708f6f040d073e78f8dfa8117073c693808b084e37d40688df72b6210d46f741cf811637d40d4c43b1bed04d6a508dee811737dc09a8de51bea022c24d8df9034237b46ef819f236e073c6f884971be603f42d7814703521d643fc84c708da1dc2045cdf5030e022c6f6819d0342377c8db8df90fb245a43ac831b8ff221ea045cdf501fa022c6ef81351bca37d4100c0fd051a3bca0dccd011bd1022e2f681cf1be206e46938447039e37c46fa81351bca039406884250812008c1db83c11be61234045809b23c204f46ef8d611bda06740d08de10a9e37e42978bd083730c6c09a8de5051a08040fe8ded23ba0ed40dc431b8bda073c6f880e5063639b46f7431ba3ba37d409a8de500ce061c02094a106361cc40ff914d0fc600340998dde85ef10a46a441cf9bbe37dc6fa80fd2236051c09a8de5193a073c17b441585c23db2209c13d01210ed689180808637477409a8de500ce061c8a380971bc206745b68dec85ef0b846f641cf830e06740e78dde85bf03dca8241b9833a38f46ef417d893637d209ac4171bbe04d46fd817d1a4e06e48ee914282fb377c3ec817c849715146f6417d82fa0b7409a8dfb1bbe0344071824b1be2104c2f6820d006a1062125c0e3194a08a6302820c8373377c20b818701c6349c8ee80f51bee48b485a8737010201ec219803f1be23d346f141358eaa03440108135037244f209acd271bbe051409a41cfa36e45a20dcc17d18ca056417882f703720f7c6e941b982b204f46ef817d05ba32743ab87bd0a2637c40be82f105e60b7420b81b9039a492c3aa85ed082637ea0dcc19f1bc237b46f3833d063647dc0d98591142105f620b818701a2038c6318c6718ca084410594f9232217b401081b903a2073c6528de71bc644f40468df1027a109c6ef8b390342067c6f68de1236e0cf418d916913fe1d443ac817d2642166c8a587dd141a283c11484150996092c1da82de9673038c1058ca50a25105e6ef8c831672349c8ee841699070344071820b0042320c09e913d23ba349a641c0e30422181407182110bfe37c4071820b0042034420b808d29f2379c04c81871bf61294145842723bd2ce659c85ed0bfe18146fd8df108261f660a38df6882703441168def05ba37d425283af01fa10a48e784131bda1f640ce81a1216a46dca608df896730344071820d0422008401a82dd227a04f420cc22d1ba637dc6f78df11bea327485b94c4882f038c20b82111bbe37ac1798b38882f377c2ff8dfb0c0a37c42528d27082e038c10581c51bc637ac20c8615061910666938deb043637a41cb8b38882f37c46fd85ed030e0b7409c87590fba105c20c8077002200548aa82910516320c6f6475581c6480a09acd27030e07146f1803f23ea04d46f6819d1bbe46dc07a8754826b07346f38d27038a47d46f1803f01ea01ec39c87a1026a3e728facde304363e728a1c2dd29f2379c145809901c6082c0e28de3004208440c380d12286023465284271be212948efd5b9237f03f46fa51439a4e431c25291429673349c07a8ded030e038c03191bf05ba4644a7c82111bc6379c30285ff1be237ec2528d1f22d62ce495051bf9a4e03d46f680e318ca46fc6f1821b1bd2198c6fd8291239e37c4302820d2496379c4e480991bf2129c8ab51cf830e0a442528f7122ae02640088de7083217b492551bf9a4e03d407181c51e9a48f46f885ed0bfe37ec2528db5230a37ba71ece3d1bc1469ea7c80991bcd465607c91cca28718146f84c839906379a890c5ed239d446e3bb87f90eb1442624b83b108a9438e24c87f322c24422837c4991be9406e1ef84249f3b198c6f44f4f9bf6127407f85ed04fa377c03281971de6379414d8de7174248fa779c19700ca0b8476c916322a645bc00982089db30034007901a856309fc12182b09d0b448c8da4e758936469a2a0c06f066215040d08c651cea37cc2a1850902ee18ac8714e759cea0cc42a084af0342471c6328df701d6019424b809b23f21dac05081470b5e06dc1c6921d22be007c01985cb167939d6a258033243937fe0288de3042a37a4082806700a637bc0118f1f1bf60a3c6fa8ddf0316024409e8df701fa37fc21a85af093a37cc25484090d76527c6f08e6b097e11b46fe95430a1d39ae3f987ef22b251526ffc497013603f4223822d011a37bc8f080231e3e37ec6e98de500ce0a3c6fb8ddf0b5e10d40c5909c9ba7111c3029167084935c600e80a3019a37cc0468df5088e34646f84d2380d604140744d21831a0a0c3f14d1f81320a248b14d19992e03f46b88d098fe61ddc6fb4d018cc637ea678c27d04fe0a041428de71bca544c6fd4cef896612b46fc8df30136063c8b19161192e530a663cde9043603fc142924b0562090c6f34cc5872e37aa65ac49d1bf532968fa80d5088e00d43028424993f03e403f4c9981fe131264bc42f1bed1e2e121878a90872cec6f280ff1086458440e84a500d232242f6924b247a379c150923f192737b4646c1971bbd32262188989894a105a306d36301190f161458988834718a46fd8df9094e0a4c162826104c608e41e28de31bca06ec306828f0d123194322884322de3edc104821705ba349c6f5866500d60c2c18686e90dfe47a43108e750a7a0e0c0d1801f02e918366f28dfb051e1a3434480e5092a)) (q (ReplayFast.packedGroup 6 0x8a21d4c757095e31946f489c91bbe47741d48731229a083c10682dd054204e40cb8dec8eaf44c46fa874b9bd61be616e82f31bbe320c6f64609843203ec8b591dd010117ee6f780410876086405e8df30e761fe4398914d0876086400384a9081239b46f78ef51bf2377c8ee85fb22d24ab48db45fb818e06443ab8de0832b377c0cb8b6c826f37dc21991451bda377c8ee81972b7104d615185ff12d103061db89d8817f0bc46f54007800e37c483780c11bf604dc8df8ddf017e04240c58134818337d40608de5017e001c6f885ef192e48dc5d087da818317ec0608de1022e04540ca45fb8bf60a546f480fb1bbe0a846f681970536379c04c875e8bf703046f081170066007c012802b00623194105820d0bf62cf209dd15f1e0a1c344a141378132026c6f386291be503060b093bf29a6001e6ef818b1bbe001c3048de51bd60b846f680c11a4e04ec09b85ed05ba019405f8033003e0094015808b18ca1be43bd8de9072e37d41c4838101fa1bac35a93b70bf217f43498dfb022e378404b874a8ef7377c0608d27026e17b405f810901f608640a2920b0ef51be614b829d1bd2379c07d821903e918263028136818304dc21080c10066007c0bb808d01aa42ec270850e827704dc2fe8ca51bf504de6fa8033026e10942138ddf01fa18246fc86f91a4e477409d80c7032237842218def29421cec3fc84c108da37f41324757808203f405e84c11be611b46fe413b80661be469391dd01fa377c0849169027642d424e87371bf652844ec8dee8df300cc09b86f88c1303f40198137084a109c6ef8065017e066424d87d91cd621ea09dc033026e10942138ddf017e04248ee9169225e42d400194b4826f377c05f8109092a12bc2548df91be637d40cc809b01fa04d689780c18fb2377a003cddf017e04240038495095e12a46fc8df31bea066404d80fd22a5001e6fa8033018210942f68ddf017e03f409d8df91bee182c6938609026e477421d8de90eae42d409a911d0e6e379403e80070411182e0a381768c1337dc05f81370eae42d48ee911d08761cdc1d4860b1bc904ee07e8033018210942f684e11bbe02fc0848c650332126c8a980971db237846f281150495030609d90b50e6e215c69380c11bca04d46f48df523ba0ea607d94a1298e37ba09ac03107520a5430440c190ae349c09d90b50e6e1d5c88e8427017e182c09a8de901820ea242bc13b0eb21fe421384451bea37bc6fb85af129a215c6f483a9112632d209ac44323ba04d46fa460b84322dec00382028277377c0c5813a826f377c08491dd026d04ee6ef810902750ea66ef8065017e04243058297052637b46f3819701320ea48df91628c17377c05f810900660094015808b18ca03a469180eb1a4e05140c5813322aa42d404b80030e6e378403e8115022e182a304cca51bf618241064f4d895e12a46fc852f1be51d7e05f81090062454c16e820e8df3111c212460b884e180222ccd191be50af637c86928497181c3058692832b319435d9506817f02fc13e8031041602fc0ca8dfb0522092a0cac0bf04fa00c490140bf9bca0a1c6f3828d1bda02fc19880330056009400f93b709c2046205fcde5050237a4045802b04fa02fc1468ded004a03a41438de7051e37ec0188c6521b2189c15e8c33070102fe6f28df5050237a41468ded051e37ec05f827d0212022c2598df91e9a06541c5838705ba0e341cb85ad29f6377a0cac28f1bf612b46f984b11be20ecc2598df9050e379c1468ded0192042418b83311bc214bc0ca875f0fce11627a6c28f0cbe37ea77ac4270b52126c3fc8c98988316a46204e8580c616a424d80fd0fc61fbc846894d08da426c29680ca9c7b07440e6862e929312746f98265129a0ec44a44d6f831e39d2652c49d1be9320e0cb814519063a1464ec0fd035306a403e4c83832e019407e80030012001401f81331bc61d648ac8a390fba17b442f8df10c1237ec633c49d0522458a631c0671bce02643988c930fc52dee10c94b696d737c42138df721c621ea59ccdef1be20ebc24c80690146109c07e808b0956198c6fd844b00d6041469191e523d20a5c6f28de71bda17bc0c68d6f1a3d215e40f87dd1bde215ca628df090af109c2d780fd10ae37e424d818f142312fc23689ff8ee2426a42bcdef0b5e111c4ff8d271bf601040a8885693ff109c2d780fd096201bc15384470bfa39b469381071bde0544a5087370e761dac3fc894d01462dec3a18b6b036d253607e8df304ca125c25f48938962022c14c8d23003a1f5a3dec14700ce026c0c7849b0b5e03f404582810e9a224c897881f2a2237823b8c52d0afd1d5607a815100f9129625287478332377a252c43101fa1294034828b013247e43a690b50fba1d543a385ef1bca44c416e8ddf218253023a3c0990516129403480fd0e8d1d5603480fd0e9a1f748904419851608aa20bcf71082105de0bb820780461f5c6f48cf101f60efc6f9809b076e37bc6fa848d04ca125c6fb85af086a12fc4a687ef17921f8a0bbd44b02ee18146f241cf811609f4142841682ef12bc6ef8507289617b4035808b18ca37d40e780fd0bf217f43008dfb051e527c77982071bc237b46ff809f065e04540468b3d1dea05da20bcd231bd1081ea2585ed1bbe062c1038ded01fa07d4a4f8de70a8237820e7cdf5093a) (q (ReplayFast.packedGroup 6 0x68c6fa8135054637ec07380bf01f6004469394c70c0a37bc204860b1be5068e09a82a31bf602fc6fa829b1bce02641508ded04fa036407d80111a4e109c0e68de3037a109c24e80fb0022349c0d181c500da004469380070072010401b8def07ca07c20dec0bf026a09f414d8de71bea02641038df1037a07ba103c0111a4e181420b83a91bf107be008840b0895073601f821b00fe1ce43d082b0837b0044693821b1bc607148c241a3991a473209acdf5017e004469381351be212640d185ed0bfe37ec14281bd039a086c6f188430c89073607d80111a4e116401c8009008200fc42f8def1bc61f6c2f481c50f42470c0f741bd8022349c398913b1911068e09a8df1017e0a9c0088d27011648f46f1803f0436116439c87a1198e08340e68968826b1d7c302808b096225a205fc0111a4e37a405f81351bca18143ab41359bea37a405f806f011606f409a849d092e37ec6f98299014603a209acde91a0237a410381351bce0a1c6fa80fd0022349c03181a3026a379c0df8deb1bd2081c0638c93052e0e5c33182c51bf609041e241bd826a379c14380111a4e37d407e8de9017e081c0318495095e12c46fc8dfb0e8e068e04c8984826b004469381351bd6085c6f18df501fa37a405f806f00c6022c8f481a31ece12bc25484b1072e37bc6fc8df31bf637b421b809b051e063473a41359bea03f46f480bf00de081c04581bd23d204d424a84af095212c46f18df91be637ec04d8fb7051e447414941bd9bea03f46f480bf00de081c0458de701320a1c3ba916f223a09ac0de80e9092a12bc6fc82939c0a377a0dec0a3037a231a135cde7013203f40088d2700c60a6414b8dfb1bda324c63341bd8bf217f431a41359bea37a405f806f0022349c04591e91ece12a46f78df3017b010421b80bc817f02fc6f882070022349c0458df501fa10c424c81bd1be6474c8b087f3026a379c05091e51bca198c2608dfb23c20a3c4498f67042e378a09acdf1040e37d414981351bca09ac6ef4135844a06f405f808b02690a4e11281bd1be637c46fa80bf01160a4c6f281359c4604d431a4293840e004469391d30faa452c0df82870e4a198c6fd8c9308320a5c8d9426b8932004469380fd00c637ac1cb8ded19260b8468f916f1acd06f605f808b014647946f28df51be2004469386631bf60a3c44982171bc606f415f8d6521b506f60088d270cc637ec6fa828f1126085c6f1866518ca068c0de86e904d652ec0f641bd8022349c1478893042e378c0d18de7094a37e424c80fd040e56b46f791dd1b69068e1499264817f37c410380111a4e31940de86e70df2215c3318dfb1bea250c6f28e232b861ef430189491be612ac6fc84a51bce068c05f86929293004469380fd23a645846844943848212540088d27051e224c10b8de304c2379c0df83c49127004469380fd1795215e15f86f88f7b53e488782788df3081c3318dfb0022349c6fa843101fa518424a80630f7a37942a08de31bd60e5c6f686f9031a53e48ee8de7254245ac68f47bd8022349c2188495051e37ac1cb8ded031a1c946f984ab1bf221ec37791d90fed15068e28a38837b31940de854128c106f61208207092a31943318dfb0cca1ba4131826b1bce378c0de83c48a830e7c6f544598862327a103cdf508b2198c6fd82071bca17bc6f885ed0a8210246f984a300de0044693808b01fa1ef414991e9058a12bc1308df91bc6085c01f8df70fb310ec2d48ef9193d1ef63318dfb040e37942f78df10bda15043b9c4090c61182e25184371901150621382071bca198c6fd828f088637d46f78541011601bc8f480111a4e01046fa80fd1bee081c6f2849d0c16028c074829723ba318c03e460b8c1637d222cc2071bca17b40458663057637ec6fa828f0bde37c40378459084e110c6fb8def0a8203a4051860b8b5e25222a0c4af095237e46f9809b082d116607e808b194a00446938063078610242578df31bf2026c6628ded0dde066c9224417888637bc6fb84270022349c3a38e8483cb085c0dd803f193e0794209c7730e710f0e03780e9005e1092103c5ed00221d5c69341cfa20608320bbc08d22ce31e209dc28522c5004609d8dfb002237c422382071e3d00460bb8de919e237d407e8ddf1bee12640c58147085e073c00895b8827705dc6f48cf11bea03f46ef818b00ca127409d8df11bee051c7358776839f051c21787d8827737d424e863f02ee37a467880fd1bbe062c2238deb039e37941e180990136025c6f38df31bc210242f68ed91de637b42a082dd02750f0e2238ddf078637e43058df6878737d407e849d1bbe01940bb8de919e2062c3a6881f0c7e37ac0e78de50b5a130c23683c313fe37ca1e1c1771bd237d46ef87bd1bed073e63286051ba641c471e83c327ca083a0bbcd71039e05dc6fd41cf9bea022c449885708b237c20bbc79f1bde04146b88df5129a023420980231bee16bc21a81cf1be205dc6e985b51285073e6fa8df7086a127407e8ddf0316102c68c83af082e073c289494d8f3e37bc6fa84471be22dac68c8df9167237ca0e7cdf30956073a4a1ca231bfe37923e9c7d30821215e25682991a451f660c584168ef737c46f2828100d203f424a8b3b19de37ea0e6cdfb095a37cc2598df9192e0ecc04d806901fa12540e68de704fe063c89c475f9c7a) (ReplayFast.packedGroup 6 0x1f6e3ed88431461217e02e93070809215e0528b531de2093c7844721814a09143904843943e1f6c1e78a248fb73e4450f47bd95fa047c4db47978e32258a3bdc64d22c91dd691587028ebf0d241aa8bb08eb71dbc33885da8227044c9814757868208e4acd932a8ea72424abf93f68e970d0ca9d4747a0d6485a3a2cf7302f639a239ac05501691c96336939c8df31c5437446478c9a18d635b940e8c1718cc13c84ad1e75182601a823f053e3baa301c4631d7917ee2e980c88b0301440474545a7fe177229dc6d5273913060d0872e896308e41a08278894b15c485c44198e2a423a20bc71521dd0f9658289f314aa457458343a98c9652ca1d2c65119850e8e1fc8cbc856319c484942af8dbe124a14dc4d5200254f427e81250246108c5498f448527089418e426b89be108c288422f8cd24a8a104c0331c91081e08f8af684070cfc1d241f5a32e18ba0f7c2bf074507364e884371b9106f67f8950d0c5906e626a930a835351bc18641a38c7622a20cac63b014e15943cb417d869e4afa09dc2390c6504d601b81338ba608f4064c4630c65030e2b1855f183d02fe0878170811703ec09d4013933e270c1a783551389004607e8752801f01647c6400d88ba398a003c007001a3794140828f0371003600380c90022349c0068ded050637a46fa874b0025003600380c9001d001e0088135000e32946804007800e00346f2800f8a8a377c05f80eb01a6004469382110c0a37d46d58df0801b004469391dd001a02fc075800f1bd2022c1c68735001a02fc07580111a4e01ec5e480030185022e00680071bbe022c0c580c3801e37a46ef801116fe349a045cddf017e03ac0088d270132025c0618de71bc20abc3be400f801a001c6ef80bf01d60044693818b0efa37ac16e8397001e026404b8c72801f377c05f818b01d600446938063256500360038ddf017e03ac0088d2700c6086410b8de91bc637ac1cb8df5028a062c00687e30e62003c002912e801b377c0c580111a4e051404c809718fe0032007c0bf01d600440d48d26800f377c05f80eb01aa004469380631bda065c0078de91bea05140038de505c2396c0458de2800f003c6f480071bda004e0088d27221e378c01f80bf1bbe05146fa819701d6018ca7c8de71a3e45ac64e400f800e0044693800f043608640be8de3038a3792007c0bf01d6004469380631bbe37b40cb800f22c645bc8ac81331bca0b840ca8013197104ce00380111a4e04cc01f8de3038a02fc0b3c0d3041504ce6ef8ded032e00446938063017e03ac00791dd228d003e0038ded1bbe02fc06980990006003c6f381331bc6071c0be81670e6244fc0ca91911bc90656170820282fb02fc06980111a4e08641058de482cf02fc07580111a4e477403d4133800e377c6f680111a4e086c0998de505c222e2099d1a7000f001c6f28df5002202fc08380110e96349a045c00d0fc6458c8aa873122de001400994a100fa08246f784310bda39b46f8400d817e37d46ef80eb0022349c04c800d1bce04cc7b390b51bde1cdca504007817e377c0fb8ded01d6001c04586bf10ee0c046f082d102dd04de2d68580826b041c05fc1371be2059c05f84af0e8e37e205fcdf5026e37c403780111a4e02fc09a8de5043203ec045817d1bda471c6f381950bda1dd489f87311bee477489441959bea04dc6f880111a4e02fc09a8de5043203ec6fb91dd0876020473685fa82fb32340b3cdf502fa04dc6f8806f017e04d46f282810022349c10c80fb011606f46f381671bde010421b8195239a1cc404d800f227e37cc10184a9238e37b41708dde82cf06f46f380a11bea05f409b8df100de02fc09a8de50502004469380fb00c6022c1db816722c6026c6f984a9238e03a46f6829f1e9e04dc6f8809b1be612a47364167837a379c0508df5026e37c403780bf0116068c0b38425238e03a46f6829f1e9d059e8b780111a4e018c05f80fb02fa04d46f28281026e37c42548df301361d143ad8219095e37e4917879b056a0e3407381bd1bce022c0f78ded039a1bac1c48f8b05ba0c5c19882031bc2004c7a68166839b02fc09a8de5050203ec0088d2700c605f409b8df1095237cc04d874d103e37d425781cd1bf107be05f81351bca0a0407d80111a4e018c0be81371be212a46f9809b0e9a207c2578df91bea12c46fd86ef039b46e46fb41bd9bea05f409b8df1017e04d46f282810022349c10c80fb00c6022c04c81bf03ea48fc8b185ed235e20748b581951bde0edc0d18f53084a37ec0739117045e191c1c6834b1e8e37b20d1c0111a4e02fc09a8de5084e18220cac041086e327a0becdf502fa37e405f81351bca0a0407d80111a4e08640ca8ded026e37c4037849d092e37ec6f980a30e8504de6fa840b017e04d46f282810022349c10c80fb01162f343bd8431093237ec09b8de701420a7c0748ddf037a22240d141bd832e07346f64137826a37940088d27017e2f346fd840b0ef604dc6f681bd1bbe07361528007011631940c881991bc237e404f80e90cc24b2c374853b02e106f609a8de5013212640088d27086202fc140821901f6068e03190c8826f04d46f28099093200446938431017e0a0410c80fb00c6323486441358022349c05f80fb026a09f41518dfb0536379c6fa81a31be210c40e68de3093a026409b8dea8347)))) (q (q (ReplayFast.packedGroup 6 0x2b2c34c884110622edc563861f0c322b445128ad2976f1a641e784bb0a2e427c0c0888e91df1ac426e874f20023d3c7428747144612a42108e6c88bf0d0430a845e83af13740eb445f8dce18844cb845f0d62137421285108bfb158c5de41a98bfa18842fe8ef90b0a15d41a08ef11eda06a426e834311de3d04579874918323d1c5d98519176d3d1e3628859210e2adc6948af491df3be42cd8597068223bc35f84dd0dca118c7a385110dce39b424545fd9df216141a088ef1de21afc26e86e70dc23c242888f71242e10242fe8f6f0ccd3dc62cd85970d7e13743728b9707be18027a3c4dd0b9653bc5cb893a9e832b2455b8af51e8a2bca125c6e504960c0277cc8ef09ba3f0a0ebc1d70a8d23be4778f471ff62aa41a08f6d1e823dc47a386e711de265c22f84dd154a2a742318fdd29de0d2c4448575022a3be4557851910f13d1e7b88f4111de265c373834108be13742318fdd29de222470885751e8e04549558ef910fe2174560933515853dc67a088ef06860d0426e8a9f156653bc7a3c6ab06820584373845f09ba1b841aa88530f6a221442386f30aea18fc2a381d70a26199c221826f09253d061a18ef115ae23bc77889d90b0a3bce0d98b129de313742cc8ef091df1b8437286e7068206a426e88ef1e822bd2477c34303522b240d48aa303521b9c1a086ab069e2adc16488ef0aea3d940b0947721521ed49868ef291df4aac0d9887d15da1ebc477947a9e831664aca8f471e813db61a08f6d0dce118c26e95511bb13dbe26e948d0b2e166c7af4f6d8dc21b9c1a181a923163b667348ac89d0b1ac42884e6983662bb2144c28d05123f02521c4dd291a40048c58e3d143303844a741a99db241b426e83410dce1d1c7428ed92b4e1b9427e83fd0bca0fac0eb81a928821a4c7348510925b28640d98a4283af137428641a98dc21b9c76c8e852b4e0d0c35f84dd0d16462c07086bb035213f41f585e9291a165c2cd81d71c7a084c4998f5f054730e44ce4213a0fa084c15194ba83af17942f4823703ae53aca5d41a989ba1b9c27e83eb0bca0ff4370834123161d1c7a795a7125a52341a186e50a1a3c240d44f678d1614427a7d5a709ba1ac43a7900107d61d1c308850d2896144276cce850c363a1476c8f4f0c3a16145d24f4f89ba1b9c2a385130a1e0efc254861d21753d3625383c49e8f18942a34ed99d0a1b641a083431db22b544fd861d0dc21b9437385c51e822c7c561834b15ca183c58d86a91e8e15d42c28b11097643ca7a3cb1b15860d2c26e8f650a8e05842049021155e5404939943c9db33a1430e8ed89e8b0d2c43c4f4189ba166480286b70e064c540ce8b969db30d041a186e70dc21b2442c8863210e209c26e8ed91e82151c234850c9e831b642ba85851d764e8479dc1b3158d3aee55e8acf1a522c4a533cebb1619298e5318a669e5b1aec35886229e431b843334f0981c24a9277cc6e50d62188430085109deb39d45864ef38dc24c6c3174ef18d6e143a742c6e10dce462c742492d8b32565435b865912593b6632695949d772b440da89b49d0b18dc58683431ceb06cc5684e698d1e01bc7c681d31e3e18ba176c59f05d92226444854c9cb704540ba4e4986aa211a71ec123024a00da65ac6371969388e0c591b48eef03f43bb455b8ab64dc270bc69f2641117e22f959e9c030d04a954dff8132550244dc49f113537ee23791088e971c5c3a542f789320bda6fcc7091e591836082860c9bef15c4a0c4df581da540a6f9c2bf23251e3e0a1878e9be30c0ca6b4def8d6e558a6f6c095244537ae26a95309bd301aca4e4d478852351a6f3c70f23b5010e078804288f7156c23d4de58ace4dda6f1c56b286d37861a194529bbf15bc2de4dc78aaa49822e7c2d30b9d36fe0f681f1038e54d26d5c695161135c602d90f49acf049c095805d2721359602c83b9090a100a1cdc0f125350e561ca839b0dd12746344903c839b07344e88433085e10ac6e041cd839a359421c84351b8d3596832843b1b7907360e6906692a7254c8224d278542084268cc55d07aa14647c14d098f4e0b9a680c6ad121116762ce8f4099e315dc8794985857e2614a294cef8c7e50ca663c12507ea1402662d24b0669330ea6a93f690db21b42884cbd8cf20b9a65cc56f23dd20462ac8165102132d62b0936c994b1a5496d4c9d8a3a4f522d9c56d0b65325e2e093f69927186c1ff4c8d8d2e170431b90b1125132260b0947a882f1a7c20b4c838a3a4b5a0e6c1cd20e507ce9c281f283df0d0c38b81ee9903072c2f38eba98ff0ffc2028059215531ce10a8e1698cf1aec2884c65831e063443c4c638d2e1a645ef4c3d8c7656425e6c57109f92d4e04c917690af215c5a98e00979716142da4bc9987a40e25d0ceed20052dfead083de96db53e410882a106692dae11e81d6967712748e841459e0205146c04b3982ca5402512c5c1268d288e26a900109fa017420183b70a210a4e1a38292943f1b54164884e93ff16644ecc4dd1fb9272641d93f6938b16fc33592a70c5d270e064868d29dd267e1839256930b07b48d681f092d31e34319494d8aba4e824a4c4991b55250e26b84632aa2140a463c523097215e49bd48b986de13b432a48a98bfe53aa449d0fb10fa1ebc4079417063d22260b78175033e151a43bcdc108e236fa421c24d1e41) (q (ReplayFast.packedGroup 6 0x6b44d44765889a384227ac26904e217ac856863288f3135423c44918d6e0edc176842488f313f4a9e953308eb0edca25429b89aa4004a9e8e3d076e13f2125ca09171d06a67a38341068606a455e81b3156506a67a380c3274a092c34a86e70daa06a4581816505362be4265876508ea1d843fd886b030a13d4052847909262bb223ac6e701863d1c12581a905361d945818af9099605949d28695101a3c2c299844d0aea1ecc42d876324ee0614052847509222bb23d9c8050f66144a402c6c1174a43f47d28b0f25522c4a3d9c42111211d965818af90996059436a93a50d2a0f2c27a87fb100a200c406876510aa3c2c0c2844d08ea02942478aec85373d1c06181a9160605944828343159e24043d993a50dce1b9426a9001024613f4092829b1116216c6278f8321d22aa2627c90512021734448d335161d222e3d7880f2a020c7c554867b251a3f0a14dc90512020d1c1a4888b155106a6061834322120d0c12586e102ca06cc0d4829b1596146491d90df27a50a6e370834304961ecc0d481b311d2239437386e509aa400427e829b068e222c54f835515ae1adc28884d50d6e1b9c27e83470dc20304380488b824a135435f953d1f060edc3478c4f1c790a6e37387b3068623a447286e511262b5c4458a9f0536491a445c1650d4e4674a8041a9836615d42d5857715ae1adc3818347035253d456547b39e8e0d0c3d985978b2e26ca3d9cf47068606b40d58ace89d3146491d42938696224a125ce5b1e8e0d0c12584e9035a165a125c3410186222c149824b1e8e1b0472d8ba50236055c4c78890849705d408b80330495165e0d989a889d32be408f89b28527222c72d8f4701864e941a190c10dc209047778f110b2e3d1457c84e902ca41bc99a8b0f0842144c36285750cde14cc3d98292a0df1afc42d88610f5e203c41e85330aea144c38186ff081610841a3863f161e0c7c35286790be13d1628c91169e232c0c28c8af68b2f165c28c8acb16020d2c83788928b2f2b3c48188ff162605941a588930aea15f42bd851308422c3c1c291870c86216c0d791750b2d3bbe4458e5b06863d1c86080c306823c4457c8acf1606059487a8b1306963d147d288490aea216c432863f1f861ebc40787c909c240b4785919902ea0a2c22682a71ddd3c460618343221e44241a180c32182396c86c81b315ae05947888dc6a1b32bdc56590d91601443e72d8343221e43d488bc1b31595443e0618343221306cc56650f591161afc7a380c3274a4304370816509961b2442d87af101e14cc7858575089a1c0c8548347064243ce11286329117222c1a18f47153e06cc5544e5b82361b9c800424b8d7e396c0b980e5033e40840ce824b084943be54980370ba625022add2c70ab50a4e37086591dd20a4caab50d98aee3d127a0c0f31e8143261a38646a1830d0c1a090c091170d0c1a0888b21832acc7a3909383662af2835c3ef2901222e7a3834320d6046c37390932002222c565509381860d0c8358acd02ca424a85cc5771125424e35386c310b61ebca808853068e191c56b506b8692424c83550b5861a0562849c7af02f25402837caf90aee2bda835c85b21d1419e256846aa0cb11343184e778866087a6a2cd45029239da69cc1471a710e1e1c38297264940f614080ff2ace086495b500582ca2c227fec38728913ede9b48b009f3b08cc3184f918066008c097415b80360094035815a9f0725047b98a929efb08948624f75a896401a2fcc58d0bf13dce1db953c9ee3158c0b284cb29965402449c1650ab2224a7b7c6e70b793db615c86669ed3017c2f4921a82b704bc0ad4f59a19a53927a7c0ed2521081e10389b09e8f1b9c37085bc9e8311c47a04eef9dde3dd47ac8f7d027e4d527a0c4970e7917e62fc8e6c8b2f0d2c3d7947706420b3411541a9a47605943fd880322b6218c7b4831e82c726e408f8afe81871b84373918b0686058c0d485971e8e030c2af8ca49e130d3c1a58a9c81873d1c1a1834102c6030c35f85970d762c3c55e8aa92a8e27d275dd471158935ae0d98ad4972b2acc4298a9e948706cc56b40c38686030c7a048759de62b5a061c0c30686058c2cbcad50a9306cc58840c38dce137406185490aea06a434a83431de21b4475d88750bfa20a443e8d6b0c7e166c2cb948d0dc23c2497e48759d760d0c1a08ab31e9e3aec37384dd0186152490b83431de206a437286e1172a149c784906d09fa0ee402e84dd0a9215d4a4689a90abe290c43a83550ba651bc54f4b959e9e06a45ca4f4f9d760d0c5674ebb8dce137406185490aea0d0c1a08ef103664b8475d4c4fa2061eda061c3410352313c09880c31e8e32942af856320da2be27a3c3431e833bc456b8ef11de5030e0b18ef1163e0d0462781310aea05840b183430352030a77cd15b0cde51da061d06d0da24b7c061882910d621f48ad8ac315aa2ef61a58ffd28ed2cae3528b2a976f0d24a804b958abe4b420b1c8ef1de2058a477c6b108bf13742c2850e82c71b9c1a0845f11de06a41a18163172a2adc5628ab9157a1b445db86211569058e37086e711de4e2436a8bbd0c423be434c95250f4a1f1443e816315ea2b9c5db8b1282c71b54435915b069646640d581b31366240c4cf8aa905924aacaac88530d5641fc17484a70516058c4434ef983662be25decac9159e) (ReplayFast.packedGroup 6 0x318c55a8d411cf229bc8ba8e990c722ea49b58bea9753132c35b87090cea19345f04a6f983629bc5d381b317c929be631867509962fbc5f88baf14de2ea431c95911022216c2ba8bac97e32fc431c81b314f92fc657284cb0cea1dbc42e90fd03662fc27b3c70925521bfc35c8b4897e319d45f893d710212fbe5d581b317dd3a6696a8bee9cf31c243268e790ccd2eb695490fd17593a1e70886229cf3006c160862325521cbc70890c5095655c26dec5cb291d0d4e22683529a832dec698c56f12e93466112862e97ef287c2eb8cac97c31bfc2ba881096f72dec56c4bd780361c24a4a92fc96f72b6c5458ae10ac219345108ab517ae2dec56e4bd787aa18dc83a8ae296f7132c9a7857510562034a4b48bd9d7a22f4a5c4a8b8c46288600d92a90e5e068432986b50e12172c70890c52a8a426c8e3948f0582199a50cccb5250927461a183aa92bb1984a9d43298b8a1a744c8895d0d121984194495d8036118c2e28633047a53bc4a790d506560fec1f493bc826b43541f383f90269256634782d123fa18ba4a7c01b29de05b47ee8463066225a43188743015a219a48cc239273604ea281c3fd1302140a480c0bb044e015ca4046758da219d457348f998fe4352194c01b24c6171443b832921a919d67788674865303241fd823d0652139247acbe117ae2fda475c5670b121a3434385470c4a22aa46dc5670b12193490994b911560c9433f91ee826b006c20194ef02da04d2462c6930f1b006c3c648ab8b12460243bc56b0dd119d6384864d0cea1f1c74388aa8ceb1b4c32688770cea19a442e87a70d8a2fac8728615068e0ddc5108be921ce2d0a455c6d311562e9c8648390917b1744a6e48ab8d6e21dc44bc3671bf121de36a8ab481c30cc40b9406190ee34c200dc01b00c24af2037cd850bde36f2036c42d1fc901ae1d783d8805318dc45640258d223d9a00dc8eb005222ac80c8029004a006c036830301c224044a7891911ea236c47c85192102216c3fe8cad079601bc035844a804b225c01481ad1201006e01480e1004a006c45e813d129e231245ec0291179244610a8c4c91cb3aac6a082171d31237e2b386f8915f15a481a48a18dbe199a06ecd51042a353a036c95900da23940da890080db01b406e86211141228e89f873116f5056e24c841081bb228c06e830700db2464457933510b61ff4451806f00da144ca9e86bf02b613742ba869106020d1c4ac89011156496446f88f511f21fec0bc84e8915f22bc4884959805223aa492c6b91bf100a68da8028915f185c47548a3914623aa456c6d3293500a638a8ddf005122ae070806f254a144a452c6371a3100a630e80289147481c06e43898c6e17049a2415b80de2d6a06ec8eb01ba4a7c0ad8389115e2294492856d1ba24a6473c95a711460f2c45588ac924b4a7c45ec15b07122864452438980d605720add29f112e139c0ad40dd80da03744e894af26fe428c54540df9f463e6a06ec8e501be037431090a30712249430a88bd069e257245ec06100da256489588bc924b18844924fa38bde3e8a8e1c7150ccd46fe2ac9276a37326443468fdca36f086c6c651b58ada40328d9c23d067546be9d288052739469e34983332a31281635286a7140946763168633053e54628c9c2c9155122e645c836f0c6924261a4890924da4cd28bbc0c304f53a2e8bb8e8aa32305ec0bc8006a2ef06040bc8e0ea2eb446c54050778952550a70fc49d094e128c83b4b9f812a026c70f4649a2ce2e7c3244dc583163712324c49d050a1922803c34106693cae35f8511200e1a44704d3e52569210e71e850089cb1a4c271c4e509c600da126c24d1086382423b8f2aa2cf127426245498c2a15228a9d00329ca17aa8a2c4891d89450e09d84ad1e7d44f602b81f097471b4436a8ba2a27306fc143822aa253174c11b862e9ba70d0411c827682ef111c6e98605006a05dc069820ca24702849445121833a0cbc5cb511d8ba2174c71e4e4b8d3e392a854c33f06694226840908925fd3dd67ba90a8a237147428c8a7c82cf059c046510f994a2c42884c9fd21eb078452f50df8e12199a86cc6870c5d43063688c8c9f133e2400350b795265212849c3e11bc541be85b92249f07026413f91629e9308e4a5d4f118c720aac0f08544952f123c6b4848a950b2a1460a863b152d2a1631c863715093bbe33194ba9d6712b479a49298b8224a2731c4631cc5396e985868d1ffd313e16a811891171aa42bb90ea8a4b222c29293eb15f1222e4d589b30a2e26ba402c6d30daa2aea3d9c165176d045e1a48eb32a4d030e1a183410186045c0d48f4721260d0c1a080c3022e06a47a3816503662c0a2a4c6210c3615220d4cacd02ca2aca08bc1a90c421ac44028f4701860d041a186e1111615d408b8c4f1cb63bbc5668ac715a62b2c2bb851715ae4d3c3d9899f153e22a44f581ff1e913bbe37081b3189d3a16326934e9cb71ac4a7a45258a4a146c56d488b835220147a380c306820d0c37386e11116313e5678abd161e06ac4d9899f155227d4448cbb724e6549a445c6210c36152477a81b3159a2b1c565851727f1045e0ba8173022e00cc07284250a2921164cf89aa8a931ac426a874f1d0a288c1f39486835306a42a441b983722e92402c1a90c2a15261a18ad51e8e15223fdc7af101e0c7c33d88448f67))) (q (ReplayFast.packedGroup 6 0x19749bc91390afe207c3c947b19b8e05e491d467d89962fda115c22b0bfa2a2c0fd824b0ada1c542dbd4590b6d17f60fd8ae6845707ec125822b0bfa224c3d893cb16ae557c0d98bdd0ac6225c31b8bd30cfa54b4a80822502c205944e18be4912f1a5493b90408f63225c4eb89c70f622f3c590c637299d1ec64e38563194a18dc59088530f6221748744b2182c20594a3d8bd093af07ec4eb867d10a5275e0b0947b17cd271e38a8dde912f1c545c58b850ac6329431b8ddf1705224e2fe822b03f62e3c5d88bfd11262edc33ec7b110ba19f2449c16102ca51ec5f645fd845607ec1258b4d168e2c845a092710ac6225c5a188930aea4d949d58b3e845707ec1258b310d4e271c361885b10b21ebc3d189d7027a2d145b882c910a654b48e094f105ce06440df82871756395c35386c310b619d42fe93790456453c9124b7197122dc25a2cbb103662fd24ebc1fb04960e0ca3349c7966207ec12589c7027a275c7d2887910b615d43d78ba710a6395c5a24bab9f4a21943e488791092129c42d867517be2eaca92839117f3091c0d78b52974f19d45c58b852a4a18dc81f49d78e2a1a9c0fd8b8f17f22f8c2b1853b0c6e377c5ec49c78d4e092c4eb8fa510f2212442d885910ca129c3d787a30f92271c16488532a5a0ba41738097021a0a1c5a291990356221a5a2c16102ca51ec5d349c796e206ac4e349d7976206ac4eb4b3183f6092c5a68b4716422cc45a086a310f2158c2ba853b036618dc5a29365167d4126234862ca083216c33e4e57859242048a090891d86216c43284a70f5e1f24a969477233209fc72b503fa6ca2e0a7d1c355210e456c42385752a0205847aa4e5781f64432504c1650ab221424edc719075527565d28ffb15b1225e4ed85670b0a064c0eb83bf0a252146435915b10a51d7e93b885a8cfb1b148c386a7169919762b1855917b50e5632d865d01d1092e1258b3104961d7c5b8424b84960d245048b4c83f721445ea90f710a22f540fd86af112d07ee7d188510d5e2f540fd867d06e23bc472b43719bf20dc432687090d3e15c453d839513a93e8e5f78bd4969309dc857913c95173cec56f4a7f8d2e4a1a45ec29d117921464288ae494f70b0c33348518cfa2f5442883670d3e37742a8833f207e1cbc53f867524ea1a5433a918d169121465ea87090cfa2b847d186390c6e2a2c820885112ae29ea820c74b0686392c5e84a8b95c23e8c31c8a4f0a5a2f5433e87090686392c5454fa39f463bc456e4fa397aa3e8c81fc36d216d3e8e55a8ae10d2a19d40b28559154221ac8ad9501068e1cbc9a68ae29caf193434f86b709aa191c97d950b11793956939831c97ab39545634a7f8e1219f4725953b14fe25d44284a7f8e1219f4a9d8e4b17aa18ec53f89758d6e25d272ad0c91f452e260d98b8897cf05945f349758e1225d22c4c56d0e1616242db4e538abe2b7a5c3c559170d37362b2855f17a5167e2cf80e89a6b395c69a847108de394a69ad03f08ee3952030c0611b9a11bc23b8d349caf395c82484732081436e1b695a306dd4326a4c867ca0334d7c571467da03219f41b390c90d5e37e232ac70d0b2a19541d350c98cfa40641b390b78e5e188a32ac2c30e1a195245ccdef117119564e08655283d40d608180b8a0332b1c94a8fa383662b7a7cdc1e122ba0aac7c6c8350f0e41ea00dc01b22453cae00d8f2a89cb006c27244e38036138a704c01b1c11210e00d88429eef006c88e429b80360a6a7b3c01b21dd35c600d8d709c7b006c71e4f5f803642da4b4c01b12d1044e00d81128b9b006c2e64f3d80363cf21d2c01b074922e600d88b8801f006c0074e99803653324eac01b13a93a1600d959c967b006c59e4e7980363dda6a0c01b2b6d343600d92f298c7006c9e142b780360ada1b7c01b06dd195600d865497e3006c7c64be9803651ba1b2c01b06c92a4e00d8a92975b006ca0d4ba980364eda5c6c01b26252dee00d91e894ef006c8e34a6f8036479a50cc01b1ebd1d0e00d87429383006c86d40e9803603a201bc01b006d136e00d84da92eb193411c89748c6b0d1c31a4975917a1bfa4adc11f1355255e32684630c0626440ea868711570a746fc48a58ace25d2428c63914ed19f6778867c908b19342c488ab11d6485434486b92972457ca7647258e4a494a408c56107aa2294335866d0f563432391c521143119f656d8ab516f6204433e877b18c62b8430a8add1a6221144f684cb0cea1c8c5714845968a06b494789c08cfb2b6c40889570cfa1c2456f81ad108919f64088ab50c2a2b7456384cb18c619d4570816515422b8c2e0867c8e47170416486ad03fe21449f487228cfb0b24356867d176d255e40886af0d362dec2b791ef292a0d14742801b113a1c242ca8f5f24a1204656d801b14de2dec4088def12ae14644ad8b8c92af006c6988def12ae2e3645c82c317523c9a532d3cb171920465d68a6f18c619d45f88c1b10222f9c5f58a7b0c721dbc42e90fd17d2194c8b29081168520465728c6314de2eb455a8bf11836132c5708a650ef62042532c6a7149e18e48d748118cea299431c93791022216c326857521fa3d9a5f8cadd15ca29bc5bd8ab515c2132c631877b15421a9c9b285751ee221441a385c10e5e2b8a5d6cbad14dd2fbe15f8be18c9a3c9a5d6d2dd1753194c3114a6f95b6) (q (ReplayFast.packedGroup 6 0x46dc9578d7d04323e5a8dbcfcb236e3e1a89acd7d1f7a10c47d95025886e3eba7f4c05d080901ee140807a9b5340948174d979b1a3f9c21b8ff493a703bc89a42b5850e0a3c6cb407b81ee086415a91bb00f5273e0368da89347268c4e98c3d139d3ca69688a3a9b9735dc6bd84291ae936a66c58d850852361a036c06d086e10c47f1406d80da3fa24a9c0f5036d22fe4a988bf1b9636b26d3cda71b5a10bc6d44da788663ca245fc8bf0852369a8efd44d05f91a6634c884110620f4c2ed867724a5117e35f845e985739e45e74c0da6c21b12602cc2b180a154c6064557935a155c4d851dd8ab2307288dc56522352e462b2855917212ed62b285591769476e2ac8b0aa3b3158c2ac8af6a2fb158c58045cda2fa173459e51d38d4a1a8c61247d989361f623adc6c510b62174416875a8cfb1ff433e51d18aea16d28e7c6d524e947364c7827aa38b030c8e291c78142027413c51c581861adc6f78c3b28422864ab680e8a383263c6c051b58cae49d28d7c3cb088146364c7879f04f5462e30e89b4a30326bc28c89b29bc70fa46f151758296088a8b3d13129d6199a31ac2a70cc618d41c8514f83fe2b4a86ec21921b9436e2af92a297eb27ac0f08a4c97c70f2c9d445a197ea2c4a2cfc5a10b3d2ec60fd8be28b17159c2c545c38b862ec2044c6c1011123ae1b390da9023146440848db91d6236a8a3c0ff22cd24263528908856319a41584137893604da2a0c2bf0a812a0607e8a80929303d44a440e1833a038248cc341123145062c885b485db1adc17645958e1616525cfc097173d37de26c8df6a27b0cc49d94c73850231ca305c60b0c5d1d6e34b875a8ea71ab43a94e8580c6451a63ec49718f9288e3588a228a8b18e42a241a38aca068a735c0651cd51f6607c87d896770a1459d4d9f813a3a12158c6d705611c861538720928715ac4a14d2181f63482008c18f002104de0c781368f1709fc3c54017851e005a540c4991b3d29e653c8a809bdb4c8c6f64c63a776318a895c7151ead446e2ac8aea94f329e488d85231511101e02e8406873702541cd5123a10a4342210c4210d7624c288ec1791b8d44363708272a1df27d428c89f0a1cf2aa428c8aa4a117135484550dd8502539a86cc34f13cd43262d09226a173146457d50b782d642dc2a586911c9d42de0b5854c97a70d0c5e98df294d3286413089be94c32984534508b8d6e03a42d0850ea1130b0c740c087020d2df65be8e809717158c5c54c3b86f613b25cac6a726b9195637e8654835306a45ca4c25984a146461d4b65a6b62bf25accb650a322d62517c5650abe28ba324c0ff0c911dce19f8772969f158c2b28b4e9803158c6004c2b8aae1574615508182ca0c8a3a3c74720d929ae7a5820914d5410686e952c972f38f48004b518aca15645a8459b89aa15a42a3854d1706166c5cb47258e4a40fe33984f0940328043794f6587160e9a79ec3411d872f4c1394e5782061cd26add4bb05fe197c2354399a4960e62662c0af091d0ade15b8343074d195e2b1855f15f10df61be8657281516662cc8d5a8b73136c2dc4c018aca28aa1ccc20d052a09ca17dc68f05f50e4e1c983988b7338f47fc458b8b1616e25f6c74f0ad22fb42874bf78d3a17146194bb3976618ec5394bf5957a0d2c56741f5a49607d25f6c1a127e12f9e1069197119d2f961818bdf86d60be25eec6bf29112f6e31d8a4e97a74ce413b4bd187fa2f3e54989409763171c7ba45958d720dfc2ca8702975718e429d4ba78c6e4cc25c6c2d117192e3e2b386e8971b33143db4b8b8aca30025c4c1d50c611d1e26b85690e8d2e1e3468546970b034406a85a2930b0d0c4c24b838d3e135c3494b7186e60dd40744b4d818609e25a3d52f171914162b8850509fe13f41f38e3c8a0b15c426c84db1c7a0fe42824b45ab62055a5a1c56b10ce151c05684e2968309cc89e8276967f009c8994b318a4214744d54a7d8d46154c2bb90d294d737ac201929883e7135c0f94a658daa4de24ebc58526ad080e1b0820283e71a7c0f949d58da2422a44bc36b01d1224e210953c8ff70d04a5347e7a5fe4ceca13479389be3cf2094c10f02511dce1b28c628cbb0d54a49857702ca1fec43e445781122b92115d4310de9022634a867504562a842fe808908ae2ad4570865d0e963e8c3b98e5310d51dce31c8a4e8cbb2b741aa87170d2a19d485c8a090c6e18e45e98a7d0686392a22bc22b154217f404484570e2e0d54a2c85b28a2b15b48c544578ada1c5c5c5845723162e1a22bc56d0d3e4b6433a9379126e29aa044c5fd1542022428a865d2abe115c1aa86950ee62f7485c87928ee7146456f465d8a2a2b843b9865d0aca158c7fd8bce8f272f6c96c87af24ee214ca96863702c208944e18bce8ee71a5496c92770ee618dc4ea47738f5e49dc429863702ca271c5e8451597162e145328563138e4eac5c140898bfa2a843538fa510b621643d787a3156a0d54164914110920b9c2ba88532a5a05840b288930a2a022422bc5630abe2f72044c1bf044a07dc25385750d4e19d429d93790c6e44e41e287930bda1f9c22b80890812144a28ac7af2a5a0894429863f17ce137486290d90ee61452449cfa510b61ebca96885302ca058416488590f461a9c1aa82e7228221242538ec3033215d42d28ae11126159c7b248938cea) (ReplayFast.packedGroup 6 0x2ed634e88df23ce30e43318bb497832f2c5154bb5a9760caca3d4a91a3762fc4271832b0a9928ae3609481061a010c30e89cd27821b0c42d87fd219a089c8f383cb0b8a2ed45ff8573152228ac6048c3900a62f040de4c098cca198c5974bc18d82520430e90cd1eb236ec113830d17e247847f886611c520cac5944bb58b8a010c6dd94810e2a2cbc3278f35247e0bfc360830d0c3a3d644e690cd044e4994516ca2d06662ca2515ca2b172318ec4f04a2d8e2a3dbc6114a2b945632b451649cd8c9a1c24aca8b2e80871b04931948107d60ff45c8830d00862ea44e640438d82498c2e2948107d60ff45c880430a2a15a4186861d176a2ddc5cb808f133b283c4ce4bb58d822ed228ac7150a29010ea4083fd07d61714931869d1776010a548cd9925a21b4c63d8c09014e2a425ddc6910d162ea48ce846b01ce035407295191531010e360804329020ff41f5830d0b8a498c5dd8b7717822f0e71e81589783479c360830d0c3a023c5e0846b28c20a8a5e0d1e70d820c347f8866305452eee3608b91176b0c344e64043a902089c8f3830d0e2a2cbc32786631e6a405c7d08e591fae41348258281042a010a5c8d48107d6193438494df1fe12d465c88b50973740fc414447f8aca11fa4e6c3832902089c72c9039139a0d240538af4972719843328ff1215a09ea5c0d0ad1fe12cd66d28fcd206e3e646d381e494372cd41254a0790ca1f2442d87af140e284c99b8a1a96c321943e4885b0f5e2d845cd933717852dde8f38b6a837b10040de4b5d978206cc6104b2f9fe2199ca308f34941f36bc7d0821704363f5c80b86632b25283638c8b8e941732b45ae8355069e13c45bb84c92015278e5068a0b141e1d4628e8cac878b18dc31c89e283f30d548c388590f46216c3d783852572129c3519547059254b4173822503f243141e2863b18250d264e68b230c76494a18fc6d50d4e0b24362926910b6216443287af0f461f241a48bb5063a0c7c17392250ea2452c89c92bf165d0d264e68349165f18ec5dd4a6d94262e045978b9314da0aac31d80a724ea31bc63a8c77042e1e7c6214a31a8d23bba4f2c9e50c7628c2962d4831f314af6a5d8ff1047e039c79a52bb846e182a95bca1925493d4e2048f530c613676842850e9b0f3c6c6c382151b39410e22e80e89e330964a0892be9b8b26fc0b8449fa02e411c821904b1fae396478c828100d2127c6e2527b90521e94a9348bd8c9a1c2435b86471cba22f437f4c058d5a07fca56915c976b1a9c164927a973330145a88b9912122ed295ac21505cd4ace0f0924687130f541c441d1841e53e40e894b8a55f1c2432685c5297651ac8f98dbb047d307e60f83d5181d300e1fd85ea915722ac72e45458b82151247acc0311e94a9e0728172a3931a5c8e44e5d8e12193472e8df887930f2401b4d5b9ab60ee417f52a58c9a437a950c62f0c621744235470382e606740cf87028227044c287529f8cbe18b2909d59900aa12c272ece5d0dfd116601f845897232e4483f8bb49d2f3e2474b470588d654543824f798b7e3de254cc3a50c5d0f2627183c8950f2a1c54c51bb806e11a44b45049a37602843c69049006d1c9e38494dd08d6484c0728726a5134a4c944529b8cd6491a948c5bf247d49862e085f2a3bb498491f4b798ac647725acc6a50d4e2d625b4c6370db5285e5b48a1716f1305e9cb87469533305c31d8a98983b1dbc3928c1c94e318dc31c8a70a51b1a5cab452898f1a2e0a245c8a109154a1619d926d017d49ce2ba863f237149c63468990a4db0cd40ce833aa4cb1024919862c9a57215c0a08d2aa4c300c44445253a99e2c8a5b9c409248a2cce01a926096472c8c1aa834f16e52c8e591834b1665427e997909f20a610bc828509f885610d482c4bc781ce4c5a5cec5c10be2444c2ee44eb9082427c929883109d518262e8860924392da65ce8bc706922da2930c5d1247d497645f824a9a131aac3798d0910fd48be36893e09847064c9178e4f0a25307636886d318390f2623483c8982b565c1394c03980630546114b5d8ac62c9259acb2d0a3a2c965ae8b3506960d3c5924c15879e0f4c60a4c0387a20f4c6014bc5835a06ac5e252598d1a364426d49df8b82491a4e5c9df0366272a92bd0611b7210c482d52478d2e4c9a922c4251ea610240738b88a47f3c5c31641bd97e23c5c0de523d806615a42348888a45f05c4868522b8bfe18ba382c65f0e0948a624186e8a44f1adc32f940ca4473644704521d88c218ca90dc4ab0c6128de1ef8510946b28dc2bb8a34a04717a43114da983420e2a6d1c0d1071536862168fb09b2f43142044d859b0a365a6cdcda31b3610e421d90229b37368421a8d9a9b4736a46d15215852a390a905c5bd0b6a1644a9b51f58b2216344e051e9a3ea25da7fbc3b721753b3e76791e9085a10dc82c4ecfa0a636c421890508f27172c3c94e89916e25dc2168e1b9c363a2400347939fee1e4c01b426d88123d4c7f8426584ca09b476752078b96385a901cd3d042a34fa8fbc0330809289e0ac8f62943b287451394cf145147d6745821716f947be2b29378a3d336cc2148db6a3cf53e445494ba926f15b449b51e59fae052478051e1a9022fc417f4d859b0a362c21c8fe49b0b10ec21a8d8488274314a5d862283c7104c0f151bb8c5e18c4051878ca36f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e49528da31d89010e187801300860d0c3608de11be61c5c15f898f29f230e41888e29290213ec0ab430f861e010c009929713ea27b44f784bb0e2e0afc3a589f314fa14ec4fe4043861e010c18f417f8c9a52ea021c17f0026183c34e8441008514eea40864d1fe23bc4a2e44418d4a4e2434a933524d2216c42e86750a4616e218fc17f061e0c7c187817f002614ec34e86950d92216c430885d0fc216e431e84bb088118f69c4869524ee4b4455b851515e916e69c48aed24ee22b455e8b0304ab15a46ee417f861e09542dc863b02fd1106a4091e7235d095636488610fc214ec187948123ce24041e58255149e295c52884bb08810956307863b15e22a8c0ff8f8704aa39022dcca4f0a46295a29dc013061e183c5028a2f13ea2e444f68523194a14ec4fe89e90a2b0d9c323440d987a27ba187d4a300250b6e65292a3057b1b5450941e5a59e49a20bfcaed0a462b62021cae30a462c3a009c5d50d821714a4080430482004c1fb83ef061a479c061918d02fe0b6c15182bd0706286c7cc8fcd1b4a40dc21d81e485b7030ca4083ef07ee1a745c98876857b1b040218013061a05fca4083ef018646348f385c525ca0fdc1e592630d3a0a8c30592bb0706089416d8793058e1b2442d82bd0f5e1ff4962831d13c50b6e8f386c1061a52041f783f70d3a4f045c986c30dd2120c1878ff082ff520406183e90b8a4b94931869d02fe1adc151860b0466397215ec5c52902010c1518859210e216c3fe801307ee0f2c5928cad16c2282c55342a3868208e4305417f88c626440648237006e138c7648fdd022a0af2023d1a11e9d004e02194810b8a498c34e85d50d8216e4023801323ce187418680c30e4e0e0c12084011eb2433450d82db02fe49948c68b3482ff1aec3c9869300b213740ba817e8027010c06180470b72520439383830482171493185d50d824b8c1f983eb182a08dc18691e70c1e49949e086c5061e3fc41518569172e52446aa801316690a8e2e294810c1e49948f383830baa3cd406a95b11b4e092c59a40478b72520402187270b8a1a743608515008e137406182a308023d6486682db0d261a8435d8213061a1b0c5c986e9061e3fc4856853f24990c3e42c90870c7e198c13d898f1872280450342a38086030c02386c10a2a52042e2926325c60fac2b4953b182a08dc5cb830f23ce105ca4886650545011e36080430a2a520439380471eb243340ba830d1ec23b1a023d48100861714061860b044a4aec2dc872728be1b0428a83830482498c34e85d50d2a4b8c1f5803702120c348f384170d92216c3d78b511052183c932895d0dd213ec81c8fa11fae3b1c82690470496285c53080670376011c25d840d0c7a2c8c4b5871e92bb19843328ff104f611ac06a80b4917b1b9c13d45b99de216e2393d59900b212c228ac241290217542138449061a479c28a45b9808652046ad8239117914567d08fd7209a07946d741d78c9a075c1dc8ff0863f19d46e692a283af19343938ff08087183c2e292630d3a010c0eb89910ad6198437483290689075ea40804307ee1b0430e81d7174a1b040eb948100860c7c1fb91e7061a0f2ca15885b10b21ff484385151f423f5c50782150f3e405a28aca3f0a2a28545018a352555145665689f2863f171434e94b90c9a3fc424188c1068a0c9432341d7938e010e30e86c10086075c18f8bcb17490d263608c011722329450e851d14750c7e0eb80430d8218745d2948118121c54a2e82ff03ae36ec2e28b2f1e2e273430e90cd1eb2089c93286c1061a28b20ebc0430b8a520430e92650d820c34931869507d616e48368a2b27821454362885b03ae38f4a488d551b4e19d44d141d78b7252041fe83eb24c6257402185b920da00c46b3813d14564f042e2948107d614543628859210e18745148a450ad22ddc0eb85750692304418f45b9945252041fe83eb0086479c360830d0c3a1714931869d18122eec4e68a6d16ee00dc2dc8a45187252440918158948b1b045178a1d194a148c5224a6da7820d14a2f841724d22e645174a29a9020fac02185c50c3a4994360830d24c61a5436b85b9145241b451593c10d8a216c5368e3d292235546d389a294db28a4a4083fd07d6498c536895d9752074c1a2895d297529b6a408a2920da28ac9e08b910062359c09e86c510b2421c2b486d907d618742e28b7703ae15d418f8349869243ea18fd481044e479c536831f156128aea4085c50c3a499480f4a29a9020ff41f5822723ce1b04186861d0b8a498c34e8c0917762e4461c94912b62034406a8f351fe219845e194810b8a00c45bb8171068a38a427d8b28939b19343848b2e8b7352041fe83eb0086171430e926523ce1b0418692630d3a105c1a28ba916ee136c2dc869329221a843628859210e145438a861d290230245978da70b6630e431f864d201228a2021c6c10c3a52041e580431b7643344e693c10d86216c3fe8a2b1782304c5488bff0e4a4b445ae4a91861a5204931869d11be159c1a28a9100a62ed2609cc010e4a3ca25e0ca2b0d82520418680431b7618744e693c10d8621943e48859210e43348f38bc1172230848248053187219946094c21a90227349e086c3178221943e48859210e1984609cc13184218ec621ca57184706cc5264c2195921f9c5514c13a7de297a5c8cb9113dd) (ReplayFast.packedGroup 6 0x148c96793c511262b9a0fcc08903f22802101c303040507e657a8013163207e44dd8723126e2c02514c2bf1c7507e61a182bf1be63784a0e8e3b061e08cc6ca838b01a21cd40ab4089940202240fc4a1da69654e2507d4932a720d1c31f87fa8113283c044938927562bb492a8303035a26b2507c0892712461c42d87af057e37cc71d82252756283a044c9371bc2029415f834301120c3c9a1918710b61d8c35193ab15d226b408f92eb030a32245754089a68637cc11282bf230e216c3d780131c760224507caa32a5a2ada044d18710b61a5431b853b19060f5404489650c2e2ab496e8ac10c7e3a0a0fcca01141e07e250ac3431409283e0098a0f142a24de34f8936941f004c5778a0f142b2c3492a8303142706b44da4a0f95f615848c3885b0ec61a8c1a182bf1bc20c3c052896d136a44040c28c891609281e31f867727ed07e60098aef1402004c4fb8aab299e004c0fc82bf1c762afa501c2b1253649a2500c013140628044fe90f505622bd452f8a870d2a1594858911928464d9c58e4a019406281c500918710b620b43688a0f13de11449bc83cb2722446a507d18710b61b448f74a0194a218dc5004a07940e280a506caf107aa2bf2501c0131632004c52c86a30da2280c9c3926894170f542f149278a3a249a503c9cd26863292502c7170dd1280e31d8aee940332944f2c56514a1278e14284c293b7505443d49cd8c7218dc52849a38c7229424cec34727b221221e2c3c513c9257604f80a30a951e4e6528b188e4b158428e83cf0379004e30780128c1718fc8eb4373a4c652045fb844085b7135442140198ada11e2009c0130b8a006493182db29010d26332953a83af17143198eb3297506f634a81bd10b61b0c33493d0837b1ff45cd401983ae00640de94810b8a18747ac92650186520430e918d0d82055c18a8da716622b6a0ebc3730032030c00c81bd0d3a1b04a4085c50e4e18741a483cb17261be446f85510c1651ac11281d70d92216c3d787fd0a522b2c5808af715720594816452989ee32b4103437380262fdca4094e50032030c30e918d02ad0d26a40861d29220c54294899c8033004c392801906ee4aba00cc61d0e4a0dcca4083cb0b8a06f40099265068e1714931869d0d7e006434882d12042542c9e387432975006636086bf12761a4c264801923a60d245ab939f14f100665ff86950d92216c432885d0ffa1f2460e84f117222ecc95f81b300311c96a4085c50c3a36ec93281f5002618f635f94a488030b443db43738c3a24040de872508022574009837306ea52042e29263037a524438a89a329b218f2200d48108021e4a4aec01305a252042008f5912b9268e34e8663181252ec19288de92bb1714931869d1c12014c0ab4725a90210040de87250f270d142e2869d14621c5491f88df28b91c962e2801305a2520420081f50f6d1c1678d8d871aed160e22485ea88830ff41f58c2a877751048a9439d89aa40041048bdc861f0c0c4ed41bd8026498ca4085c5037a0b6e1f58bd0837b06f418780130d82520430e85291eb205661818158837b187400983bb0c1e520486684010b8a004c34e81f50ef60b6c6ee81bc85b75204200830f0b8a004c2b982db0cc628c4316853f26810b6e009877b0b8a520420081f5073a43349078361037b06f402982da873b004c1dd860f2902004c18194910802171434e81f50ef60b6c1ce8ddc85b728c48db82da873b0c3c2b980130b8a1a74168893a861f5204009870500261c642e294810c1e18746dd83bb0b0649940fa830f067e0e744eb84408e0b17141fe926307d62f3a2c1c9010e321714a4092630c3a36ec8668583247e28c40de933300a60e841b4836b0c7b041c07443bb8b8a520434e8de100b24954a0e933d05de0bd41dd45838e32080a16dcc0117220b6a187c69d0e321714506830f14621106a2e923e861f0b44175c3610f6d010e164832280730894a5d4019951a2a22009c04300322a940098038838707fc71340138026070c15f8de11be60c3ca0e41c380860064574934300261b04529863b194a2c046dd94810c3a18f45d240398c1e010c00c8dbb041e004ca408705044e27c457e8ae90f26294a00cc60f00322ab43528aa300862d3c6dd8013290218741e587051542292428e863b0d864b4442d8ab10fd218f424084bb1551006602180130d821a9c39286c510b6218442c88630ffa20f4413844112ba1e8c9a1860f1b76083ca4085c50c3a0f2c866870509ee13c46568b9111b6268c33b867b099a133c0ff93f705d618fc31694bb17e2089401c8053003204f40a083111b0100663d182e729c21d6440f8583139a2944478801903b6070a4e6c63b129a295a220c6a70e4a1b1442d87fd0086004c38b94810c3a0f2c38288db0a3a32b422049a394b618ec57844418796268c31d896b0881268e52a896b8ace16f246dcbdb15b11c9602193430d4e236c4ae86c310b61ff4a4083cb0e492576360861d1749236e02193430c1e36ec10780132902187431e8705044e257465288db13f9257628e8ca515cd236e57a8a5f163a1e4e05381ff1c811c1638b8343057e1c9c6f08df304663b140688be11ec918f62e287170c9a05fc5f0862d057e51a41e388db06ce1c122dcc51d09e114ee93b8ab888832ba46568aea80871874021431f820a09ea187c29d2902)) (q (ReplayFast.packedGroup 6 0x216c41693a50cae135c50693a31ef2250a493c6390e2e2cf48c38861107a216c40787fd0caa292452b8a5b13c2249c2e093f7274618fc529851916ae1ec452a4b57a4e215ac8c3885b0f5e53bc50681610d02214c4b18a4a967b1954543c7191bbd28fe26b8a0d93223f7431f8c2693cb461c42d87af1d0654b431f8d189347271c32a492794b62784aa38a4a8cab175432a47e787a61d4232ac7e71346195476c47e7934619545648aa30d4e07e4362885b0f5e1f9c862822520fe2adc1d481ec8fcf2b2455186a70d8a21943e48859210e21848c481f903b22bc438a87e713de2bd483d82a724a119564d1865527122a8c35381f903b20ac4362885b26f22944493899d8c964b72493c9a30caa4e240fc81d905622a8c35386c510b64de45288859210e218441e82bf124e2f8457a4927857e1c5c576899d0a32249a4cec2bf15e22a8c4f78c972a8e18fc55b899d0ff5249e50e8ae90e962baa32aca0d147e268c0fc865510b6185c4f28ad92686249c5744a0d947e283232ad18715ea19540f64a3f93462a8c35389cd147e2bc486283a90caa089455b8af520821b1251fd335139a218441e89ef14774b7431f8c96941b07e40ec935f16d6280a4f2c93703d9268e2b2863703f20764501475b972a163c96741f98eb6004c0fc8aee91e70b5c5ab4793889a43ca3afc1ff16291d6e0fc808900263bd43af94990eb6004c0fc93870f251ece06184168ebf004c04481f91dea1d7c00981f917161eca3afc013011207e477a875b91e618ec3ad845f002607e452c8b05252a1d7c58c8abf23a20a4a479c75b03f20224009863b1dea07e40098aab14b21a9c06186c510b621943d787c9266e2afc2c3ce3b0b0e009c46f45878b0e5664347802314011ece652929516311d6e044801303f22b422cac0c3068907e647981f90b2a2e6c3ad859503f202244d187b314522b245b084d725260b442b6869f141a4c64a9785cd13c928360d589ac934707e42ca856d0d3e268c06186f88b2b1654479c1f901123b622cad3430b291d7e16885868b2b07e43ad8013141a16541688587147e27ba2c3c4b12b323fcc7978e3b14c2007c0ce81712a6e450c2c38467170d16562ca869515ea28ec42d93350b1e2bc22cac75f11e6165457a475fa52a2a1a2cac6b90b2a1d7a506c1f90eb6022465291870c7221943e487b305a22b245288f2f21f238ea3d9d18710b2421c0fc808915922adc8e88d288a77029c43741f98a761d6c0fc879b86ee24920fcc5650eb614ec16881f90c6e329433483cb0f3649a4352920716391e6e3699391161516262e58b3c8a771e6c5d9853b0b124d0a29dc75b0f362ecc31b808900261a5433483cb07aa0f445ea853b0f661b5493486db0cde1ed4a4c8b990cb25554112831d068e3ba436f874e8f671ecc93486a511262b0229dc6690d2a14ec42d93350c2e28325d9c63703f21594652866907964a647794589a712162488d4b998d4a06cc58747b3a72220120fcc637268632940fc86688f37022400986371566533c2b286d515ae19a493483d507a21a945658bd508422b4a3afc64d17ad1d6e5d9875b17321d7c9a1938922362a8c35386c510b221943e48b9b1f460d3c55b92bf145229423adcb990ebe2ecc3cd8aa30d4e1b1442d88650f921ecc51f8e3b054e198c3ad8390947f29444e68a3e8f671ebc04487b3108a3b62476c52d21351e6e3af8af501121b045d9830d17321d7c3519187194a216c42c8865139a1ebc84387a30f922a8c1a792ab25fe509c47888ed094e0a9c15682a9034a38ec3f18ab707061e6c83f94ab0f163e625ccc75f01122b223afc5650c6e2ecc33483d107aa280c0f08ca50112004c360830d0bfa2eec93a875f0daa185c0e88cdf03fe28345cc8a5a8ebf18dc3af90f514522c025ddc0132a462a945148a9d0daa49a430b8b94976b0894a234bb393de159431b866907960f544f389f124ea1b4c9c889f28eb70d1c3fd46698d2a1d6c3358669250d2e6ea4c8af4973328a456047b395922a8c55b87b315d51d7e34a8ac5259e1d7c3624b93a5a244249274b8d86c22e325c8c6d5248d095634f86d30daa2c2c12a8ac496632cc4a174b77a2ba26824ebc1930812275a4f2cb61194a4e444f28be316d715945784b61a2363292194d26306511c2e3858f5096bb17046024b578ba62daa5a8c4d72479162e38c858a94f71c5c53d4b4f8ba248725a1c4d517d9282636a8a08966b0cac89e4b2f9bde422a15bc0cd056d2c8e0688f3c952303345a144f58b8a13d2546c0fd1add2a261d88c7c94db0afc5e94371a4de0dc24acc32d12b1156e28c855a94c3040c6cf4a4590e218e44b64a3ba4ee2ada518c2391c0246c2517c69f27710226044864d25ba28ba32ace1506864b7432a85b4945f02243bd8089002628bc28a938914620f144f491cf13cd28c65178089271228c428a89cd147628fe0f08a02947729243538a3a8ebf15943af4a3ba4d2280c36a81e1149528d6501926903c21b4c52a4a3181121dec51780890a2a004c6058a5915de2aac55f863b239d28be94a8088945b317c67c821b19ad28ae1129064945308e4acc87272426007c01188af14021a3c6e28ff2940304ec8a1846a83f30f5458040898112004c58c8af5140207e458988111602159431b8a2b14522b12515c6950daa49dc86d926910b6) (q (ReplayFast.packedGroup 6 0x8541024c0997ea2b42602c4492921300633086e88b9b34bc2e64a9d953a27b25c3cb872579277661481ad13b91806283860097ff3fcc347813a97e31134191822505fd2ed633c8bb513892fb642d8859101e421c2984be38b8617aa5f0c49708de42325eecdd91d892f6e02080f500f92f5e0a792b1029239ca5eacd5f029a054469c4bd3828e3c3c7898e031ab23c325e8cdb3085e36da5e1c43b086608648144bc185563c625ddcecd1a8a053c0a18d5684eb53e489882749767007c8fb431fa3e20c7c04844db89b614025d5cd2729d64392143c34703dd06fe0df828716a52e9e8c88e211d1d2e6e70d8e91085622da5ccd24b289a0cd22e4c5c903ce17aa5c9c57721da48ea4f2d0af13c92cf68bc8b3c971747cc54c4b878c4e18a46b94b79853611e25b5c4290bed2d862e2893a96b317144c841c5838a07d25abc5cb212a48aa4acc1c512b12cf6aa6815e96731a5c5d340d7a802036c06c80d70146027c4cf90a30dbe1b8490c8d2f1ff92a760f08a4e8b9f19646de429b89aa173c14d4a7993e6078452a42bd8da20af2275c69707a613aa530c0071f12093c75c4a3ba7fa268251ac2091bed119607483a526662e2220dc46507c6106a50ac3d315d1266634b856107111eae4cc84030a0119ce36892468ce30b4479745e18ba23dd2275c4eb0ce219cc3d585e0941f3eac7d684311b9527969208c1484772a641d2823b208618b24d1c563135d1f3622e8b888b9b0b442e6406b8f9a01aa4cbc98f092525866e8857108f125668cb8a390ccd253e88f900291f30e9496e48ebaaae18cc32d94508ca31a2434686509157014c2024395872a003243cc46311f11186230803690eb11841f085d127cd1f2e6f788ea8eb71c2c6b847479dd618bc11e80368a4f4604290852715f11c2e01a92e88cab07b40444651915652e231ac4630e8d12c631c92b2870305946e343718e2e0d0c328426f909249cc43c426982ca3ee212ac45d0c6106a61a082391c7612c45a7809d01622ea46318bc714c104d632a8135035249bc3848255068208e45188ebd06f6117495b425584aa06a409a82638e12193432390c91eda0e020d4c13504aa17544d18263259e1b1442c8865210e06a443a823906821f2413481b3159a283c54f426984d22b3a0d4d2cf0d8a216c3d781a903662c0c50b8aa916722af2134caa925fe509c31f82a716d5098e4d18655026a08be231856b28da13744cb92171fba067c24780af1a820e947ce41a983522b5a0f2c7150c964314333802704c610620b4c89d0e2a15bc231865121aa123c02c80af04de09a433389c312d205a41d241358caa095436085d5026a1c240f28e4b068a4c7c38489610e5e256490341e58e16079430b822f0d922d64362422f90ca1f2412a8655026a27fc32681e50c2e08bc38486670c6a2932117cb9506e107963858655026a27fc36085d503f6079453c86c910b61ff452987e714a9079660d86c10c7207945d2822e8e174a5409a43718c721b148ec885b26f228d436989f283cb18e436291d910b64de433486d307a62bda09ac655259e268c0f2875b14be15c4362885b105a175431c870b06e251b426b8dd102691d6e32a81e504aa4b3c4d186c510b6310c3688571105a18e49bc93a528da135c1b890d529de28341fc816d0f190796967865503ca1d6c86a83cb14be18e458085630cd1079612a89a303ca310a3b9c57523710796368863903c91c2e362885b23b61c2a3adcb790d8a216c52f870ba6f2175e3698b0a83cb195c0f242558bae1a7c12a86550ae2285233ec56b28da2462328c56b08c621dc34186810a8e3b244c8819f198a0e922ebc5d704a90d9e1b38a308baf0d0c32a85d70e2e385415f8bef22fa4b3c5588b010b262c4c28c86c510b61ff43288ac5047224646e98b4f0e7e2c2c0588cad0ee60f2c327845d091519463d7869724ee0b2433e8b0b10ee1a0c34094ef0192058411283228b272fbc70a83430ade1be496e86850d0219441b2941d1b524d9222dd3a50f950dc62b884d708c6250c44483cb00624a442ed42bb8d82175431142558caa164c15d82550d6e0dc212ac5d716264b3c52f82550abe18e493442bb8caa4e8c08e85d70eb60aec52f863904aa4e8c93491db08b6250c32583cb27522c722c9c5d70b262cf432b851516262c0428c86c910b61c2c52f86d726f11c2e58985191725164e2eb89a3023a195c2c986a70e1620163268a7b11711c2e5898ac514be2c0428c8baa8b2729248738a9d155218e436a90da85774d942b7864d17c21c2c2c98a7b057603a23e5c697100a20a22c5c7cb2421116e2c5889d0ade29ec7938a9708b62702298d5390c1614c248cc46302762464346894e86cb08e479791430e7e0d92493d11d09d1175e2eb864b25ba175c2e586550c96264430b8b3d230e216c3fe86d1274a4de45278a4914aa1f9c4f28a532746292a2ebc717167a19548c3885b0da21a5c49383431c962d5c2eb8c1b1051175e4938b3d0caa1c5c1a18b571c960afc8c38859210e218441e8b61170e28ec50e85d715f128ee8778a3b16c9175e8c3885b0ffa0afc38b8859210e218441e8a1d195a2c3c4fa85d719852e1e2ea8b0713e61704aa393f7157618fc11c8b6ba2522d025b0caa9143a2a9a5abc8770d061a045064927967a461c42d86d10caa1a5c4938829230e) (ReplayFast.packedGroup 6 0x40471b81811d5a0344062817b0a5a1dc605f8f428a5f040471b8fd508ee438c5404459aa2e3f4a062c0d10302226c64140119faa3f6400885a91fad00467ec80c51fa2004471b809500d23f542618a8d08b23f5424d84c30a5e36040828fc504fe3f0466f87f322c218a4a618fd28a5f063c7ea849b098603ac06a84c50fe6206425f846d08e211dc7e98fcf0ee23cd2262c03b098645ac67844599fb601a42618fd508b221ec3f987ef098a205c3218136898b130c8b0898888b302547ea84c3151900460628fd11fb200447e981011b023f547ec84c508b23f3a262cbe10fe21f946fd44599fa60ecc0c781031f8a01a47ea849b098603ac22c8fc11a763e0a22cc0591fa6040c0808fd5098a11641338f5c88b3360461c84591efd13161d98fd50936130c45840119faa126c26180eb098a01a47ea849b09861fcc3f791611422415c00840c59fb231ec2978fd3018a38dc508c103142103167ec8c7b0a5e3f4c0628d81020a28467e2828504fe31cc7ed40c58a5e3f4c0628fd50936130c0758c990e621cec40b87f91421326601d84c319e114be7ea849b098632643f987f122d61f942978fc50206041471b8d81007633c63aa8fd68a5f3f54141828504fe3f347ed8fc1198a114c296852f01c23d0a64cc4c31faa03ac25f84711c6e040c64c8fc498f73f547ec849b18f638dc0808cdf1b023f5426180eb23ca018c3f987ef22d60044001807c99bf130c7ea80eb098933160608fce89873f547eb843b086a10bc6c08fcf1fa2041408080c11f8a38dc7ed85af050a130c63dcfd9031e31ec644c0651e01130e7ea8fd7087636040828fc5085e3f4421a8fcf01823f6c142849d0b5e040471b809501d6034478080650316130c0c0847119073ab463ec92b1fa531ee7ea849b012a03ac26180cb08da11c4296909b1fa531de21c84331f9e31d60608fd0925705ec7a1810f125531ce3148fc098df05ec7a14c6383023ab2614c7ef1f01256e4ad8ada808f05040234c1b82c245225e8c16d23752e662a98cf096df17142b5846309ba0ca48ee460b8aee4bd4305922e94c343c4a494a458da24e024eec61b03f51ab635686a916dd080e596925704062f424b8c5e907fd1efe10c80608c57198c13d4541807a3e4a254c54329b9119e346868f02310ebe695835f94c23a5a175c0212a41080e21d843320b1065e9a08971047a0b44773957506c20cfc1c687170ef608ec0f682eb089a18a41d784671e4e27040b5820306be022472593651836065cac18b7d230e21749c18a7913b9065e09581ed0952065c74e8fb7148a3292254ccd91d521ba40c084871c690d7e38b83af12e24d0419f836105d618a410182d10ef6119c3159575047607b411e90f7071a56141af8197128204ac0b18ea886bf1c5c66786e90a7e0d7c20c854086bf514484d9020832f0c5c16e835f032d119e773833f1c9e3c0c4e091c286bf0a44253835f0dde515a0cbc291062e0b7477f819706ba1efc3e08467093a3efa233c29105a219142f68b990f6d0ebe175934101ca12a42558467075d15067d48fa70b5a2c42175c33f12e208f41688e1117320baa11dc71706c20cfc2e2823b0c5a198c1d3423b92e218a4aba8717067e38a49a0853f14f608f41688ee706c208ec0cf8717067e38a49a0853f2aea0f1c4b88629047a0b44773836104760394235861d0906183ca40826d0cce0d842a0888d204108ee2e282d1210a08ec9408b9904952df68848b1894ef219c8558b8492ef068453b42a38b8a08e4a4082a301921c9a423c6ab05ce510c42340f381e607ba286c3551a010d9619f8239057e37cc6e98b41223e1c2c02b81cb05ae07244b4914306ca4882256d1352a9e10ec2178d76892b449476b43378d8a461c19b43db8d161a4430e860f08121442149cadd15ce2b1c1498ab4866f1a945fd424b802e028c1e3846b0b8a039c06a80e515320cdc614824b23e50ebe84290208497318c93340178c3618743078409014630ac00b85e90bce092c885934908d603540728495095a480454c91a900b62ca42ea8311027a3a2470d8b7d174e22dc4bb80f9075e36d41ed85ef08ee38940bc8e928497186c0798241002e17a4323861d0c1e10240f7824b24024ce4621850d09f3198c13094ba849707bc12080170bd2191c30e860f08120b041259031206e40cc27c8d471b2a3942125c0c301a6034406a846b0066291ca2882c1049622fc6ca82770c52470c85f8512948f0d0411c8e308a1b497427cd0311f9a40cc6d2901300820a04216821929cd03cea0e830c802f191c30d861d0c1e102400994811e6a0354256822d1d8a0cdc3938de1061a2cb4523903b1f9a40cc6d28e51258a03cc2188016866f520430d861d1e6a035411681d7002630ac19b8b871b760ee4a8a8c6f09f21432637cf3501aa3b1426a8ff923d23c745d34337a902187479a95151856183c2048c63265a0cda631c0d501ce1b8419f933e98571874307840918565204a8a85129857179c6148c2b006605c40ba80d12672310e1a08f490472198c13b4c2b88d628049534c29a2163bb49be846a984f07a40f380369843159c2a1919e983b1a4c85781151d31020607a8080948f3e7c6d68fd5208a413c10b8a469823187460885eb18271e7c3334c11a142199a605c60f0c3a1022102c281042a4b220ddc1bb18e6)))) (q (q (ReplayFast.packedGroup 6 0x26780801100d600247ea80fd1f9e05bc00a810f1e8616940cd401580123f3c7eb84351fa90046004806b002a3d0c0088d81009e4a64097401180e205740084015802a16d40354015813e019400a8fd100123f3c00184af033e4ab405f80e91fa614b413e809b03163f5424b80fd280500ee0208754802b3c0420580091f9e01ac06285130b0a164405f8f4303063f52004cfd500123f447eb80c5093210bc01d87ef1e02062c00a403b80123f443bb8fd680133f5c03585a5018a04240048d81088a53942738f011faa16d4066852b100e45042c2914d017e031a004cfd5001238dc01d81091fae01ac2d280c501da11b42388fd321363e4c24d85851fb103b60628fd7087637d439d87f901da01ac2d284bf0936125c7ec8fd3255a31ba004cfd7018a000c39a848508da3f547e984970322360407c843b05061fcc3f8916b0fca002403e419180ba000c222808c821303140018109021e3c047a18191048a38dc22191690eb21fe414195b11b010a0e7ea80030e6a3f5c03585a501f210ec0a24245821e31ba0e9c43b1fa905162368485095212fa09cd09b0a1504de23684731b2a38da035cfd51fae16bc035412988863f42035c1371f9e3f5c7ea8145084e031403584451fa23c0424c818b002a1fbc3bb4015a2764534208801522d101ae7ea81371f9e01747eb8145084e36040948e3702ba01aa094c0fd00061cd423684851fa6125c25f87f30fe245ac3f287550013002422a406b80d604a463741379fae3f540a2842703a63f64780818f01fa126c2d480c5050604dc2bf852d02723d0c91287590ff2091209cc0c5021e05bc0b884bf033a1fcc7358fcd22b20d6409c428381fa206c3fa824582de12fa0e9cf011faa3f5c2d780fd028a109c0b781d31e86043c0cf92ad08a605c20e9cfd502de05147eb85af01fa109c0cdc0c5244a1d643fc84c6830741bc17b416f800611b423b87351c6d0516035928b174a3f5a098d5b102b901ae7ea8fd700d6033456f8fd50b5e3f5a066c003086a10ec7e78d8100ba0232035c0cd1fa237442138fd71faa139c06280030e6a38dc0358fcf08923604904880b0b5e14aa035c2f7008a11dc03540cd9ba2109c7ea84e7018a000c22384431b023f3c9c880412ace426c39a87331fa634d43e783b107b1031e9128f42810349f43ad4011824e01540984003818e38dc0808145018e38dc0808d8102063f140018fd91faa130c0668fc10022099c61c808106361cea066c063013209fc5464011818e38dc0808d8100c6040c7e280031fb2063c7ea85ad09360044347868b0d2203ac0698cdd03a608fc8d3832d1e863f3404b838f2a11031e0c08ead018e03440bd8770818f031c7a180cd026305ec71b40cd800600440638f551e8605e475681111975031e7ea80031fb2126c00880d1022a44840b78fcd0666066c7e080c71c6e04040818d811f8a37fc2d6838f0ed605144a940c7802244847e6811501a205bc1998fc100063f640cd8fd5093603ac0638fc5020a360403184c51a3d031e008811501a205bc1998fc1013244847e6828900063f640cd8fd501d60a9c12280cd1b0216b4063838f030206dc756813d009e487a066cfd500063f6424d80110d1e1a2c34884c301d633740388063007646547a0873d18723f4c23b8c1d1f9d031e0018fd91faa130c4ed400380223f540018fcf018a031c6c095670e621cec8a687f91fae3c049128f43022a16bc5f092ad1fa5031e06280031f9e130c7ea810502023f1471b809508ee3f5c78085af00ca062c0c08b3b1d5a3f6c02780c70e82456440492250a563d0c27392d2818f00443458fd519ba060c0bd82451e863f0459a8130818b11647eb40039faa000c24e849918ea3f6a001cfd70006031c6c081510189031e008868b0d22130c7ea80cd020a014c7e285af0a220edc2228ba91526512c88885ed0dd61bf43248fda818b000c6c08f011faa03143ac87f91f0103160c5801109863f540758e2310d2489416e80051e8638641c680c480073f340638d81020a0e847eb80c71b0204147e2838f050606340018e3709863f542d7834d08b3051c780434d812a274c4a38e81113d031e0c680031c6e02542618fd501d6018c01d8fd7018a1d54398914d0fc60d349168f008007130c7ea80eb0202040c6c08fc5071e06347eb80c5000614ba062c5af02a245b43aa40119faa00440628cdd093a126424b8fdb1fa23f4c283850912f903167eb80c51b0205447ea85af1f2603146c08fd508b23f6c0638fd112923c02063c0c71989116600280031fae03146c084591c6e05440818fc5050a221c780452f80c6348461440c79fae03146c084591c6e05447ea85af02063f1400884c317b61cdc39d876b0ff2451c7ed8cdf018e254c1c6838f1f9a1bf47e3942c8953125c7e94459818a360401d8fd70022130c7ea85af0eaa1cec3fc817b1e8612a47e7852f08da11c422c452f89863f5407580d1030212fc756849718f912a60628d811fae00ec26187550e761fe47ea85af002203445f08181190503167eb801109863f5407580d1020238dc2d780c51f9e11dc0c0817b1d5a3d0c49580bf08a73f4c29684970b16114a062c0c51fa2004406a8cdd076e111430040c5820238dc7eb80111faa14bc7e780c508da11c47e983b9095231ba062cfd51fae004454087f10fca) (q (ReplayFast.packedGroup 6 0x550c3198ff1047a492c33192230f6e2dc4083805300a217aa0ebd46129b1074e2e281d30bd6075ca5d91fb2385075e30e861b0c1e075c4eb8bf702ea074c94c85c522a617ac34e8663056e09b45b9909b07824f94061863323560bdc4eb92951f8615d41498ae51d222e9c21a8e1a85273a445d38e1b086a0a4a17bc715074e0bbc92a42b78b8a074c32781d717ee1afc34e82b72a860f6c34942b78b8a17ac9319445287e309a0ebc5c503a617ac30781c525324a5430d861d0d3a075c2ca830d0706237c00b86331fe251148fd91ab0c7e090469a8af3056e127c50d909f070a2f6215bc60f0d3a09b4ad091ed0b69075e38a896b0b8a1c54a3591410b8a074c2f587150c1e071494a92630716005c7f894450c9e0adc1d241d38e2a44b42e287150bd2074ca3581d70026183c30e9265252a186c931869d1b762e1c061918d0b6a16442c6951514323fc413d80591e560e2c0798b2d061a0bdc6d241d38d3a159c2c288df201e16520b6cca50e2a15441a585b6826707640fc40ad87ee0fb4311401ba1aa074c387866100360fec1f88e630c45006e05681d300361c542b5870928da1b8423190b7152e035490c816d063604cc01b431b83a61c2438a856b0dc2006c36e8463216e2a5c06a921902da137406986610e1e00d46f183b707c20ef43118f2d0b9a4dca056c56b03a61c54384946d0dc2118c05691b9216e08f454883a483a70ca40e942f79152198c0018f8f13f50b8e0d98a7283a7074c0564299aa46279a144ca3b13690a0eac181b3181102b62b5846324be270c2fd86030c6618c45e8816b0d1a0e942a380ad14ed091637286850675074e231856b03a61ba4195921683a7074c4334231819e335a0e9c6831d9205b400d856b0d36028454b80ad1c2208f41188036803715ac1a081d308c642dc12286e9004e0a0c13d8273015e006c333428388c615ac1a082450dd238a40e9828304ce219a141c0270d0a0d048d18277200e02bc3a1866684fb141451a42458e2a1c2433e4231a126188a0e9c56b12ba24620cdc5cb1a31064608f8aa483070c44097416fa0d6004a0adc18102f22fc423e41458b8a04ec0f381e92b3611a401b413989962fb200cc69f253237ac26a8dd107ce162400c413780aa4c42094d2a50cc604a44d281370c2a43944db899b175607fc0018397061504de09489a5137204d44da860f133644c418889b7025f07fc00141298cc60a9c3848d310252459477489b3137226a41a3896f0a46149c6e889aa825334c44d982a71132198c30d916521ca157c4da89a9068e0ddc1bf89a707221b543e29379134237bc50c41098e9e26ba076c57b1a9103361a3834f0696269433889a6818f45744cd40c58c3626d205fc6a5181a17ca04fd543027101ae2b79304809f160418f404986960e1201ec43b1f2900ee2b781f8802b358c79982191e6d002635286ac8007000c05f8e37002a3f3c004846d1d89002601e8fd501fa013c7e9803b0942063c04d80091d5a031493c8f00807b02fc71b80151f9e00f402480c11fb60a141458fc51b9e3f02024cfd51fa201242178fd68093013c7e983b322c2056c7ea403d80763f542d680fd009e3f4c3f990a6802b00f405f8e3700763f542d6804f1fa6031400a91c0807b00ec7ea85ad01fa013c7e984a100123ab4213803d1f9e01241d8846f097e1fcc3e894bd1fad00f60948427017e38dc01d8fd50b5a03f40278fd300060ecc0358fcf02b6458401e406b809e3f4c1d9803b1faa16b407e84a108de12fc3f9916102b500f63f9812e8077013c7e9803b092e3f5201dc03b1fb63f5c01e8c771b0204dc063403d80763f6c0768fcd031a3f5c7ec804f1fa6026c0048ead000601ac6c0803d01ea0424144809f003501ae01d8fdb01da3f347ec80091d5a000c0668c89028a0a24035801a828b3f6401d8fdb096603b47e6818d009e3f4c04d80091d5a000c86187a1017e38dc04e804d02f202cc7a18241033e03a414c8fc5071e0aca084c063021100ee0638fd70076074c0b78d80807703b47e68291031a3f5c0278fd301360024756803b1b02018c01e80f5021344543aa403b80763f3c0768fcd05223f5c00481091fa201a47ea804f1fa6026c00180fd0b5e54a43fc812f828a3b12084c445144d00ee644804f1fa6026c7eb80ed1f9a0634148803b1b020024756812f021204de213898e825f3f5c0768fcd019a013c7e9809b031a0a4401d8d810762002475684ef0092458c3e8813707b100ee031843901ea445401d40ed9fae002475680c51faa16bc07685411b0103b605f8e371fae3f542d780fd1fb2013c7e980091d5a05bc0c18fd1025e3f3c23780ed032104be224812e832311bca5f412f817e04ba0c1c003013a1d0c7ed81a1009e3f4c25780e904fa0a5c7e291470fee2a2440e8fcf0c8a0edc222879082df00242138a26825f263c71b4109830238da063c0bf1c6d013e0048ead009e02fc71b80a30006031c7ec84ab0a86067c07492ad02e600c400f811501663cbc11883410e860a5c4678b4081db1f443f98a80818f02fc71b8fd5018e3f5c2d4849b00123ab46ca846d090a3f3c21a80cd097e1fcc8ac878f1e01033607e8fd4818f3f5c0048ead1b0200f40628c411fa902fe0048c62813f0024756806b833e013e0bc8f42802b559c1718be08023026c24b846f2139) (ReplayFast.packedGroup 6 0x2b7c0ec8b0f0d4a08ec55481ff0d8a21848c4806d80da087a0b6c60f161a04d43078b0d14ae27d4ac1816d0c72552c3978acf068e3df45e0416d8c1e560c4fa8a57161a18e43608b13230e216c3ca90c502da0894a038ace837b2e940de42b78796295c58986d10d2a171415b8aed002607640d142b787962c4c35186c107de0fdc5d28b6f1f6a51f20d1c1950f26068a0c9c6591dd5060e34a94cf237e49dc5768b03147e195a0adc6c10026187472d8ba481db1dec3608b0f02b617040c18abd0daa1a9434a890511fe240c58993c510b621843fe883d032618e452b871706860dc47258b0315f2132c3f383cd07ae213c16682cf0e3a4b743ea863f286603b42f841938d82056c1e58183157a1a548df92771606250c32b418395da18dc588877b299e2c4a0b6cb112a962c4c8c3885b161a0bdc0b68e11030607b4044846308b5060e58882f7157a241430b818316060dc43a58aed15f22e9465a41838d2a46fa0b6c9050c7218dc52b8aed0e2e1dec30b834306e22c4c56f8e4b1606461c57c872b0fcd056e5888695120a17b435285c102b61b5c31c86370d8a295c576885b0e2e0d0c1b8882d0ffa392c58185df15f251f429381d909960c0c6f9884f0d7e492c16382fc82b725945884137822e2af2099c5c5288a0f1c23580e701aa03945c54129828a0a8a084cf632922124a066c31523bd031e7ff8012807300e409480c5935a03144da8039018e26e430a8621136e0ccc4d540c5935a00e400b860f136626dc2ae861b0c3a26e44d580130d4a0cac25d90d30aea033449790690189033600b8596818b266c0c189a4807326ec01c89af019a04244da801713660c7c18d89ab018a26e435186c30b8a04e44d8819316b103160628109935e0c7c4d5831b02120f4c06389b90d3615bc7fd89b1133632b440086f91062030c22889a0819b00e44dd89ad026e186c09980cd136d04de01c89af135a158497889bb0da222644dc80c7136a005c00989b30a4e0c7c4d583cf097622ec4d0908314fa216c4d887af0fd21ff40a284f709e2269c33d815a807304dc4d6831f007104de4dd835913720c7c09b403988da00e44d980170ada26d40638a23137100e64dd831b135611b40b689b50072186c4dc4039935611b40b689b50d2a1b04351801303b23eec236816d136a1b444a682b70aee26844d88195032600e209bc0c7136a26ac195801713661a8c34e83f70ae21b0c09b860f2916265c42c89b1210e54e40d9863f135222fc1cf8f26856f06cc4a689a90aee1d2c4d841938c7e26e419580c7136a005c4d986d10d2a137432589b721fa21244c9885b068e15d47ee89ad187a06cc4d0941d1351042606389b9056e26cc18d831f13561b4408485510ad615c44d889af0aee0f4c29493f513361ffc400816102ca113441889a717fe2dda084c5c1018e26e4387869b0dd2030c4d08639032629fc34c83cb02110c6e18f89ab065626e430d89b5069a149418d83598ae215221a6c9c7063e26ac19589b90c2a26dc30d89ad019a15b4511432b818e148c4da801713650c7e31089b9018e462a18dc9b302db26b42ae85d50da20c7c099c9b5018e18544dc40cd936a031c4dc8621135626bc2b090c0818f1b0406680c713760a4c36080cd018e26ec4d086390baa04a419582891405033609980cd1de226ea099c9b10da603344dd8129135a155c4ba86371442563c93440cd8d820d344d48133019a269c95c831b0aea26c42bb89b326ca05b431b89ac86370d3436089a9019a0c6c95c863f0aea46e459089ac869b04d43bd89bb25ba18fc19cc385066b0d1ca0e41379246135c457813729dd0cce31b8929105e1a5c4568ef113610cae4d6855d0aae21144d943298ade3d5a18fcc8d136d031e4dc831f1352461c42d882d13420ca406389b6865326842ea8135230e216c0cb89a714ca172c35e8329135a155c2b089af03e60222194c9a3147e0ca218fc38d1372461c42c90870d46268431c89a90da249a418f89a71a5205b42d389b2826726e44d480cd065626b431b83a9136e04cc9af432b8682226448c8385257226c431f85771e7e26cc3408418863f461c42d86d113424de418f89ad00360ca62ac89b0863f47bc4d0431b937226a4066838485ef065c09a42b78c2a26da149c77b0269074e64b911320e9064e2af855913662f2c4d8416b8dce0cd419c82d92a6d02d62e385ea802f271c00b40838aca18ec3b74017802e518c0418c2128f5020e00b829303a6171438a80832286163430791671202092ca3085b318560e5c08c91531651020e2e2846b1e6a0f1c27c85ea802f074c2e2871529b2020c00b816b08d6008c1e380b5188505ae2e292630d3a237ca3d816b06562a6200bc7150c1e020c2e294d90526074c30d929522ce25ac00b846b1e6a50b401983c70bd64a6492a900318860c446ca815681073fc4931808322820e92041cf4701a21a740e985c502762404149861b082e1be4041830d0232454ca9b8b288233007c0198eed2679020e34e92630b8a4a5430d81d305261c54a6c81930c6608f409d8901020e0adc07580d10b4a496c5d680e1065a2c9c1888153010604642da80370a120eb445b8ba71d22126421787d2856f0344344869109be448c68683b517590a4e34e81d30b8a498c38a819705a21afc34993e512762804307890103ae))) (q (ReplayFast.packedGroup 6 0x86474a42df97ae354a0f1c1e305bd116e91a8dac88b32f4c78a813f1d810bb6176901a85c70b8c57c4455980a24cc80a44539cbe39bc21c8d3681e33a3407f80f11a6d1126018802b0a0a2eca13ec09d197609f439a441b8ade1522208c2c7128110062b6854887ef154c2bb93de87df047c4f843ed87a228521f0cd5500710f6e092812316a22a4c9444129a4c604a21ecc1410e350f5e9378804872b04546c74275a0d209d206dc0db07290f3626c841a8783172c2f040d7860e035a1b8ce1506e10ce62b28338876b18ec23f43b38036255a088c1112005003632d800c87131a5c1c443b1854a3db21d6c4df146d0dfe0a9926a869b4a645a143398c761202199c6df16f10cae1a58bb4863f0b440a2875686371a9c1a78728840b00fc4518204860b0b5c5a042e7a23e05c2167d43916cd0aa62f491451bc106f60e68d851b3610243df40ed81be032c0df8b1101da04f44fa81ef155204d41888b0d0c1e2c3c0ff81bc83df032c06f94d5037e2c4406f80cb0ef60ce458940ed936606fc58880ed055204d416740ed837e2c4406f80cb03de18740768b0c83df26cc17380cb01be507406581bf16220aa409a8b0d011217a406f8b0f13ea2aa40ff81ef15be0afc1a1830504ee263c6c24305868e2aa406f822504722af48c98e551a010aa615480de85cf037c06587170686392c0df8ba516222c3c35289f5060a2aa4361886110b220f43d1941d03fe0d1c173867919850c1606f89b30553032c119c30324a903b61a18135171a03b20dfc0cb0636185431080df01960d0c09e90f703de013c0df41efa0d241f46f941bf81be032c30a862115be27d403c90f7161e2aa40ff81bf0c360c14589869b0e2e0d0c4828d830dd20d541b28abc837f349c6c681471aa106f60f78d27000504de5b886708197032c58780df120a04dc32590c504664aa486f82c10b3d04de0658b0f026e185458885cb0c96264458190c5044a037c1d48abd162616848c3885b02ca1ebc190413781962c3c16780df01962c3c0de8b1315da0ea455e86d5218a089434b8637026e2aa40df952c826f2bb431b80df01962c3c0de8b13026e4e9c30a910e826f032c58786bd15da18dc34b80df026e06f458983a9157a1b5486282250b962b3c5c182c7288e06fe3da93890db506f632583a90e125654510413795da032c587865715f2183c586863707aa185430b81bd1621032e2f68acf01be090447f830516261aa409b8b11278a216c42c88650f5e421c3d187c901962aa497f92ab0c7e19041548abd233241fca55818f01f606fa154c0df1e9204d458640cb8bda04dc1828b11278a21943e48859210e216c3d78b13159e037c154838521f60e4431f86410c860a9c07d831f0472032a18fc0df225252ec7908b4081972af40c788ff120608941908165019504de09b870f159e267c9a842a981be0d1c33885a0826f0c7c57c8acf060a2c4c554834f0c422b7c06f86d10bda23fc481861b161a27d42e083d303fe2664576832b157a04dc8c988910ea60aa415688470312059432080ca865706a411c81d90e164dbc83485df1ea620d47f187871cee3f9a18fc62115be0c1458986d101be186c58680c30a9212942a88c8d15d90c1606f8905056f37bc384864d21924ada12cc2c70d25087699a86b910ca1f240c141d386fe28620c1cdf921f24a9209bc137159d037e15b8b0f02da2c4452b861b0c422c3456f95830c72037c0e986330c5a0a7c31f864d1626060c3548b9d081643dc19541d382da2c4430d8b0d056e2c3c52b89f522ba20d43c395830c422b7c2e881d3251e00e403c821f03fe43dc55441d381be05b4588861b161a0adc5878a5713ea457441a87990f0e18e40f695830c422b7c56782ab04b2087411182251ea60c7c31840df82da2c4430d8b0d056e2c3c52b89f522ba20d43c381ed2b06188456f8409060a2b3c19581d305561894554821d0446037c03c830713650c1615b816d1622188430d89f515be2c345878a57060a0ccc8934305869a0a9c15b816d162218842048a570c3607b4ac189f5161e07dc0ff8aa9060a4a3c06f8c3923e218a43908e2a869b05b4588861b161a0adc5878a5713ea457441a87872b06188456f8223066701e418d432b82da2c4430d8b0d056e2c3c52b89f522ba20d43cc87870c7207b4ac1862115be2b3c1558259043a088c112862f063f198c5e18f9686374a3c4d942cf8c1e2c3215bc16d0c2a2c420e9ca5713ea0aac2ea8a5713ea560c7c6915c83072aa42ea85ed14ae27d4ac181ed04222d740e981ff08523e120b6c183059e2c3409a8a570c7205b458786a50f362af436a82b6859f060c4828805030605b436082cf161e05fc3cd907d155227d4186812e859f060c0b68b0f0d4a295c55e83450daa0b3457693890c7649a2166c64d02fe4ebc7f88483254a47eca40418396261b440b68b0f0d4a295c0c18b0d0c720ade4b292690796195c9c493a50036250a0c1c16d14ae0adc0c18acf16262c3c35285c5290207644fa81c505561b143c2886503fe1f2455492bf068e10042d04183856e1a7458986d102da2c3c352869514ae24142e2948113ea3bb488582cd157a5114aa3844d15521b1442d885d101e060c04186d915da435458181650a6e3c2c2648af90d7e35c46c442cd856e171430e816d2902442c13681c513ea) (q (ReplayFast.packedGroup 6 0x2864597830d03e24f2400181f924262cb45e482ce81e300ac80a8dd12722028430e80c323463ddc16d93e7083a03c4314827706be3b0a078c02b11421d3a051c02b202a37449c880a10c3a030c8d18f7705b64f9c3a786df057e2d043148666814300d4050402b8c42028c27d802b001e42d2050c5d30141028e1f183f301861a7c37491a3172e1984894402b81861a7c502941d07c60fcc26a8cc71ba2030c2b484fb014600b401540a38186028c60a823701c200dc0ab93bf0889028e0f881cb014308dc1b6406180ba0182040ca0f1b9610dc6d04061873a049a015c1f1238d003e01582d305aa0bc400780a3006e0efca9e400f80561a3c16982d505e2135431980a1006e003c1db8b5a801f0bc401582d305aa1a3c31980a1006e0894316863f001e0d3416882c70d7e0b7426a869f253250fc9f38423073204f4a9983db066615d4813899f04fa0984133808117ce116417c93f1060651d40c383371b0a366c14080f102262bcc12681bd0efa0182089d4330226216c9e2433795ca0cdca19811310b5020635f808084fb0e64015868f0c66028417882d305aa00dc35f800f05a20f6ca9992990c5a030c3268b8504fa18aa1ccc02b05aa003c1788126869b0d2431980a1006e1414104434981461182178c00f00ba0154a6d800f0056017402d868f00aa0d24061827b069a1d3c36f910505e20bbc31e909b09410d36007805b03f201540928deb1bc211d21a4c0c3069209ea007c02b05aa0b4c168868f0d7e030c1a683990b3622bca9d9385001e4c721ccd53d00560d3434784d50746426c80a83f51c2249921b6c62f20ce18ca1a6c02b05a60b54061834d238e00dc7b9802b05a6030c1a691c709b50d36015868f1b2200ac16982d5069a11040f8434d80560b4c26d41138f5e2b148408b0a805700ac4a085c50ba61afc06184d50d3e40541e0847f07ea07c48e388c480571afc4a085d30ba200ac2e280c309aa1a7c04091c71c7a23146f581ef019b06b401c402b928217142e992070d7e030c1ce802b019a1afc1b6834c805725042e2802a819b0c04a9f8398805700cc015803109aa044c23f88430e921884066411385aa00cc00f802b0062135434f86bf29a61eac9218112888b1114a6940cd85aa00c435f80cd2b810e7623f839c88eb2f144e5439d88ea1384019801f005612547f494fd0d3e15c42c4839c892b1a7423a801f0d7e170ca8f447f8d7e110ca694475806200ac0198e3d0d7e534c2218bf717650b36166847508b111de23789fa88eb37bc7788f3529511166166926329023bc42e2879b29724a94130813288ab085c7d6415582aa350c01c42cd8f361dec2ca82cc875b06cc569435f8202112a184c5c1096108fe16192a483230a244b6887103c20fba081c40b087902ce05986211eb61ac418481030966185425241039eb627b408183090072064411f89f107de147c6a6849501820edc7b48ea70c2a186c96e944b0812278463f8ee514e908fe7a581ad037d06467ad89ed061200e480a89f107de147c76983d30287186c4fb41039eb60c2401c91f1180a040c4f695af012224cc047858108aa035401183ef0c2a37840038477084a2784127845882073d6c18486b1180a47c401c8447020612cc80a83ef0286001a059c615016505367d98faf08523ef20a1c8b71d22386c6ac8ba6820721b428940dda0fa41c46939006816718847ad830921ee0d7c08d80b301ba16040a181030bd2017c4c281ec8287037408d8057028617a438590fe82873d6c06e83090b0202cc08d90f7020740543de895b029a07fc6c240dd82060afc059814301b905360c889a482873d6c18491f10285040e7ad830901ba47c40598103028746dc0a6803882073d6c18491f1014a046c1538103206a35a46ec87bd023637644388bd517c60a242a2896c81bb046c7ad830901ba56bc26140dd9bc202cc08d8f5b0612050c01c80dd0122023c0698021047e3d6c18486b1023609d44ad814301661c4c34d925b06620cb41d684752922024406a8425173511d608d91e88287046c3588f5b061209d44388e4710ae050c01c43af89ba421213ac4d5202a144423a850e8167046c7ad830921ee41f4838820f20d208448988021006a034c073808f016609d48f18871075e00e21afcf5b061243dc23f8bab20fa41c41078d2720d20844898802105d642a4069808f016609d41af803917762924525835514bd02ce05980c304e511fe23f84a91eb60c2435884b3097e3d6c35883090966126a261cbd5007112fead794911ec6160401c8459042a3a9c0a38e7089531ac47ad8309094a12a424d44a5841204aca2594f48943198c316449b97aa3d6c184803888ff1ac47ad83090d36126c25083b7094a11fca8d44a59eb60c24a4884a489433d6c18494910d621282252cd3f1d6e054401c449b8d623d6c18484a50936128601c84a1096724c4095449bab5e3d8c49985811d56001c24d824f1d29129625284a98122023c06a8c78894b00e4252944b094253d409544a58412128669f81511d6d127e26e907728b5037606e91b689373ad40038eb11a8e3aba240c43908763eb223fcf75288111f613d80511b7d02a688f80a888ef3a7c75384351d49112622494fc88e741cc83c85ef1fe911c634b89f685bf1d0c1d340dd88de2f5c16f814301b911be47292030436) (ReplayFast.packedGroup 6 0x185c0fd4145837e024c42d80970d8a1a9448986c9230e003c4bd851d12bd02660df809310b6461c04c891f037e024c42d86c50d4a244c30981bf0126216c04b86c50d4a244c0a286c9001e163c4a8851912a905160df809310b61b1435289130cb2417404dc1bf012e024c42d86c90a4614740078af8813306fc049885b0d8a1a94489918711b2163c30988d52106234204bc09310b606fc87488dc8127024c04b8795037e025404c88cb0136005c48581350c721e6c12e891f03b232940fc801b05e1026e02181bf036605b2049c09300860e343d981b30195024e0a2809b101e23c410180931232025e3d78043012e0264470902d176e0c8448f88dd068e249204dc1850136232c0ec87950086025404c8257055622ca0c2c2630309026e47b809b037e004c40783b30405026e48f80970f5e010c04c902d0136025c4078f0b037e004c021801711c2006c0d9897e830b203c3d78043012e026c04c897312ce3c2c4c183b300362654816893e828b1e540df8695012a0264236818511ee15840a2824b0026235c31d825b10520a9c36892a51329092e3ca81d90496232a0a2c46d028a07e40df414588da096440787af0086024c04c890b11ba080c83f814511c10966236880f0f5e010c04980970132242c101869d0b8a07a40f3831f09c62384816891f06461ae412c424b812a0264ada41858fd209f447b4043849606fc143804311ce06fc8c3891f2a960612125c043049606fa143c135008624d435386c5037d092e3078185a66a244a021c8e710b6010c12581850e96242c131c795012a0264465863922e609720c2c90b04c6061447b427d8136025431b905e830b06fc09a87af0ec6025c04c88e1030a158c532832106060a1c465426385ee06fa125c85b04fa216c407809701360cdc0cb877b1216092c20b8263127a25147dc8abc866f06fc09a890a84fb203c101424b837e0d0c4658639123e0bc465240438086216c11d824b04fa006c094427d90b6203c34e871712c6154400b80ed012e026c47d85350aee15d49d8891e84971c5c19f880f0496006c72582028497171434e871712c6025c04a8099120209f41e3824b06da14fc709424b84fa240428a869d0e2e258c31494f90c1e302c19b8f050a7e092a19bc097012a38746f68e2484fb24042e285150c5a0bfc5cf8f050e2e198c92d404391c2216c021801704c7216c3d781ef012e02641918321035a0b1c1a393dd0071080e04b809b0405010e3d780970132237402188e0840723dc78588fa837f098c0df88cb1236186c459809504fa244ca12890a837f06fc10188e705f306cc07641bf85f206fc178c55911f506fe0df9499012e026c1788761101a0cdc78588f6866f0be447d42f185f2098c47d82f1030a06ac45342f1812e026c1af891b280220543da81bf05f2246c34d809911ba41fc4708341197225d20dfc91b066e06fc17c88fb05f2261c1a682f10ab2025c04d86970c6e21ac406835fa3a214d21a6c0c3123601ac47843378366098a17cc26303660be2189c69716d10be610180cb11de246a178c20311ce06cc48582b9802e03b213ec6151235098e10188e6830b158c04b8095030a082608f8038840702cc48d415f8baa07b209dc63902be078409d86690796076409d81f923d643bc95186d30daa27cc00d89e882bf18e4501813b8abe03b2078d111074101661b48896806f003c1868037005601649c983bd272a13ec061869f0dd21984316403780b200dc015800f09aa4a641048125272203c409d815f1a6a05c65dc81b3181d057e9c8812503f2028605081f08277426c45f8513217e0232078cae1026a2fcc0d98bae813b0edc9c94059801e0c3480a802b09aa00dc02c809d00564054a7e906d02e22ca204ec0e50a263fdc2874059a0da40547a58037013e00ac0078b8500b2067c5948b4506250166836809f1e96168c257800f178e45ec015901529fa05c426a84ff2b5a030c02c840300be014c0fc862d0d1e4344101845680b30ef43164037806e027c39a80d10056135402c9299272224e49f840598e6a00ac06193931aca0ef41db84170a26135401590bf0276305a01bc09d013e00ac00784d51e96057c189906d202a03c4224917100b22e1401b83b725f2188a0afcf4b1b2a003c0af8208849b2dfc212409f801e027c5f78262841311d409a8a66813f030c04f870d06cd027e061869f013e15c4460409f8d3e1adc26a8a29215e027c2b494e9168e166204fc2390056003c06184d5013e1b7c27f84fd250a356c9c9868f077204ea04fc2390d6e030c9138a3125420dec8fe8d9d013e2ffa089cb4904e503c65ee901481474014561402b81861a7c0518a050dbe003c07880a30056030c15f8112839707648e441bda35a09ea089c3110755028e06184170056028c1f9811314cd049e778897504c5044e0788113005611d2089c00f026903c605184d50d62110c28840a38c3a4054051802b10e5028e3a786df0056003c08993f3001e00ac2108dd1202a03c472b8b4d20fa044c9c882090146426ca2d40a39cae07e40514113857e03c6061874f1ba21b7c007802b04f636541f080f101660c441f040f1a7e60c4a051c30d163634d4519812f16a900ae26a802b2722405494c8cc71ba2003c06180a10c2e187431091a31eee0b6c20e83cd014603c415c82c12262))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff43e48ef5027604d43cd92a5054e0e445658a4d102214640c38ac90b3a117494f87030d1a109c0978369247602c408d8c4f0f190da62468867079632b409742b9868e1eda0fdc29d0c2e07ec15c8369252a0f5c35b81ef222e0d9c43287c910b61ebc1eb855b0cf655546fc879b044a0d1c18e818315650da615c929507ae39d40f742b987ae04d494a8ef485670b5c8d942a98cbe1f3214fc51d06d109c636994d084c3042c17841e9a58603b20f3c70d0e0229ec1b74199a7da466c99a417fa5062a92081c19904f90096012810302fe098495241038c36040c0708d6b0571040e070861b0572183c01281e717ce09c42f485e703d21874081830d000606cc1264103a78a21843f092630d3a06cc5648ac715ae12ec2918a7d159a003c6198acb07920f3c081427184e200942f4829f04c2099c0a282af0ccd0a7e01285e70d3a18bc17f86631802121c13b4271804a17a43738271092509361d189ea83a70b04ab6402583a6009434e80c322ee5204331866524523fc20e9c0250c3a1a742e294811ffe122424284f518023fc20c3c7091dd2074c33340258186183c0c3861d002e0a7c34e85c529021ba4932802504990a7e0c3861d0dc21984332827b001e2e04a40424d801e24ec2b941878c360384186860f0c3a0a7c0c3824d2b66263c8bb429fa49622a4898910d0ccd093630e80170026186c3078003059e27ec0018b1b03fe2d2c5aa84bb08b5061e30785c9041e186c070830d0026000c58d812993f607fc55740e1830e03840948343002e1a74502800f0ae5061e15f8f27030e1cfc05786291bc217a4246418781c238540c380592839061e15f864f1e4d038696e83430d3a281407085e91bc22fbc30d82a9091203cc393911081c3187430d925506221c5c1d9862902520d0c70a80170d3a17240708153131e378424681e90dd2136c2b940e18c3a0eec15f8bef0766183c314829f2496005c0768129071a09040e68f1f283a171c07085eb0472099c1c581871b0a366c03380fb05020acc126879d0972425c229874502f639147b543bb8c7e50741a3861d17de186c572838515cd0ece00b861d02522fbc15f83431be609dc1d99339283a03545c2911105fe1d5c6cb945125d90ece1a182bf04ee1c5c34e86e9090e0bfa094c7170d3a0d0ca0e83b110ee2fbc70a83b31be6495453681e903ce179c06884e302520bfc1c584691ebd0ece92a869d283a0ecc1778b6087674b7426e8bef283a3c1438b869d06860ec443b83b30c52153a1d9c1a102520e2a1d5c6d31db90e8e8a78a9e816b0fac05a429d8c36498c326817f0b8a1c2435b8647059a37bc864829d07ae3974952830d065a348c517834d02a90e86601801287330d9c42d8695105232942eb43698a462be21b3c369278a0d9c70883990742271c24f43a188be38445ad89c721350e6626f83bf16b50da694a83678d920d9c1b4800f0732148c06f439986ce0e6436286a5230e0e841b38399230e184c57343a18c3a2fea1ccc369001e1b2436286a5230e0e6429183a10c2e2a6c09d8c3e87432b8409d8a82873330dc09d8a9486d31b2436286a5230e1b045fe861718490d9e1b380ed059a1b2436286a5230e14642918bb10c2e2d921b3c2cd0d921b1435084d5001e0d7c076852303f637440fc435f8d3e42bca0990e10a010d3634e83ba8087010c76d43378086278a045c04301150c7e0218e8485e3010c44342ed8086358215dc0431c090a4e0219154850f010c8ab427d808644ba131c0430e99096e02191f884b3010c8b1425780862132126c04322a1092e02190c68447088c2ea86c113da2a740f0824d15b61c8c56c81e50c45088e12b82230baa07ec33a8ae7230e216c1269379049638440fc84630ab22b7212bc13d0baa07ec5738adb16621c8c56c895b0d8e2b740b4846300362ccc43c424d801e293a125c6392031088e15d87150baa4314325947f03d9087600b862283a31b44428403d83a2185453c803d054e0744375812f0e0e2c1c52a8639223220d43c389f320f62a9c1118079133e00e201ec0b303a21bac09785d50c2a2b3452a81ed14f20f944f9883505561e1c01e822284071c1c357869b05d900f601e8f9683fb130495441d18d5e49bc0e8864d1bf206849a741d19bde4ada0dfcdef09da30ec12693c8830b02cc6f3412f961604bc0c281fb0c422c220c2c61d13ba2faa097cadd025e18741498b04825f04bc0c281fb159a2aec30b81bf043a2c1a0dfc13516be185c6178909147904be09781858c3a2b72097c1fb0d82185c3cd81d1026a0c34097416d83da07e2097cb5f185e04bc51e41458c52123205fcc35148207fc5b140a785860e8204dcca3188a05246454099802e07b204acaf3014e2972049c6c910b2421c42d880f0ffa02640498094813315e43209432812f019c0318220812b010c8b1809515ee14c426884d30e3d025602184f1099e133489b40938d922164843885b0ffa07f432180bf2a7219dc2788af6808706fc049885b0d8a1a94489860f013206fc049885b00861b143359187012a025c4ca8f111191025e04c81bf0126216c04b86c50d4a244c364858f0276263428c852312e6224c0fd4099837e024c42d80970d8a1a9448986c9230e026404d88d90b1e235428c852311a6224c468409b828a06fc049885b0d8a1a94489858f0136) (q (ReplayFast.packedGroup 6 0x45ac002807d00fe04f404d80a901ed056e02386170d02492c319407b804e011cab084270d3a01ec0f68241000a05c40ad8047084e009c67b927f19e905c60238427004e05c2002c027000a01046798d1119c6343c655849705020524178417199e64374671415ba1ba339493f8ce680f7009c0239561084e1a6c01f80f700fe1cc48a6817102b6063493f8ce719620544711807b05ba3fbc681418d808e109c07b807f0e721e84398913f229a32bc6698ce502924894102878b082a01ec66082dd19da341c1c6915e82e3009c07b8cf31a22338c6688d0f1956125c140824a808f0634023806b02e210cc21d8d14831b011c0358171004e1b7433380c12add05c6023806b004e1b743338c5d085e10d462c80c118ad011e62f80f9004e1a7434f818d095e066467c8d1307fe46f41db923108da32147f4936f1966328c0b8804719ad0666ae8806a831b345c03584311a3905c630280f6808f093c023415b804e33dc62880bd19e9052e0138a2c825b009cab080ff18a103e633f86830a1d03de07b80f91896086466440f98436244207bc02718a2332c10b8cda80e7086ca5b404b804e332c07b807d0292329a01fc03f18ae012c625403f808200fc6684027825a009c07c80730cfe1a1417e83972ab504b603986830c0a319a013c0f900e617b434e869b004e0b0c0f695891172185c331812d072e0c640a5818d2b0a022409a8b7d0d3a1a6cac2918710b605c43fe880f02b5063666a8ca7199e3364664849d0401056e34e869f2b062bec493815a82e31a044c8415b8d3a2c120a5c0f9072e01ac34e81ed00e61a1434d869f29f2463c30686052152008401a840501023b3cac2829916fa0d5409a8abe825b01cc30b806b0d3a009c0f6869b0d3e3334ac2813515f6147468240f981f2009c59f869b061a1a7434f81ed199a56146048299025e50a45be834f19f503e659f868501f20a5c14a87b681f31a74013946103da51cc691831901f20a0c62540f9804e1a0c039874900d61a740f68c6b06321a74141407380e61a7433f869b0d0655f431140bfab0a323a039c0bf00e61a6c013869d03da321cadf83150512054468240738d020b0c0398d91117101ce34d80bf0d3a009c0f6869f00e600e4ac28c4b02964d4a039c027025a1a6c34e81ed0caa11b40398c4b1992335466680630cc6188c07c839719b2109c667828f031901ce013812d017e056c34e869f16fa01cc9ac8073004e1a7405f828905ba04b42908171041a000c5ef8198841b04b433f8685072e0c020ccc0270d3a195410b8199286615d49b2813b13c1066610b803f051e4b243bf913f0fba1cc4371869d0d36188c94e8427138248dc64f841f1a2905c634e80270caa11b434d817080e7009c34e80bf05121954236869b025a1a7c57d852100e605c66268c5300ce0e5c331862318aa3174630842701fa3194146804280e7009c34e80bf05121a7c57d85210caa11b409680631a0a0e5c0b8807900e6085c3318ce119d6339c148818d831a010a0b8c69d13ed056e34d869d03da0c446298ccd0006561410b813513ed02fe34e802702e207b40ad9589058622e409686e30d36403405f95851992335466b85af059d02fe33186e3201a1a7401381ed027a1a7c09a8199041a02fc85c9582817f1a7466485af017d083634e869f19ce42e405f41998d3a07b468e8d0519ae33a462f8d2501f212741cb8299042e2df401f828f063e0d6c685417182b604b401382a70d3a1a6c34f81ed061a572c0018d03199a561414c803f042e3024960812f0fb24a0c5be415b825a009c371869d0d0a1a0c7e387b703da0c0c14b91a528c20c645ad8e6d09261a7434d81f92b0a31a40b8412d804e04b414a867f0d06381c0828021005a02348658211058a441cac38058825b28e414a80270d3a19fc34f86830422083416e8021006200d428785112896109c0ad812d17aa571c1448ca707b2323a0adc69f296101ae035821d15c501ae0358199158d01ae17c815b04d2186c57082230cea030c035841715b20e2456d426982b6186c111867515c227b41848a4e8447056c72985650ac62b6420d8ada843b18540ad41998166056e0ad8ae115ca04d40ad8ae50332088c5458a4f15ca1c5410e81e50c964314117d47f03f1088e572815b03322b8438b8223045e09c413485fc84e3154432b869f217909a6572815b15c2066411180ed02b62b84572869506ce217433a876f0c6e08bc15f8ae502b61c5c1b38859210e2874311864b0b962b644c88adc845f2b940ad8199149d088e111803906064954527419986ce217442d8ae10d2a18e433a80832a4a09c456c8adb15ba006c31a415b95ca06641178017053a09041b38859210e216c40787fd0b8a1a5433a8ae701da394c61e8ad906d209a4a4080c702b60f2c56d84f1195a13248058adc86d3005c076823b1e7509a600b80ed053a2b9ca228ab5089a118c1348adc83330664117c025149d0666572829d03322a8435380170b8a19d430789ed0d8a46d431d80ed15b62b9c56c8ae30272551c56e801b15690666120829d154217140cc80170c1e27b45638ae71ca62b8c652954711b64e8c55a4199818e0764550860f13da0664571409f813e04ba0fdcffb045d04be1eb86c1053a07ec94a86b70dd603b4384864d1bf249bc1a38623075a1a94362885b10ca) (ReplayFast.packedGroup 6 0xf3c973817910a60d9455f40a987ae2c644fb918710b61ff40768523101e195403e8abf00364e8c01e87b115f501f6aa3807d1629026e364885b101e03b458c81791f71024603485f4810700141b28ddc80fb461c42d87af1d06026ca96403d8106005c58280830e2a02a4048807d01ee1a5c5849401007a2a9c30a8b0b160e1b441a786ab138e2bac88d8999045615b457b41098c2e01aa064c4eb00d5024606480910c722c12048c09114a90326048861b01ee020c54786390191024600280f7010604b40488c310c6e0424603412d8c3600140418b050c6e2bac084c0c3083103e61e9806a81ef03dc07c81f903b2446c5758637140501f603e803881f3271c04140f78106005c58240c9802e30c2048c0170105007e6a68f63011e02442de8e91003e0344a9b407d80fa06ac56640a980fa2b32041c07d05f22b3203ec0c9015201f40598b0906ce0f5c58586d110ba36ac0768a550106271c57540cf800a0ca2064c00501921c641a180e1160a423c0598b0907ae01f488d8aeb0c6e0e62064c0a901d902c693180c8815301f40cb85a501662c241b3885b0ffa0f5c58586d1274a2aec0548b05167204ec5758a550686003c15f8af70a32033c01080b104ee089407b867b058e156c279806b040e185c181944e81ef02cc584807d06ce216c3d783350639033e03e80b3161223f406782d305aa2a4c1a488751d0d033e0028b050276295415f8717217a0d0c47e86bf06ce218441e83d716161a8c06785cb160e261400282bf0e2e42f40578489090e122c31f864f24c201640fb8300819f00146198e09046e06f42438968815300140598b090b4a4e9447e807d032e1afc1b38859210e216c3fe83d716161b4442e8dab0b8a2fdc070860f02ea29540418aeb0c3a1824035852301922bdc1a680cf1526231426484f309e2081c1e58303015253cc7e340cf832e183c0708b7300d60d9c42e83d7161636ac3688a5501062bac2e283a107f6014402b8e8881932fdc2e284d50ae2140c7b340a98b8a005c38b94d9014e0d1c02c86f70c7e29ea053cdf10b8a1c5c18180a728d6119204dc63f033501f600280b3161204d458280e114aa2a9c04d8af7002e03b41eb8b0b0da21a9c054861d25ee171428c86c310c220f48c4885b0ffa01ac9d2871713e6183c58391e72a8e07fc55d833f12c601cc064948103b207ac3c2821f00ae094c03e8e3881930f2c24184f1140e18b2054c01701da2bdc28c93a501c229541eb8b0b01522baa04dc017274a03b40708a5507ae2c2c04d8aeb017f02a429180bd8c3a01aa054c63b25a1026e1eb8b0b2746183c55d8b072a8e27ca045c1e128c901fe34b86370626426453f90b30e5a19e495a407d8a46461c42c87a310c220f43518437085a434c2fb85f50dde32f203dc37505cd01ce2e98031047a0b5c15980c92651012e2e98031004244a43a3834480830b7409a8ad10d4e010436288650f921adc0c1404180820b7409a8b18808301041a786a70d8a0e1495c885910ca1e8c3e48391050a129c1a7818f01f61914023c7c1103a098c15d806705c901061a782dd00820c6c153871526960e12020c13503661a9c36288650f9221643d1834f070a190495c898b072206ac0d2808b22b229040ff943b05ca0b2c3b3402781f6063c12b401187aa4722002c011008e001401386e500964734020404baaee0012020c005131e0014020807302a6012c03d807d0462012c34e869b2b0901f60138c8f192a093c003407b8d362972039c04b00820014013869d0dca1a6c34f85811ec609ec0b18073017d012e34f812f0c7e012c2ba807b28663edc3408d91009601ec08d807d00fe01041818005010e18fc2ba94330d3e04bc3a18ad7019e009c685838f19f101fe0028087004e1b9436e869b216a563416f407d80f6033c00280270d3a1a6c67c8623131e55dc2f685ff190a335c0dd8ce880f7010400286e30dba1a7c023806b00f6054c65185bd053d01ee00286e30b0204240fc404b8096001433f8683088e142a039c0050d3e054c095404baaf201ac34f829f03d101060208047800a111caae40419a06011c67f80411a09011e681806b008e10a467e4047800a1b8c34e869f00a60ffc20283b9131e123a020c0050182111c67e803f886a01aa002c0052ab9004601386dd0ccd001602380f90aea009c34e86e50dba1a6c34f80050c2e199c31f8011240a492c62582732b0a04bc03d4011800a009c34286e50dba00441d387b72b950046002804718be31742d786e30dba16f40138c51189a0a04033812d0cce00fc62b842701f21a1437e82a50342409c62390d5028e062c0088c5b1bfa18a46248f25048a043416e8387071a1da201fc443008d00160238443000a344c68e8041007e335c0a580bd00fa346a01fc02719f2011c30b84270d3a1b740f68959048243746744005808e110c34e869f019e0014020803f129e326a002c0cf008e009c22186172ac21b7434e869f00961cc48a6800503da447c4ac824102e2400c013809b192a328481e8c90800b0014039807d804e1b74333863f01f215d434e86e50d36193431482732b0a01eea198b7c80e7001406780f9191e329c0a492252aa632da025c047084e009c34e869f00fa04f40a4809b195202a4039804a800b011c221815b019e009c0239561084e1a7434f807b0fe6))) (q (ReplayFast.packedGroup 6 0x2ba208cc00f0029042669683a9047204dc08c8b4f1ea6117432784b481970d0411c8073168101261b388650f92466499d80488087005402189ff03f5010e09d8109026a0d9c00a803d001e056430b813506ce042409d803d002a003c0ac8427025e032c0af8a4306ce2164843846d003254e41a382910ce209540218f4514f909561a883571565010e07e804282bf019c0348b2b121d0566065885b0ffa01ac3f391168277042400a856f0456095c2ca4109826a005454381ef06860d9c42c9087057e1c5c1b88e4b007a28740f783d706ce216c3fe8b0109d2046c0ac8fb680770e9412a401986ce2164843838521f64bbc31f8314802b057c09a83d70baa005431c813b0caa227400c8ffb05c500560af82f70baa04d432a8a4b06ce216c3d7801514a600ec01e8165021243142e5822508220c8a084c15f026a175432a82f7002a294c6e88b732a7902b60d680ec80771b0423189431c2202b200ac15f05ee175409a8655002a292c01d86d106ce216c3fe95250212176403587e70a3a00f4a71826f09ba0a241a38a0d06060bea084c5d502be04d432a82f700760d9c42d880f021200f42b5846306a7435426e847f1111042632a838106d900560af82f70baa04d432a803b06ce216c407882d0d82292c00a85bf0b9617742ef86d907964c7c52990d5007a132c0b283810a6e0d4c076401582be0bdc52589e10baa19540f6803b0d8204246e88571147e0da401e917f02ca3ce40cc82c30c462d5c00a410982be175409a865500760d9c52981090796435401e813906db271c0764109826a0d9c42d87fd105a178c2ef86d90cee17042788a5b0a3a04221b4c15f05ee233430481351f920fe45e7403b82be0f5c52f813b02be04d41b3885b0c721e5441683d70baa07b45be8655007644642f18b1d0796124c9e790c4866b151c01e415f82be169409d8c2283e71a544148ca528f1057e07681f302be0d1411541f3826a0d9c42d882d10ba07e40ec82b103e618dc2f183d5066a4d0c9bc8a52866b18dc34a833483e704d40fc81d905620d9c42d882d0baa273488c8a5115e24de435e911b03e64d0a19ac3cb115a435c01e42e3a3b20e620afc15f03f2271c19a836902760b8a1b4c13505a2057c0fc920712c10cd62738695026a0d9c42d833503f2076415889cd06b74d0c4144335938e04d409d8c2303dd0cce31b8a0a8653253c0fc431f825e4dd41cc431b8186056a18ccb190a6207ba096c61702590c563b9803c85ff0f3c03542c7858e160a17ecdd9006d0b7e52f89fd15622b5c7cd8b1c859f23bc01e42c788ce39e2121cd750486364a0a6c14d058e3eb42158fb0858f10bc21a8faa8587054c49942bb87de266a0e6c1cd089601aa0dfc8a50079001600281be8227001408942b3800a2792152c00516fd0a7e0028332853700143004295800a0a6a0e7c005039d0a360028a0484fb001446f427b800a2302138c005171d09a6002921484af00148954253800a0e4a128c00510ed093e002919c849700142724245800a35c2118c0051ebd08ae0028418844700143cb421f800a547210ec0052a15086600293ac841b0014a8c4207800a5322102c0050f1108060028de883d3001461941df800a4f920edc0051275070e0028be8837b0014a2041b1800a37720cdc0051ead0666002839e831b00144b14183800a440a0bdc0051c8505e600283de82e30014857415b800a1ba20a5c0050d2504666968671047204dc3a1921a812f498c93e40938ad600f2036c12d004a04b430780932902442c136815b025e07640358017053e2e5436188612312479c06f809713fa2c7455881ff00d9025e096815b0232024c86a803d00d6005c14f860f172a1b0c2e28139012e04b430780932902442c13686c102b6046486a803d00d6005c14f8b950d862164843885b101e2be4a9c8a7d0c7e10a421b84131fe246a48d5844d00a234cc0bd8fb8812f04b430780932902442c13686c102b6046486a806b002e0a7c5ca86c310b2421c42d87fd02e218fc0bc8412812701ac096801702b60a7c307812f172a1b0c42d87fd0796060c01e8cad160204b40ad806b002e0a7c32b85c50c1e2e54361886123120f2c0c1885b0ffa00f46568af915fa1a5442e83ab101e2164843818d14a6024c08c81710c7e3fc4242844d0bd2479c7dc814b02f6070a049c12f04a2076c0ef80971602069c0d88092831b00f465689f0830704b45b7811882e300f40978cad15f254e45804119825a056c0098971025a004c012811923520144307910b04da07340354119825a0bfc035815b0c1e004c2e28025221609b49a481191742144c9568b9a82b704b4035815b0c1e1714063910b0bd209b40b88183130246a49c8836c830717a488585c5115e0db40bcd1a900a207320b8c12d0b8a031c2f491ea82b70094096414b90b6171400b812f01da1a545528ab1149204e43688c3d007a2dbc551411d9dce04720a4d2ab069e4bfc86784a70afa0b94165827c825b04d403e40f78c9a225203ec07d00822aaa054c0fb04ad01f60358005026a2aac05483d7163227dc07b86550ade377403e8abe81ef0f5c09a8b19230e216c3fe800506861c5c5c7803d026a164c49b8aef193a2bea054c0050e2e0f5c58c918710b2421c42d87fd0f5e243407680a906860afc50e803d0e961ba457d856b15de) (q (ReplayFast.packedGroup 6 0x2bc11b86670c4e492c08381391bc2261402f90890c5204ec3a5809b04ca01ea09dc02b0ae504e61a180ab13a20e9c17a82ef0296092c92c8572820f0afc1a1828d01c215b4187809b0256041c6ca847c820f041c1338132815f0afc38b866701c21cfc057814507e22612000c001162d04a60008128812b000404a4135800224b2099c00108ed028e00080a2825f000423a412d80022c6a08cc0012b09037e000938c818f0004ac540c58002307a05fc00111e902f60008ba2813f0004542409b8002058a04bc00118590226000938a8107000448e407d8002245a03dc00115e501b60008bb880bb0004607405580022b52026c001158501260008aae8087000457f401980022c7a00ac00114b9004e00089fa801b0cc4984400b85a2052a000c00d002a00040218019121a004c0fc911f0e16003c06186bf0652002c26e827d040203b40ab81ad0189002e00680010086006400a8013001e0ca457d81f900162c54352803d01424bac02881570189004e00a8b19001e030c0fd8afb0456004c01e40418aee0222000c015000200645558b1907ae0102021c09f001900060008019804a0032000c01903f2025c006800b0002005458a8aab0082551c0418abe803300340058001002a01ec097801900862c544868aab16322464aa38abe803300f400c801701da002c006803d0032479c03d812f00021b040248ab1163a07fc00180e10619012601e800d017a01240058001154a2ae4aa38afc8033005403e8aab1ba201040978afb150e2c64009c04901d900360058001002a004c0f68b1503f200640368aab1ba201040978afb1632551c55f800d0036013406f40198026002c3608623002a004c0f681f91ba204bc57d8b19003200f4024813a8033118c2b5801b06a5004e00c816f00d6004ca4085c500160f2c063829d278a216c3fe805d16021d4402a405d803205bc0369263002652041f485c507422a4c00b800b053a4f1406f85c516de1afc01e814b09922fb200cc29d0016005c9e28863104e216484380df24c6442c021861d00d609b4291801914be06cc526823b01362944099894d0aea4d5a00cc01701be010c2e2800b038a0a7402e80bf032e0b4452182b9003102fe30e804322160a740058017278a2164843885b101e037ca22844d08c600f404d8ac502ca02c47858b0081375114231803d0016171436095390c7e52ec8d591f320460abca35405d8086442c005861d04da01ac14e8017278a216c06f85c52712017404d8cbf017e00f435f84dd0432073205fc52310c6209c09c8577129a2ba204dc0430b8a498c04d93990265026e021910b0b8a498c9c281c280bb2bd431d872503660e640f98b0102322b5a02acb6f00790136024803c801b15bc111400b8016183c096400b8c1e00340b6800d001643143258715045d003600580bf05a60b440f290c50c961c54a3486668017056400685cb1b22192c00581870c1e0d9c05f82d102b2192c731803d001603b442c9087002a013415f8b1915a22afc2bb8d28809b192c30786670e2e04d2005c1590c96398c01e80bf05aa0b4c7088349089a4314168869106ce216484386bd0c1e07b4076821d212a51a430b940b00d6148c0058a1d0dbe000400a804d00a6017404d404d802a124c02a804d0137026c23741598c1e05b44ce860f026b005477a40bf817e172c70b81db0d7a052c26481350277271c0f741358b9600f409783670c1e00545f68b18817f02fc2e581db007a385c09786bd029613241b38859210e216c407860f002a0c6205fc5cb03b6077c35e814b017e280447581f923f6384438a933328a102fe2e581db0d7a052c30785cb0caa384438a81d728a101ee6e8806c8017005458c400180f602fc2e2800b000204bc9cc806c800327f403d8025000102f601e857719de3d22024c5191f4a216c40787fd124d000636880490d2a0004005806d06ce216c20689e08017187403d400180f602f403d918710b2421c43087e110b6203c3fe846d0092157c05f8317002a148c46381a70086006c16e803d14fa4bbca9c81b3097a0a441ae87b90f761f4412d87b100c60004005806907ba10fa08cc569036102fe02481b313d6046405f8dd100da01ec0708609016102fe024855f00f627bc09a89fd004a02fc4f04135853a01ea08cc9e9002a27dc09789fd0092169432b812f057a27c428c92a31f4a216c4078381036600f44f580e113c218ec5b789ee8113276401e407b802a27da024c0ed002a005c4fb40438c3a01b200ac135023204d400a813b03b2010c57482b106ce216c02186950c6e0d6a00ac36710b620b409d81d9025e010c1998af506ce216c044813b03b220b40ac833302be1c54021801500922ada00ac0150baa0d0416886711fe609f403d415f80862b220acc36710b620b409d81d90112010c0ac83331592010c09d81d906ce216c4168159066639a20acc36710b604ec0ec815e8277010c0fc40898086022438b80150686010c09d81590c6e08cc138831e84670d9c42d81d90276057e0ac82b116722be20acc04315d104ee0ec801504660054021836710b604ec035815907aa0d0c1468617025e306406292eb007a159c0d681ee82b320b42ef85e30b8218dc30b8af0827700541a1836710b61ff4416804301120764146855107da177c09d86770b7104ee41685e30c6e) (ReplayFast.packedGroup 6 0x94987801900fa09f41a08089009a0d2c4ea40a78aba02ac02b8055004a4c3c00080190da201f459c80a68157006403e866d0d561aa4024812d0c2e384406181fb001e01ac226827d00f6010c23d80ec814f02ac4ea407d814e015c00a86390c76000403d8b6f014e015c00a863b00f6001400c86390002005c07680410db218740dc80df0b62183c09686a900d61c5c01e807d274606c419f8197008601cc02482130252038431f86630de20e9c43f834710762dac53040e18c1e187403585c51fe230442048483139d037e0028019014e015c00a86390002183c09686a90c7601ec00b80ed0082208c410880f210e1bc431f8b591fe200f403e844d27464bd402140a780aa029c00a86390163000400b82f8814f029c03d863701c1029e0028019014e1c540b480cf00f9029e17c805480fb00f40268083014601f402b80150c7218ec000807b002e182407680410cba012405383810162010a053c60f025a1aa402b8813110643ac37881ad068e18fc01c94bb1fe229ec053909508ba2f945bd407d809a01f402a834b01be205440987c90f6a220c8169477177a19bc0e0857b0afa1bcc1458bf92331037e36c804d00aa0d2c2ca807d01ca0894862812d0d5203cc31f86f310fa22143d787c9233251dc0d781a5048e09fc33d81c101be15ec5a940f3a97618c4000844d0c723c2c7dc801500861ecc07640e5809a0d2c36c86d106421ed444280e501e643ac2bb80ed002e08ac000831300f503ce36c866d0dda037a072c34b0db22efc906866d025a1d9429b40df8a66205440987b511062ef2020c5750081036e14a8478815721f41a3834b25fe013433880488113037c040cbcb0ab200f202fcac915e22a8c7cd8a508037050c00940058c9a020430d805f07ae4a54141870901021abc37f862100d6017c30d81ed003602245d580050c8e0de41bd83d70156124420484af28960f0c101803501d61b3c6f38395065a04f406d917902a63a2a06dcd8501b612046bc8d631a9e0ad46bf84a3293d036e7de90251af902ae040862100d6017c30d81ed029a01ac3848c1309590206323801b07ae02246938080812f0f44035408980be0b341be86b900361934937879b0ef637e407b8b89068a0684255827b01d21544ad68539007a4a9408280890c422dcc0e640898da604b400081190b82491c31c801480bf49bc15b403b82324722002c03b0c42017c357801b0e1200143ba80890a22017c3284089854a512a02fc0b30077006c384803b29d6349c2dd403b803604b401d805700bd00ee35b926f0c9a00ec07b8df903424a9414b91d50552079a01dc07b053a00ea040c01b00db04b402fc30d000500ee00d812d00024c3c31b805f0232015c01d806d0092013402a86d524f501b602b92950269017e0008637003604b42e0929501da01342ae8b9080774a54044401ba54a185c32987092b2a37bc937860f0c2a4c3c000801b252a025c397803d0da601ac153834703fa28644e0809f023242cc1e8803a80371cbc00d829703fa017c16080c30c1e468c06d80e880bf1cbc00d82970d6a4aa402f90c5064a083428385ce80bf1cbc329805f14f61f2a02fc6170c2a09ec397801b052e01ac35a92a9058a5184307810503da046470890c5032656b4040850705360cb4106401b8ca6437a008c011001e08e4862812d00ae0c3469380028023015c00d801105460004072806d00b2017c02b8239218a04b400882a3068209cc15392df0036195c1a3803b0002195c1c480aa8023006c02b801101cb0ddc09340c5897601aa008c01b0472017c012805900020044036c63700f5016636880188023431409680010b82076432b805700b201b40088aca80b3431409685c103b2195c8e481b3018900ee84c806c8037016411c834100ae18748d1801b03a647140d48375007604da00dc34100b218748d18239169e015c00d86910d160b4416c811104020c340aa401b8682187400d926d05ce0cea02cc05901c30094000405980d6006c01e823900be015c862812d0b82016402180af03b2177c419880327f603b2057c34103a6471408481a880bb01b40d9805c8157445c57c40038252000a02fc23900be02ac1a08257002e09cc057911f1bc902be1a083048157017c38a80cf04722c8a02fc05f034216d2050c34104fa1c54067801708d61c2c2c3405f81421c541d8805700bd028600b834106f602848d18a1881431adca4a405f868209f438a80cf002e291c88f858680b30f4c021405780ae03844ce862280af507496e80570c7e02bc05080ab01ca38541a192550c2e04b45f7805900be25dc1a38de101c200042e0828d0e2e0c440768009228a4b340e6815708161cd42f88251107a00f4440888b003102be0508057015603944bb85b480bf2fbc02f40ab9c2a23e202fc02b00ae08e405e8717057e099c055805f015e076407080010c2e04b42e08343051a154403d80c70c6e4722057c1450ccd02ae02b826701c2261202bc0a106860a3470a82bf01c209dc1398ec300ae121c88f8968814308fc05780f3057e0d0c13b80ab24aa5074139828d1c2a03841b28b410e16028488f91110ba608c429e896881e7034c068823f0472041c1c580f2820f038415f8343051a385438b86172496199c3138237015e041c09c8de1211221cc07082bf06860a3470a87170c2e)))) (q (q (ReplayFast.packedGroup 6 0xbc36980bd01c20632005c00f0006001400e80010d2e002c02480190d5600ca036d1c7046e3ddc13c84850c65018600780bd0112000c017800080bb003c00181188077025c03d4025800600ac535401d8006003c0b9809e8007002c01580031e963624307900101c21b9c012800f003a089c1f583cb000a1354a44868b009204b4369801303fe022403e80ed00f6025400c80c50cba223c0268b6d18e1007680a8003800600ec2f4874e800700ec015800f0016183c096805d0e9e0074186813101a60844001401d8056017401284d5016a183ca44868b00761d3c00587170362047471e801d217648cc20480e722ce07549da401d801e00ac02e80251cb600ec3a780130e2e089c3078125027a04b4005806102a606641299167236e1c1400e8145027205640778d5d1b160bb46db4061836200140ae95b301e2023202ec02b001e002c01c89330622355201dc02b001e002c2e184fb0bd6038437380250076212c01882d70392071c936950e807713ec30785eb20d2009437386df109600d4175806d06fe183c92281cc8057187430b800f025a00ac0448119000217046e8809f000a19cc00c40338112006402a80872812058a017c1192165003e310800f0d62185413a400f80161ac40c2800f0186049426a861b0d62002c2a48359234613ec159821f05b6144460a82390549007600e8d33024e399200ec145027234da007c00f08020072007c549001e02cc002861b00161b7c2a880e10ae21b4c1e286670c7e11c4435908713fa27ac97f89e6801f1004059861b0506003c00ec00509aa1ac4059913328c2152407081070a1d003e00781532515003e30d81ed001e186c0f684d50c421ac400e91b7024e00fc2888d7506b2027200ec4d50d62002c103817b030603640638e3c801f18846bd8fbd026e3eb427d85488017007400586bf001e13541b9817103d50076005801d00160ff400780211096405200ec3fd2901002e00784d500161b7c2a8856d01c215c400e80b3133e00cc01c802f036a03b2017ca7118121b4c35f92470b7e00bc0a5403380161b7c00e899f016615b4533402f8d7e1a3c1688b5b11da093a00ec01d005e008401880351ecd00be00786bf09aa0d7c00580e10ada1b9c26a802f00760174168812f2a6600cc727950e8067007401982db08fe112202ec9bd2a6500ee35f803b032e26f407b80ff204204540f4830101c6181c0e7403b86c20dac07f402f801615c4007802f044e553480a402f801e04640058571001e03842b686e7002a4c3c369802f009a0b449a0833b044a065402e402f82ca0254707401d81060074017800b0dbe13544cf95a90c421eaa005d00100161d3c03080ab133e54f4221829e8017002c01d808301b500ee8008061253202b2005c00b000a02f4000874f112604b42e083cb001e374404f80890075002e26a800b029a4a64a9985f92a79053680084d5029a1d3ca9783e3073a020c7b3414d8106036c056c0ad00710486000807d108220c437a866b0bb503a63318ec28023004400983090029021e024834f00a902160598979008604840a680b312f2026c0c385b50106064c19f811b02ae021c042900d0b1a03a40cf9249058e046474540e981d20cfc38c836327b605aa0c9c11b22f2055a0c3c9790166026c4a58005016625e404d83030092013438c801906aa16d42ba8f7101be16f20a6c0b300ad04864bc8187016604f42d2801700ae000408c801503da18e44e383ff017e3ebc2f18833106a1fb43cc8043012a01ec090833904be38b412e814d1f26263c1128242830f25e4059809a82eb0254003417380ae00da079c0110231024e0728093247e03cc19a803129fd02c630d8017000a009430e80b10362038404985c525be05cca4081d90032005403d80430da20bfc0d14173a5be0f2c03d801502df022431d801901da025436880c5111d02c630d80b080171afc005416d8da221ac406860b25ea1aa42268e11025902c6009805501620014008801500aa0aac00c86d100fa1a5c0f0816d22ba04b48628225011242420b6c69700321b4403e8831011221020b4c6d10da606fc00c41638082058c03d82f9002a022400280170032000436883130f3214ec0094163a6ca0be201ec09301ca00f20afc427098d01ae21e806a82b3103c0354155885201aa0a6c4b700d50516217806a828710b4035413b886201aa09cc43300d501d603a806a80ef01dc0354137887201aa03cc07900d504d628f806a825310ac0354127887601aa084c51700d5041e29685a281ff14b40b940f78a5a05d201ec54b007903ce2a6803c81cb118c01e40e18ad200f206fc5670079035e26e803c814f03fc05340298d2e00a2063c6bb04d502ae94780d6814f127419b40a38aaa2e4a020c0050023010431f80a300221fea051c05700aa0be402b8055003201341a580410c7e009498786d100fa0224435880d22b6030c3d9827d008600f405184cb064228ac29b404180ae0154012930f0032010405380ed015601341a586d100fa022443589d501463be2055c715004a000400c86d100fa0d041d4819b019e105c09685510b0e031c2e081ca814f010401e855300ae0154012930f00321b4403e83f710d60d1c1a7834b280a012460d804c80830094987801900fa02ac06f80ed014e01ec0208089245d037e055805700aa) (q (ReplayFast.packedGroup 6 0xebc0a5805980220f0202bc00d00ae00045d381570c42263a02bc0cd0081012e009804a801b00340208049803a00be0088108801b0004009802f0dd60024aea8039060e0e0c18b8bc7285a054c08d804100923cc46ea818b00ae3dec193832f021e00340ce8a6f200632ec808942905423ef47378249205e078c7fa4057a44a04343ae402fabaa00ba02ac61b15a1013609e804b86160022024c0a3154a00ec3558b98805f00040098041001200e41838153009600bc02680491baa3cc40d98a9f05c23fd4a7c901100aa0cf4803810f1742293465d8fbd049239ba02ac6910d1604441348fbd043640ba026c01321b227aa024c001001200e4183802f00760134020402f800200e4025800902a60c1c020906100aa00bc084801c805f0004024861f00b607b438581f124fa00ba02ac013008206cc4f5404b800200241838041007a418402589f1009b1884084404b8002004c0048041060e00f483090630aea054c6db804b1f4e012410d810902fe2b2a025c0010d9632040de9002809336dc0008fa70436085c80e8fdf0c3244c2020c0ed0002188400e8001001201041838039026a047c0958ede8083000430a801d0082010c02489f9138e158c578801300022b4c35586d10c362c541ea807e8093000400e804100861b444e380490096186c4cc89f68097000400e80410086271c024871103fe006400091670c420ffc17f8fe4809300040098f470e221bac4f781ff0c362bbc02f91671fbe0e0ca168bc7047202840748630808700043688aad0c362aac4cc89c71545010600e8347007a01044f38563002e2ab402480431491012600086d10612011e30d8aaa8083000401e834f0c2a0102021ce010b690106000801315a6093400889eb0082293430d8ad103da30248938b5d02723ef2020c01300020024388824d0022007406780dd15920bfc6498fe4807b004c78494348077004c565834f154900de001812a806704ec7d9402f975208d4803401d803a00960408656803b007400c8afa803b007457c8025000250040098acb005706ac01c40258026007457c802b0da61a5c5658025154a0d3c355802f0aea15f42bd919f0ade2ba431b83130356291443589d50e5a03ec84382850292011c4f881ff0c8900be0098aa50d562b2c1a786970dea18dc4e38ae880570b3c0004025800a2c0200ec013222d006630d8000802f185400040158bca0d32009c0b3000100463108000801f06f45ba400b8016003c6d9813720b5003e09481431b71002e82a8db102724142004d28b0003000c007802b001204ac18180570002195c96f800500fa0064021804900261b44a9286db0f4a1ed4005804d2a5a143400e4009801200ac02b80010cae003c96f800500fa002c012804d003203b4414887d0022012418180cc802339242ba8010801300ac02b80010cae003c96f800500fa002c012800901360064181804d0092004c93b86db06aa0b243d287b51a02007418e40098056015c000800f012a03b400381ad016e40d405d80b9269200e401080d30606082c0994001806e005c0158057001e0464000800500fa00544e3802f1f2204ac203830302a616d40e688e30c2e102c096800923ea4f645ce402f8056015c00b811903da00544e380850b4a0e347528ea7005e04f42da900d01be26f407e8e7f031206dc3b687f902be47fc3bb844f1d4223b4751402f8056021400b8057023207b44e3803902ea3a9c05b81511a7900564e380170056015c0f68119010a02fc1ff8e9f2a9a0254716400f811200ac02b800b001e00ac02b8099001e005401981d9005e183c00040158066003c00a812d000a0064368800f03b201f44ef8000802b010c0158057002a001400c92df00fa005ca2285c501da11340b6923901ca1fac03d82ff076900ce0158057001e18740f6400f800a00cc32b80190da200ac02b803b002600540008309025a003c30b802e8077003c01980ed008618740848fa0801f00ac02b8119000a0064368803301da010c32b92df00fa21544098037009a0e0430e800f02320054002807b02de187417f40378056015c0054033800a005c079802b010a3a6c02b812b138e2cf404a8e2a805f010c03e8ba5019100ae02a82f900aa00ac96f802f0112001400c804d069605a400b81210aea058a017c041001500ae02a82f90086010404483cb25be01f400b800107aa01ec00a801302d2429436d80a50f3221ba012c00b017900767be812c8023074450481610079003e2e280d70125002e00280190da2000c021807d25be02244208831001e185c30780010232002a007c12d000a00643688003008601f496f8011000202c400b85c502da03b2005c0f90bc5000e007802f00ae003c012800f005e030c00e800300561354005803705fa47ac1f3812323463cb4122402f800607b400ec00f0006000401584d5003a0f2c04b8bcd00f50076002803b00ba003c0018001011200bc00e8059216500be00780330016000c000803b00ba13542b891eb07ce4a745cb802f0b2a012c479863f0c9607dc0c1812d0d42170493091130bbd00be007800500e600ba01dc00f0066002c00180370186471c17e91eb00da1412019c00b001e009609789c70049002e005800f23d60f2c0028057274600be03e80608017002c007800302e60074000802b0076022438b80050002) (ReplayFast.packedGroup 6 0x442f6863f0c5a102479f912903ea18bc3758b5b006a022444640559b6617bc6c140499ada17bc6bb40278022009c31f80298032017404382dd0d5217b4375805f015600a40299129011e083c035803d008a34043d48fe1107a31b40a28fde8053006416e85ed0482449c5ae81e103da050c09c80031f0e3ebcad5820e804f004401386410c860b74025813d069e00a49f1817d03fe0aac3e387830f4e0884a1d82e500ee0b2c08140298006006436889f713e218e407c8999251a27bc4e38656804f1904321863f004e006c0ff834f05ba17b43758019121a29644839129011e083c0358abf1fc2224408b82c903120ab442382630b56207c0b2857e804f0d3c16e86410c861aa4375863f0baa1a5c2e080810052009c03280550f8a287c03340278b8217541a782dd0d521bac024802705d20b24033c8b513d2023c4f0404980ce0122014c5c1069e1aa40ff802900ca01260349580805302040ff834f00520b9434b85c101220b2c0ff834f0c82190c3548003009217d441c883f107a1ff43e4888107224aac156818f05e215d4131813f028e06d440f857f247616d457c40498816144c2ba928303560bc2014c1ff00fa0d3c35487a90e5a1e9c41e88850f8e31b49558391081615d40c780030a16035c014888b014e0122048c6a90da2213c3d2943a8103170403e834f0c82190c35484c90cf602040ff943b108e1ea42ba883d2ae631b2040c67b069e1aa404082e90f52009c41e806701210206264807d00ca460c040408f8ff63cfc1a08239011a0284346868f0d0e29a4089408d9c761fec79f8239014a1a3c4df405580aa0e42040d28300ab062c05440278e5a1e9c44287c721d6009c1c84009a0e20022028c153001100060008008808f0bcc0044037807206ac01c8073006e04ac02f80ad010a004403c8135003d00de01b80170f7a006401c82bb055609044b6819122ba20d43c39174806f08240394007a402014400381f0806b4f2431e402d806a00b409381451b6500d66db905902724182018c03d1d76016a016cdb90276416a003c035006200b401080d301a2035407580370202001403d8019002e1094047813d00aa024c10880090586000c4558099007e2ea40468007013e011a02ac08100aa0004047409f8b5e03b2046d295201a1b9ca9b808c808f011c73e81811c19011e0238eb703023902023c0471cce060476b404789320bb2003c037020204140038e3f1cde393470582e1071e01cc0848046800f06040034099807e026404e8e610212027c90580ae807f00fc82d906102aa415201fc03f20b204a4829403f807e051482840af9d2222dc0a28ba6806f000c01b4083806200b4010878d047a18ba01bc0192b56035401a8017084a0732011cfbd02723ec2007c00310be179400740158012008c00882c3002a02146ef85b5225a3e447ac80b50399005600a80af006d005600180110012008c0418014806f000c011801100fa00540028036802b3e4400a8fe8816700144fe4037804600dc05940b5802e512a01bc13d006d02ce008800900460b0c0e6807b016a000400c80170006459c00e80b301f227da059cdc11e463f9407a8f910df610940509052815f000c00c80110012008c161807b016a073400b80af1f221092057c0090002005c8b382c3039a12bc4a780af016637546eb85ab01d902d601b8022813b026407c809c816704dc81540af9b8211547f24013802602ba058c01305bd02ae009824c814b004ca1440a380262fd2050c013178d027e0098a16813b004c531409b8026302204cc0131649025e0099460812b004c8e54093802650b2046c01321a102260098f8a810f004c4744001860e0002042c7110001020e365800081031acc000407d8d62000203dc70f000101ce0098aca80db004c564406b80260e0a030c01315a5017e00989ea80bb004c568405b80262b5a02bc013153d0156367800080a7004c526404780262cda022c013156501067c291311f2900ee3af8aaa804700043108007800600040048edf00763b5409c8d4b0046301473d818b131e001c183879f1d7e01a40208eb5050201147528215037605641cd40458bd21de2020c001045a034c029816704221844ad5403b8002008c0208d4b002e00ec00180e71ed23a9402282171d6a08a430d95aa808b004c0008023076e005ca258ee10012000c36684910082352c01d80c11dc63b7c4fe86ef003a3b2c09a8bc7060e00e2020c001076e08b406a8e6d0c22000c455402380023b7c76881370252352c76a8177131e3ad40118ebf0c3618542048003091a1f6c10a8ea500a21c2c00080091dbe3b4409b8d4b011a03540948ed502ee3ad40118ebf131e001c36684250bda18440dd8ea503da36fc18d402380023b4476f81371a96263c003804502523b540bb8eb500ce1f5c33180231cf63b8c0c580ef051e1854009800708121094a2582651c3e5184120873c80773b7c09b81391da239b476a400d803a0004020800900760c1c01c851b001a047c76f403b8082169432b8049007600bc02b8823104a1ff43ef805500020d3c008805b008d0156000802f0c420004009805500b7000435880f909e21324288840b00d5015e00086b10082012401d802f0b4a195c2d885750aee035c28740498082015c0249060809b004c026405780ae0004890819d0d62))) (q (ReplayFast.packedGroup 5 0x1400c80030046016c02f805d002e01840038011003a015c0558c97005220fc33188a90f0e00347e5812704410076001805f00e6000401080390cc656bc00e402380b60064011801700c1008e001805d054e017c03980070042015c64b8839107e20b43968a250a1a01b4065804480430004001803900f6017402f8073002203e403c81350186013c6e1815b0ef20ffc24488bc803b01e409a8dda801717043a94009802e001c58a800713f2001c03080090c7e001c00582410dd60d3c48a808f00222b04001801d01f20084011839103660a9c8e180ec80471f143e1882d0f5e421c19585de8043001c31f81dd002a0a9c9418f4d0f59005603d8666801f000c012400b800e00244fc8061000e0d3c52d863902fa07845e087c50f8608944169087138a1772004c007002e2ab2003c0110032000c003800900e207341ff8027001e001c004800b00e207343bc80130532008c09380328017003c003800900e21bac035803d005900262f680110c7e01da003c0110c7e17b403b8011000e0764007807b004e1bac31f800900320a64333879f011a1bac035803d007d002600c800703b2003c01386eb053217b431f9129011a083c035803100a9001e0048011001e001c375801924fa07b42f690690c7e44a4047918500d6002c03780030139001e00c800680130024007804c8013003c01386410c86012c008807d001201444c78021002a3bf471980ef050d00867508ef71c5e042c077818b052500562f685ef028a010400a82611df5002600c85ed1afa01246bb820f001204a40108d7500060812007c001007218fc2f680350022003c023801903da000409a806300b2053c09b81391d423eac001885e80b300d40078011003204d4031863f0bda011c0f6805900f60124ac9866680c7019c0018fec801f004401a80010bda18fc0078019051207b40318fb3008f2dcc168804680c717b431f85ef1f0e492c1e0862e801f00d431f801900b207b4040800f00f235f40318a4b03c22afa031c63f00b201e42f682d10106011c034400f8c7e016401a85ed010e0b44023800f1b9217bc0448d8c808f01ec03e81790cce025c212400f80ea021c31f8059000201f4031802d008e230c2f781431e0e3f9c0a0800f1d6d018e031863f010600d400c81ed004e190432185ed01223ecc04d835104b245bc96480651fd502462f6863f027611cc044c08300c9021e4f48081806a00640f6863f00b21bac18b80810696026c6be807900bd02062f68b730c7e016403d802d012a199a03bc409078218b2034cdc90bde01946c64067800627c2032c3c103e90166008800100f656bc333403580b2) (q (ReplayFast.packedGroup 4 0x3b494a80850012002c00c8b19000e2aac000803900f225b4095801e800b00640024007800e07fc0094005801a17b400580051632001c0078001155600ec009c34f0025003e0058a128013002c0049295001e03b2004c0030016006458c8afb0012000401c801102690026006800b15560d3c00b8009162a00ec009d2ff1a1221fc33c89c8801f000c00c802f15f5002e006800b000200aa005c021000a003c00b8b1d00f62ac40ff800b105620d441b8787192e4cec110400b8006003c0028ab1003a005c58e85c100222c0407c800d144a177c57a81d9002600c4562811700160a9c31f80148043000c00e8005002e003c58e85c100222c0407c800d00f200e40008ab1004228942ef8af503b2086c0098117158900860028017001e2c74008807900720004558801d12421754006882b0f4620dca938c97158a18fc047401d80060044002800f160203e400b800d14be02c400e800100f200e200ec4510f02022a007c00f000200e40d5800c801f003c00185d5001200343688011002e00841a792ff0d5621fc41d8c9715fa03e400e80ed138e01fc578402180062a9400e804301d900760d9800d8022003400c805c801b005c030800d000a016a006c0030b82017c03980f9001a014c31c80a30bc620ac41b800727ee015c0008036801b) (ReplayFast.packedGroup 1 0x3001a0014368800113e2005c00d89f9133227bc4e382f8800b02cc000c0010016006400b8b1480030044001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38890 : (runProg 6 (evenMask 217) (s38890,get4 s38890 0) p38890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,Z7654,(R u1 Z3 1)⟩,⟨Z935,(R Z5089 u84 84),Z935,Z935⟩,⟨Z1760,Z5711,Z1760,Z1760⟩,⟨(R u116 Z2647 116),(R Z6905 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z166,Z3884,Z166,Z166⟩,⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1950,Z6078,Z1950,Z1950⟩,⟨(R u121 Z2951 121),Z7055,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4286 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u75 75),(R (R Z5381 u26 26) u90 90),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2186 u108 108),(R Z6546 u28 28),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3259 u125 125),(R (R Z7217 u28 28) u75 75),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4624,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1600,Z5520,Z1600,Z1600⟩,⟨(R Z2426 u43 43),(R Z6808 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3509,Z7494,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3758,Z7706,(R u65 Z22 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5130 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u107 Z1799 107),Z5773,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6927 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1992 7),(R Z6150 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z7088,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4312 u26 26) u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R Z1471 u30 30),Z5419,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2258,(R Z6686 u104 104),Z2258,Z2258⟩,⟨Z3322,(R Z7266 u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4768 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u80 80),Z5580,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2446 107),(R Z6834 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,(R (R Z7527 u28 28) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R (R Z7743 u28 28) u104 104),(R u1 Z39 1)⟩,⟨Z1076,(R Z5172 u84 84),Z1076,Z1076⟩,⟨(R Z1844 u52 52),Z5954,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2842,(R Z6967 u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R (R Z5335 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),Z6270,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z7124 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z548,Z4400,Z548,Z548⟩,⟨(R u126 Z1535 126),Z5444,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6737,Z2334,Z2334⟩,⟨Z3375,(R Z7316 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z828 1),Z4801,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),Z5616,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6858 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3862,(R (R Z7787 u104 104) u108 108),Z88⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z6026,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7012 u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4259 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5357 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6414,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7164 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨Z1580,Z5487,Z1580,Z1580⟩,⟨(R u62 Z2365 62),(R Z6761 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3451,(R (R Z7358 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z877,(R (R (R Z5057 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1739,Z5670,Z1739,Z1739⟩,⟨Z2585,Z6885,Z2585,Z2585⟩,⟨Z3656,(R Z7601 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R Z7673 u104 104),(R u1 Z7 1)⟩,⟨Z943,(R Z5102 u84 84),Z943,Z943⟩,⟨Z1764,Z5731,Z1764,Z1764⟩,⟨Z2658,(R Z6911 u75 75),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u84 84),(R Z3903 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1968,Z6098,Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z7060,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R (R Z4290 u26 26) u90 90),Z387,Z387⟩,⟨Z1439,(R (R Z5395 u26 26) u90 90),Z1439,Z1439⟩,⟨(R u107 Z2232 107),(R Z6582 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7227 u75 75),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4648,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1604,Z5525,Z1604,Z1604⟩,⟨Z2430,Z6812,Z2430,Z2430⟩,⟨Z3517,(R Z7502 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7713 u104 104),(R u65 Z27 65)⟩,⟨Z1044,(R Z5137 u84 84),Z1044,Z1044⟩,⟨Z1819,Z5817,Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z6947,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z270,Z4022,Z270,Z270⟩,⟨Z1187,(R (R Z5320 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u71 Z2016 71),(R Z6190 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z7094,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4328,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1478,Z5425,Z1478,Z1478⟩,⟨Z2262,Z6715,Z2262,Z2262⟩,⟨Z3333,(R (R Z7274 u75 75) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R (R Z4786 u26 26) u90 90),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R Z1657 u80 80),Z5591,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2459,(R Z6841 u28 28),Z2459,Z2459⟩,⟨Z3577,Z7536,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R (R Z7754 u28 28) u104 104),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z5193 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u116 Z1860 116),Z5966,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2850 u56 56),Z6985,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4187 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R (R Z5341 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6350,Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7139,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z555,Z4422,Z555,Z555⟩,⟨Z1554,Z5449,Z1554,Z1554⟩,⟨(R Z2344 u125 125),Z6742,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,(R Z7328 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),Z4825,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5642,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R Z6865 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,Z7800,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z5222,Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R Z6034 u75 75),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2938 57),(R Z7022 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4264 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z5363 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2140,(R Z6434 u108 108),Z2140,Z2140⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7178 u28 28) u75 75),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z638,Z4532,Z638,Z638⟩,⟨Z1584,Z5493,Z1584,Z1584⟩,⟨(R u126 Z2380 126),(R Z6775 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7371,Z3471,Z3471⟩⟩,⟨⟨Z909,(R (R (R Z5074 u26 26) u84 84) u90 90),Z909,Z909⟩,⟨Z1744,Z5682,Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z6890,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3672,(R Z7613 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R (R Z7678 u104 104) u108 108),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z5108 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1787 u43 43),Z5737,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2694 116),Z6919,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3947,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1149 7),Z5291,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u118 118),Z6118,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R Z7064 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4294 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5401 u26 26) u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6610 u104 104),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z7242 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4654,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5534,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6818,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z7515,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7733 u28 28),(R u65 Z31 65)⟩,⟨Z1051,(R Z5142 u84 84),Z1051,Z1051⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6953,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R (R Z4126 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨(R Z1205 u56 56),(R (R Z5326 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2022 71),(R (R Z6214 u75 75) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7100,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4342,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1487,Z5431,Z1487,Z1487⟩,⟨Z2316,Z6723,Z2316,Z2316⟩,⟨Z3351,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z4791 u26 26) u90 90),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u1 Z1666 1),Z5597,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),Z6848,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3593,(R Z7547 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,Z7769,(R u65 Z64 65)⟩,⟨Z1089,(R (R Z5197 u26 26) u90 90),Z1089,Z1089⟩,⟨Z1876,Z5986,Z1876,Z1876⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6992 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4207,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R (R Z5346 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7147 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u16 Z564 16),Z4475,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1563,Z5456,Z1563,Z1563⟩,⟨Z2348,(R Z6751 u75 75),Z2348,Z2348⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z853 65),Z4839,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5655,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6871,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,(R Z7590 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z7822,Z141⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z1928,Z6049,Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R Z7039 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4271 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5368 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2157,Z6490,Z2157,Z2157⟩,⟨(R Z3232 u64 64),(R Z7203 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4564,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1589,Z5509,Z1589,Z1589⟩,⟨(R u126 Z2391 126),Z6795,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R Z7379 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1751,Z5688,Z1751,Z1751⟩,⟨(R Z2634 u52 52),Z6894,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3690,Z7620,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,Z7698,(R u1 Z18 1)⟩,⟨Z976,(R Z5125 u84 84),Z976,Z976⟩,⟨(R Z1791 u43 43),Z5746,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2700 116),Z6923,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3988 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5302,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6134,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7084,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4306 u26 26) u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1459,(R (R Z5407 u26 26) u90 90),Z1459,Z1459⟩,⟨Z2254,(R Z6654 u104 104),Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4751 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,Z5559,Z1639,Z1639⟩,⟨(R u107 Z2439 107),(R Z6829 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,(R Z7522 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3786,(R (R Z7737 u28 28) u108 108),Z35⟩,⟨(R u117 Z1058 117),(R Z5151 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6963,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4131 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z5330 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2035,Z6245,Z2035,Z2035⟩,⟨(R u121 Z3057 121),Z7107,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4350,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1497 u125 125),Z5437,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2323,(R Z6731 u75 75),Z2323,Z2323⟩,⟨Z3357,(R Z7310 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z811,(R (R Z4797 u26 26) u90 90),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6852 u108 108),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3609,Z7554,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R Z7777 u104 104),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R (R Z5202 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1897 u53 53),Z6002,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2862 117),(R (R Z6997 u28 28) u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4251,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5352 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6398,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7158 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z4494,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1571,Z5468,Z1571,Z1571⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6757 u75 75),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3430,(R Z7349 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z864,Z4861,Z864,Z864⟩,⟨Z1734,Z5662,Z1734,Z1734⟩,⟨Z2579,(R Z6878 u108 108),Z2579,Z2579⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z161,Z3880,(R (R Z7845 u104 104) u108 108),Z161⟩,⟨(R Z1127 u118 118),Z5248,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1943,(R Z6062 u28 28),Z1943,Z1943⟩,⟨(R u57 Z2946 57),(R Z7047 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4282 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u75 75),(R (R Z5375 u26 26) u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2171,(R Z6518 u108 108),Z2171,Z2171⟩,⟨Z3254,(R Z7209 u75 75),Z3254,Z3254⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4582,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1594,Z5514,Z1594,Z1594⟩,⟨Z2409,Z6800,Z2409,Z2409⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨Z919,(R (R (R Z5083 u26 26) u84 84) u90 90),Z919,Z919⟩,⟨Z1756,Z5697,Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z6898,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3696,Z7636,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7667,(R u1 Z4 1)⟩,⟨Z938,(R Z5092 u84 84),Z938,Z938⟩,⟨Z1761,Z5715,Z1761,Z1761⟩,⟨(R u116 Z2648 116),(R Z6906 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z178,Z3885,Z178,Z178⟩,⟨(R u7 Z1137 7),Z5257,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,(R Z6082 u104 104),Z1955,Z1955⟩,⟨(R u121 Z2952 121),Z7056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4287 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1426,(R (R Z5390 u26 26) u90 90),Z1426,Z1426⟩,⟨Z2187,(R (R Z6550 u28 28) u104 104),Z2187,Z2187⟩,⟨(R Z3260 u125 125),(R Z7220 u75 75),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4627,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1601,Z5521,Z1601,Z1601⟩,⟨(R Z2427 u43 43),Z6809,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3510,Z7495,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3759,(R Z7707 u104 104),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5131 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u107 Z1805 107),Z5777,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6928 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5316 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1993 7),(R Z6154 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),Z7089,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z470,Z4316,Z470,Z470⟩,⟨(R Z1472 u30 30),Z5420,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2259,(R Z6690 u108 108),Z2259,Z2259⟩,⟨Z3323,(R (R Z7267 u75 75) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4772,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1654,Z5586,Z1654,Z1654⟩,⟨Z2451,(R Z6835 u108 108),Z2451,Z2451⟩,⟨Z3572,(R Z7530 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R Z7744 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z1077,(R Z5176 u84 84),Z1077,Z1077⟩,⟨(R u116 Z1847 116),Z5955,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2843,(R Z6972 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z308 7),(R Z4166 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1228 120),(R (R Z5338 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2054 u56 56),Z6271,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7128 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z550,Z4404,Z550,Z550⟩,⟨(R u126 Z1541 126),Z5446,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,(R Z6738 u28 28),Z2336,Z2336⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z833,Z4812,Z833,Z833⟩,⟨(R u65 Z1701 65),Z5631,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),(R Z6859 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7572,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R Z7788 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,Z5209,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z6029,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7016,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4260 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,(R (R Z5358 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R Z7166 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u14 Z605 14),Z4524,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6765,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3452,(R Z7359 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z885 u26 26),(R Z5062 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1740,Z5671,Z1740,Z1740⟩,⟨(R Z2586 u52 52),Z6887,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3661,Z7605,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R Z7674 u108 108),(R u1 Z11 1)⟩,⟨(R Z964 u84 84),(R Z5103 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2659,(R (R Z6912 u75 75) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z189,Z3914,Z189,Z189⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6102 u75 75),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),Z7061,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4291 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5396 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6586 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3293 126),(R Z7232 u75 75),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4649,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1605,Z5526,Z1605,Z1605⟩,⟨Z2431,(R Z6813 u104 104),Z2431,Z2431⟩,⟨Z3519,Z7506,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7718 u104 104),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),(R Z5138 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1820,Z5818,Z1820,Z1820⟩,⟨(R u117 Z2764 117),(R Z6949 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z285,Z4026,Z285,Z285⟩,⟨Z1193,(R (R Z5321 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u71 Z2018 71),(R Z6202 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z7096,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4330,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1481,Z5426,Z1481,Z1481⟩,⟨(R Z2264 u43 43),Z6717,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3337,(R (R Z7278 u75 75) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z4787 u26 26) u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1658 u80 80),Z5592,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u16 Z2461 16),(R Z6842 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3579,Z7539,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R (R Z7755 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1083,(R (R Z5194 u26 26) u90 90),Z1083,Z1083⟩,⟨(R (R Z1866 u104 104) u108 108),Z5974,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6986,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4191 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),(R (R Z5342 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z6358,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3106 116),(R Z7140 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u16 Z557 16),Z4440,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1557,Z5452,Z1557,Z1557⟩,⟨(R Z2345 u125 125),(R Z6743 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),Z4836,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6866,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7584 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R Z7803 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,Z5223,Z1113,Z1113⟩,⟨Z1919,Z6038,Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R Z7023 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R (R Z4266 u26 26) u90 90),Z334,Z334⟩,⟨(R Z1365 u28 28),(R (R Z5365 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2145,Z6446,Z2145,Z2145⟩,⟨Z3211,(R Z7181 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z641,Z4551,Z641,Z641⟩,⟨Z1585,Z5498,Z1585,Z1585⟩,⟨(R u126 Z2382 126),Z6776,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R Z7372 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1746,Z5685,Z1746,Z1746⟩,⟨(R Z2611 u118 118),(R Z6891 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,(R Z7614 u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R Z7688 u28 28),(R u1 Z15 1)⟩,⟨Z969,(R Z5114 u84 84),Z969,Z969⟩,⟨Z1788,Z5738,Z1788,Z1788⟩,⟨(R u116 Z2695 116),Z6920,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z194,Z3955,Z194,Z194⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6122,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7067,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4295 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1445 u84 84),(R (R Z5402 u26 26) u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6614 u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 Z3303 126),(R (R Z7243 u75 75) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z5541,Z1633,Z1633⟩,⟨Z2435,Z6821,Z2435,Z2435⟩,⟨Z3525,Z7516,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R Z7734 u28 28),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z5146 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1827,Z5830,Z1827,Z1827⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6955 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1206 u56 56),(R (R Z5327 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u71 Z2023 71),(R (R Z6218 u75 75) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z7101,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z514,Z4344,Z514,Z514⟩,⟨Z1490,Z5432,Z1490,Z1490⟩,⟨Z2318,Z6724,Z2318,Z2318⟩,⟨Z3352,Z7307,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z4792 u26 26) u90 90),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u1 Z1672 1),Z5598,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6849,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3595,(R Z7548 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R Z7771 u104 104),(R u65 Z65 65)⟩,⟨Z1092,(R (R Z5198 u26 26) u90 90),Z1092,Z1092⟩,⟨Z1893,(R Z5990 u28 28),Z1893,Z1893⟩,⟨(R u120 Z2856 120),(R Z6993 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6378,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7148 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z586,Z4486,Z586,Z586⟩,⟨Z1565,Z5457,Z1565,Z1565⟩,⟨(R u62 Z2351 62),(R Z6753 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R Z7339 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z854 65),Z4842,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z5656,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6873,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,(R Z7591 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z158,Z3877,(R (R Z7823 u104 104) u108 108),Z158⟩,⟨(R Z1124 u118 118),Z5237,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1931,Z6050,Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z7040 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4272 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5371 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2159,Z6502,Z2159,Z2159⟩,⟨(R Z3233 u64 64),(R Z7204 u75 75),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4567,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1590,Z5510,Z1590,Z1590⟩,⟨(R Z2396 u78 78),(R Z6796 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3495,(R Z7383 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1752,Z5691,Z1752,Z1752⟩,⟨(R Z2635 u52 52),Z6895,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3691,Z7622,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,Z7699,(R u65 Z19 65)⟩,⟨Z982,(R Z5126 u84 84),Z982,Z982⟩,⟨Z1792,Z5761,Z1792,Z1792⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6924,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3990,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5306,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1986 7),Z6138,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7085 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4307 u26 26) u90 90),Z440,Z440⟩,⟨Z1461,(R (R Z5410 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2255,(R Z6658 u108 108),Z2255,Z2255⟩,⟨Z3318,(R Z7259 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,Z5565,Z1641,Z1641⟩,⟨(R u107 Z2440 107),Z6831,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,(R Z7524 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨(R u117 Z1064 117),(R Z5156 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1836,Z5846,Z1836,Z1836⟩,⟨(R u62 Z2792 62),Z6964,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4136 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1217 120),(R (R Z5332 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2041,Z6262,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7112,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4380,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),Z5438,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z6732,Z2325,Z2325⟩,⟨Z3359,Z7311,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4798 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5607,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6853,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3610,Z7556,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R Z7778 u108 108),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R (R Z5203 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1899,Z6006,Z1899,Z1899⟩,⟨(R u117 Z2863 117),Z7003,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4254 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R (R Z5353 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2119 121),Z6406,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7160,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4508,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1572,Z5471,Z1572,Z1572⟩,⟨(R u62 Z2360 62),(R Z6758 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R Z7353 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z865,Z4866,Z865,Z865⟩,⟨Z1735,Z5664,Z1735,Z1735⟩,⟨(R Z2581 u52 52),(R Z6880 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3649,(R Z7596 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨(R Z1128 u118 118),Z5250,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1945,(R Z6063 u28 28),Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R (R Z7048 u75 75) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4283 u26 26) u90 90),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1390 u75 75),(R (R Z5376 u26 26) u90 90),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2180,(R Z6534 u28 28),Z2180,Z2180⟩,⟨Z3256,(R (R Z7210 u75 75) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4587,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1595,Z5515,Z1595,Z1595⟩,⟨Z2415,(R Z6801 u104 104),Z2415,Z2415⟩,⟨Z3503,(R (R Z7388 u104 104) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z922,(R (R (R Z5086 u26 26) u84 84) u90 90),Z922,Z922⟩,⟨Z1757,Z5701,Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z6900,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3707,Z7637,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,(R Z7668 u104 104),(R u1 Z5 1)⟩,⟨Z940,(R Z5097 u84 84),Z940,Z940⟩,⟨Z1762,Z5727,Z1762,Z1762⟩,⟨(R u116 Z2649 116),(R Z6909 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z6086 u108 108),Z1957,Z1957⟩,⟨(R u121 Z2953 121),(R Z7058 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4288 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R (R Z5391 u26 26) u90 90),Z1427,Z1427⟩,⟨(R Z2188 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3261 u125 125),(R Z7221 u75 75),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4628,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1602,Z5522,Z1602,Z1602⟩,⟨(R u107 Z2428 107),Z6810,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3512,(R Z7496 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7708 u108 108),(R u65 Z25 65)⟩,⟨Z1023,(R Z5132 u84 84),Z1023,Z1023⟩,⟨Z1814,Z5782,Z1814,Z1814⟩,⟨(R u117 Z2757 117),Z6931,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z247,Z4010,Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z6166,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z7090 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,Z4322,Z481,Z481⟩,⟨Z1475,Z5421,Z1475,Z1475⟩,⟨Z2260,(R Z6698 u108 108),Z2260,Z2260⟩,⟨Z3326,(R Z7272 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R Z4784 u26 26) u90 90),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1655 u80 80),Z5588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2454,(R Z6839 u28 28),Z2454,Z2454⟩,⟨Z3574,Z7533,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R Z7749 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z1079,(R Z5177 u84 84),Z1079,Z1079⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R (R Z2848 u53 53) u56 56),Z6976,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4170 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z5339 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2055 u56 56),(R Z6274 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7131 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u16 Z551 16),Z4419,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5447,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2339,Z6739,Z2339,Z2339⟩,⟨Z3384,Z7325,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),Z4813,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5636,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6863,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3615,(R Z7578 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R Z7798 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5210,Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z6030,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7017 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4262 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R (R Z5361 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2128 121),Z6426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z7167 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u14 Z609 14),Z4528,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1582,Z5489,Z1582,Z1582⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6772,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3458,Z7364,Z3458,Z3458⟩⟩,⟨⟨Z887,(R Z5067 u84 84),Z887,Z887⟩,⟨Z1741,Z5680,Z1741,Z1741⟩,⟨(R u116 Z2589 116),Z6888,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z7607 u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7675,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5105 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1768,Z5733,Z1768,Z1768⟩,⟨Z2665,(R (R Z6913 u75 75) u108 108),Z2665,Z2665⟩⟩,⟨⟨(R Z190 u84 84),Z3915,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1146 7),Z5285,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6106,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4292 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6602,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 Z3294 126),(R Z7240 u75 75),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4651,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨(R u107 Z2432 107),(R Z6814 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R Z7508 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R Z7719 u108 108),(R u65 Z29 65)⟩,⟨(R Z1047 u53 53),(R Z5140 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1822,Z5821,Z1822,Z1822⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6951,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z286,Z4030,Z286,Z286⟩,⟨Z1199,(R (R Z5322 u26 26) u90 90),Z1199,Z1199⟩,⟨(R u71 Z2019 71),(R Z6206 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4332,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1484,Z5429,Z1484,Z1484⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,⟨Z3339,(R (R Z7279 u75 75) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z4788 u26 26) u90 90),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨(R u16 Z2463 16),(R (R Z6843 u28 28) u104 104),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3589,(R Z7541 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u65 Z62 65)⟩,⟨Z1086,(R (R Z5195 u26 26) u90 90),Z1086,Z1086⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z6987 u104 104),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4192 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),(R (R Z5344 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),(R Z6362 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3115 116),(R Z7141 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u16 Z559 16),Z4469,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1558,Z5453,Z1558,Z1558⟩,⟨(R Z2346 u125 125),(R Z6744 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),Z4837,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5652,Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z6869 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7588 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R Z7804 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4269 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R (R Z5366 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2149,Z6470,Z2149,Z2149⟩,⟨Z3228,(R Z7182 u75 75),Z3228,Z3228⟩⟩,⟨⟨Z644,Z4560,Z644,Z644⟩,⟨Z1586,Z5502,Z1586,Z1586⟩,⟨(R u126 Z2386 126),Z6793,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3475,Z7377,Z3475,Z3475⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1749,Z5686,Z1749,Z1749⟩,⟨Z2613,Z6892,Z2613,Z2613⟩,⟨Z3677,(R Z7618 u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R Z7691 u28 28),(R u1 Z16 1)⟩,⟨Z971,(R Z5117 u84 84),Z971,Z971⟩,⟨(R Z1789 u43 43),Z5741,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6921,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3978 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5297,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7082,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4296 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5403 u26 26) u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6634 u104 104),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7244 u75 75) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z5544,Z1634,Z1634⟩,⟨Z2437,Z6823,Z2437,Z2437⟩,⟨Z3528,(R Z7517 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R Z7735 u28 28),(R u65 Z33 65)⟩,⟨Z1054,(R Z5149 u84 84),Z1054,Z1054⟩,⟨Z1829,Z5838,Z1829,Z1829⟩,⟨(R (R u117 Z2771 117) u125 125),Z6958,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1207 u56 56),(R (R Z5328 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2024 u104 104),(R Z6230 u75 75),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3055 121),(R Z7102 u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4347,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1495 u125 125),Z5433,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2319,Z6725,Z2319,Z2319⟩,⟨Z3353,Z7308,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4793 u26 26) u90 90),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u1 Z1675 1),Z5600,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6850,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3596,(R Z7552 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R Z7772 u108 108),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5200 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z1894 u53 53),Z5994,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 Z2859 120),(R Z6995 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4227,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R Z5350 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6382 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4487,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1566,Z5462,Z1566,Z1566⟩,⟨(R u62 Z2354 62),(R (R Z6754 u28 28) u75 75),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z7346,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z856 65),Z4847,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨Z2560,(R (R Z6874 u104 104) u108 108),Z2560,Z2560⟩,⟨Z3644,(R (R Z7592 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3878,(R Z7827 u108 108),Z159⟩,⟨(R Z1125 u118 118),Z5246,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1934,Z6051,Z1934,Z1934⟩,⟨(R u57 Z2944 57),(R (R Z7043 u28 28) u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4274 u26 26) u90 90),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1374,(R (R Z5372 u26 26) u90 90),Z1374,Z1374⟩,⟨Z2161,Z6510,Z2161,Z2161⟩,⟨(R Z3234 u64 64),(R (R Z7205 u28 28) u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z650 u78 78),Z4568,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1591,Z5511,Z1591,Z1591⟩,⟨Z2401,Z6798,Z2401,Z2401⟩,⟨Z3498,(R Z7384 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5081 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1753,Z5692,Z1753,Z1753⟩,⟨(R Z2637 u52 52),(R Z6896 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3692,(R (R Z7623 u104 104) u108 108),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7700 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5127 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u107 Z1793 107),Z5767,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6925,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3992,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5313 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1987 7),Z6142,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7086,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4308 u26 26) u90 90),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1469 u30 30),(R (R Z5411 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2256,(R (R Z6674 u104 104) u108 108),Z2256,Z2256⟩,⟨Z3319,(R (R Z7261 u75 75) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),(R Z4755 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,Z5571,Z1643,Z1643⟩,⟨Z2441,Z6832,Z2441,Z2441⟩,⟨Z3546,(R Z7525 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R Z7741 u28 28),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),(R Z5166 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1839 u52 52),Z5852,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2795 u53 53) u56 56),Z6965,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R (R Z5333 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2048,Z6266,Z2048,Z2048⟩,⟨(R u121 Z3059 121),Z7122,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4391,Z546,Z546⟩,⟨(R Z1499 u125 125),Z5441,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2326,Z6734,Z2326,Z2326⟩,⟨Z3372,Z7313,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),Z4799,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z6856,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3611,(R (R Z7557 u104 104) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R Z7782 u104 104),(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R (R Z5206 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1900 117),(R Z6010 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2864 117),Z7010,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4255 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5355 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z7162,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4510,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1574,Z5472,Z1574,Z1574⟩,⟨(R u62 Z2362 62),(R (R Z6759 u75 75) u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,(R Z7355 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z868,Z4877,Z868,Z868⟩,⟨Z1737,Z5665,Z1737,Z1737⟩,⟨(R Z2582 u52 52),Z6882,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨(R u57 Z2948 57),(R (R Z7049 u75 75) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4284 u26 26) u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1391 u75 75),(R (R Z5377 u26 26) u90 90),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2183 u108 108),(R Z6538 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3257,(R (R Z7211 u75 75) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4588,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1597,Z5516,Z1597,Z1597⟩,⟨Z2417,(R Z6802 u108 108),Z2417,Z2417⟩,⟨Z3505,(R Z7394 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z924,(R (R (R Z5087 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z1758,Z5707,Z1758,Z1758⟩,⟨(R u116 Z2645 116),(R Z6901 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3708,(R Z7639 u108 108),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R Z7669 u108 108),(R u1 Z6 1)⟩,⟨Z942,(R Z5101 u84 84),Z942,Z942⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨Z2655,(R Z6910 u75 75),Z2655,Z2655⟩⟩,⟨⟨Z185,Z3895,Z185,Z185⟩,⟨(R u7 Z1141 7),Z5267,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,Z6090,Z1959,Z1959⟩,⟨(R u121 Z2955 121),Z7059,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4289 u26 26) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1430,(R (R Z5392 u26 26) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6578,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3291 126),(R (R Z7223 u75 75) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z705,Z4647,Z705,Z705⟩,⟨Z1603,Z5524,Z1603,Z1603⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3515,(R Z7497 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,Z7712,(R u65 Z26 65)⟩,⟨Z1028,(R Z5136 u84 84),Z1028,Z1028⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u117 Z2758 117),Z6946,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u14 Z267 14),Z4011,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1182,(R (R Z5319 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z6178 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7091 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4324,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,Z5424,Z1476,Z1476⟩,⟨Z2261,Z6713,Z2261,Z2261⟩,⟨Z3328,(R (R Z7273 u75 75) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R Z4785 u26 26) u90 90),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R Z1656 u80 80),Z5590,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2458 16),(R Z6840 u28 28),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3575,(R Z7534 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R (R Z7750 u28 28) u108 108),(R u1 Z43 1)⟩,⟨Z1080,(R Z5185 u84 84),Z1080,Z1080⟩,⟨(R u116 Z1854 116),(R Z5962 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6978 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4172 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5340 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2056 u56 56),(R Z6278 u108 108),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7133 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u16 Z553 16),Z4421,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1553,Z5448,Z1553,Z1553⟩,⟨(R Z2342 u125 125),Z6741,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,Z7326,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),Z4814,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5637,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R Z6864 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,Z7581,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R Z7799 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨(R u117 Z1911 117),Z6031,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7018 u108 108),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4263 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5362 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z6430 u104 104),Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7174 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z625,Z4531,Z625,Z625⟩,⟨Z1583,Z5492,Z1583,Z1583⟩,⟨(R u126 Z2377 126),Z6773,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,Z7370,Z3469,Z3469⟩⟩,⟨⟨Z897,(R (R (R Z5073 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨Z1743,Z5681,Z1743,Z1743⟩,⟨(R u116 Z2590 116),Z6889,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3670,(R Z7608 u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,Z7677,(R u1 Z13 1)⟩,⟨(R Z967 u84 84),(R Z5107 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1771,Z5736,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6918,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R Z191 u84 84),Z3918,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1148 7),Z5290,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6114,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7063 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4293 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1443 u90 90),(R (R Z5398 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6606,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7241 u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4652,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u16 Z1614 16),Z5531,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2433 107),Z6815,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,(R Z7512 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R (R Z7723 u104 104) u108 108),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),(R Z5141 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1823,Z5823,Z1823,Z1823⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6952,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,⟨Z1203,(R (R Z5325 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u71 Z2021 71),(R Z6210 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3045 121),Z7099,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4340,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1485,Z5430,Z1485,Z1485⟩,⟨Z2310,Z6720,Z2310,Z2310⟩,⟨Z3341,(R Z7282 u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R Z4789 u26 26) u90 90),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u1 Z1663 1),Z5596,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u16 Z2472 16),(R (R Z6844 u28 28) u108 108),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3591,(R Z7542 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R (R Z7762 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5196 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1873,Z5982,Z1873,Z1873⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6988 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4200,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),(R (R Z5345 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2093 57),Z6366,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3120 u108 108),Z7146,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z561,Z4474,Z561,Z561⟩,⟨Z1560,Z5454,Z1560,Z1560⟩,⟨(R Z2347 u125 125),(R Z6750 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7336,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),Z4838,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5653,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z6870 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R Z7589 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R (R Z7808 u104 104) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z5235,Z1116,Z1116⟩,⟨Z1925,Z6047,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R (R Z7027 u104 104) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4270 u26 26) u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1368,(R (R Z5367 u26 26) u90 90),Z1368,Z1368⟩,⟨Z2151,(R Z6478 u108 108),Z2151,Z2151⟩,⟨Z3231,(R (R Z7184 u75 75) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z646 u78 78),Z4562,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1588,Z5508,Z1588,Z1588⟩,⟨(R u126 Z2388 126),Z6794,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3477,(R Z7378 u104 104),Z3477,Z3477⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1750,Z5687,Z1750,Z1750⟩,⟨Z2632,Z6893,Z2632,Z2632⟩,⟨Z3689,(R Z7619 u108 108),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R (R Z7693 u28 28) u108 108),(R u1 Z17 1)⟩,⟨Z973,(R Z5120 u84 84),Z973,Z973⟩,⟨(R Z1790 u43 43),Z5742,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6922 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3986 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7083,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4305 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5406 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2253,(R Z6638 u108 108),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7251 u28 28) u75 75),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4692,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z5550,Z1637,Z1637⟩,⟨(R u107 Z2438 107),Z6828,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,(R Z7518 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R (R Z7736 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),(R Z5150 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1831,Z5842,Z1831,Z1831⟩,⟨(R u62 Z2789 62),(R Z6961 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,(R Z4130 u84 84),Z296,Z296⟩,⟨Z1210,(R (R Z5329 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2031,Z6238,Z2031,Z2031⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7103 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4348,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1496 u125 125),Z5436,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2320,(R Z6726 u104 104),Z2320,Z2320⟩,⟨Z3355,Z7309,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4794 u26 26) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6851 u104 104),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3608,(R Z7553 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7776,(R u65 Z67 65)⟩,⟨(R Z1097 u30 30),(R (R Z5201 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1895 u53 53),Z5998,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 Z2860 120),(R (R Z6996 u28 28) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4231,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R (R Z5351 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z6386 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3181 62),(R Z7154 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4488,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1569,Z5466,Z1569,Z1569⟩,⟨(R u62 Z2356 62),(R Z6755 u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z7347,Z3428,Z3428⟩⟩,⟨⟨Z859,Z4848,Z859,Z859⟩,⟨Z1732,Z5661,Z1732,Z1732⟩,⟨Z2566,(R Z6875 u104 104),Z2566,Z2566⟩,⟨Z3645,(R (R Z7593 u28 28) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z160,Z3879,(R Z7834 u104 104),Z160⟩,⟨(R Z1126 u118 118),Z5247,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1937,Z6059,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z7044 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4275 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R (R Z5374 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2162,(R Z6514 u104 104),Z2162,Z2162⟩,⟨(R Z3235 u64 64),(R Z7208 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z651,Z4570,Z651,Z651⟩,⟨Z1592,Z5513,Z1592,Z1592⟩,⟨Z2404,Z6799,Z2404,Z2404⟩,⟨Z3500,Z7385,Z3500,Z3500⟩⟩,⟨⟨Z917,(R (R (R Z5082 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨Z1755,Z5696,Z1755,Z1755⟩,⟨(R Z2638 u52 52),(R Z6897 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3694,(R Z7633 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,Z7705,(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5128 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u107 Z1796 107),Z5772,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2706 116),Z6926,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3997,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1990 7),Z6146,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7087,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4311 u26 26) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1470 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2257,(R Z6678 u104 104),Z2257,Z2257⟩,⟨Z3321,(R Z7265 u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),(R Z4761 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,Z5576,Z1650,Z1650⟩,⟨(R u107 Z2444 107),Z6833,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3547,(R (R Z7526 u28 28) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3792,(R Z7742 u28 28),(R u1 Z38 1)⟩,⟨Z1070,(R Z5171 u84 84),Z1070,Z1070⟩,⟨(R Z1842 u52 52),Z5856,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2825,(R Z6966 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),(R (R Z5334 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2052,Z6269,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7123 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u16 Z547 16),Z4399,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u126 Z1530 126),Z5443,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,Z6735,Z2330,Z2330⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z823 1),Z4800,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6857,Z2507,Z2507⟩,⟨Z3612,(R Z7558 u104 104),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R Z7783 u108 108),(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R (R Z5207 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1902,(R Z6014 u108 108),Z1902,Z1902⟩,⟨(R u117 Z2865 117),(R Z7011 u104 104),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4258 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1353,(R (R Z5356 u26 26) u90 90),Z1353,Z1353⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6411 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3202 126),(R (R Z7163 u104 104) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4511,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1579,Z5482,Z1579,Z1579⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6760 u75 75) u108 108),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3449,(R Z7356 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z876,Z4887,Z876,Z876⟩,⟨Z1738,Z5666,Z1738,Z1738⟩,⟨(R Z2584 u52 52),(R Z6884 u75 75),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3654,(R Z7600 u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R u7 Z1132 7),Z5252,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1949,Z6074,Z1949,Z1949⟩,⟨(R u121 Z2949 121),Z7054,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4285 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u75 75),(R (R Z5380 u26 26) u90 90),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R Z2185 u108 108),(R Z6542 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3258 u125 125),(R Z7212 u75 75),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u14 Z657 14),Z4623,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1598,Z5519,Z1598,Z1598⟩,⟨(R Z2423 u43 43),Z6805,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z926,(R Z5088 u84 84),Z926,Z926⟩,⟨Z1759,Z5710,Z1759,Z1759⟩,⟨(R u116 Z2646 116),(R Z6903 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,(R Z7646 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38890 ok38890)
