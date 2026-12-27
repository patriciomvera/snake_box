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
private def s31613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085067) (lf 57349) (lf 57349)) (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710733) (lf 6493920521460625080328) (lf 59928551710733) (lf 59928551710733)) (lf 811059)) (node (node (lf 1663115) (lf 1117012563684425818) (lf 1663115) (lf 1663115)) (node (lf 837769598262853778) (lf 8265096210403906191418) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102762974726248130400632852) (lf 693631313797922828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140203773386943)) (node (node (lf 116558434312324) (lf 981886979388424232) (lf 116558434312324) (lf 116558434312324)) (node (lf 140200686117051) (lf 8486529206778466173004) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008927827197329612) (lf 855785094605422618) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3522861)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 134700107235348) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012120989734) (lf 909834889216999492) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293535))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 7527136373262611120182) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 747672310303211528) (lf 1695823) (lf 1695823)) (lf 958549)) (node (node (lf 647215) (lf 116558433779736) (lf 647215) (lf 647215)) (node (lf 12819292327) (lf 8043699256020504772672) (lf 12819292327) (lf 12819292327)) (node (lf 135254830104774) (lf 909828289194442764) (lf 135254830104774) (lf 135254830104774)) (lf 3195139)) (node (node (lf 10268876937) (lf 1144026463994478632) (lf 10268876937) (lf 10268876937)) (node (lf 9371810785588751483038) (lf 9372063002007264231514) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202833862863) (lf 101166076264484) (lf 140202833862863) (lf 140202833862863)) (lf 3277119)) (node (node (lf 88255274378863047984037892) (lf 105565599039546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1103478676869480486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 999903577189777470) (lf 2040037) (lf 2040037)) (lf 3424615))) (node (node (node (lf 13221568645) (lf 17046683659) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 9150503894947532996662) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7305793433487435923464) (lf 16040845519) (lf 16040845519)) (lf 17114783927)) (node (node (lf 3288473613) (lf 9150503878454858579992) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 9150503904843137646664) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 6125057704176870785044) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 221205) (lf 116559775957036) (lf 221205) (lf 221205)) (node (lf 1153027620231119024) (lf 1103490769484300296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101313244) (lf 101166210482214) (lf 15101313244) (lf 15101313244)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 126456722931776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 134701986283568) (lf 48933166964745) (lf 48933166964745)) (lf 7315497005) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 1116998270033264704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681310224) (lf 7822284280641524072506) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107586579) (lf 7231790286609372577804) (lf 6107586579) (lf 6107586579)) (lf 2105589)) (node (node (lf 14161191059) (lf 14227767336) (lf 14161191059) (lf 14161191059)) (node (lf 12685107373) (lf 9150611991234194735176) (lf 12685107373) (lf 12685107373)) (node (lf 6510321755) (lf 7453367392674450538516) (lf 6510321755) (lf 6510321755)) (lf 3277089)) (node (node (lf 1826975) (lf 7379562415175108132908) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 1103489670241091596) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 891813893100847152) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175202411205714526218) (lf 134703731048522) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17114718439) (lf 3408255)))) (node (node (node (node (lf 548871) (lf 1026915279751708683) (lf 548871) (lf 548871)) (node (lf 11068532859376786292772) (lf 136354877866086) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344237589254090412032012) (lf 6493947543058389352456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007267)) (node (node (lf 95117487743109) (lf 1144039658134208523) (lf 95117487743109) (lf 95117487743109)) (node (lf 1396180759832092722) (lf 9371954898024021098554) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1098999269653364932) (lf 6272631652368769122316) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1153061708313116862)) (node (node (lf 1302681) (lf 1116998268757737512) (lf 1302681) (lf 1302681)) (node (lf 140200686117039) (lf 8265123246295321624660) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364451407) (lf 909811792493494298) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 11476983971) (lf 9371981911925203976236) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 134700509823002) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 108863999901766) (lf 16040911047) (lf 16040911047)) (lf 3408225))) (node (node (node (lf 1089541) (lf 15033171975) (lf 1089541) (lf 1089541)) (node (lf 846773498580074636) (lf 8486367065097252634678) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 7231916385199915925512) (lf 7449747535) (lf 7449747535)) (lf 2023543)) (node (node (lf 1433745) (lf 126454038577176) (lf 1433745) (lf 1433745)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 909804095912099852) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 101165338624136) (lf 1026940568519524392) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592305) (lf 9371981940512506298464) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 882795692287361060) (lf 14967070879) (lf 14967070879)) (lf 3375425)) (node (node (lf 125355869642914) (lf 119859250413626) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512067) (lf 1103490771497566246) (lf 13490512067) (lf 13490512067)) (node (lf 136354878750920) (lf 107758045757508) (lf 136354878750920) (lf 136354878750920)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 981884783653765174) (lf 11074183301) (lf 11074183301)) (node (lf 11745452199) (lf 9371900852629469298742) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 891787498916200456) (lf 53331750395977) (lf 53331750395977)) (lf 2039929)) (node (node (lf 5435957257) (lf 8412697165899917639704) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559979) (lf 8412670170690432434248) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610379350219) (lf 7231862348601457147924) (lf 122610379350219) (lf 122610379350219)) (lf 3244303)) (node (node (lf 1279072873453092876) (lf 126455380754476) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5033730115) (lf 1103503963624030216) (lf 5033730115) (lf 5033730115)) (node (lf 17181712604) (lf 855775194034716710) (lf 17181712604) (lf 17181712604)) (lf 3195211)) (node (node (lf 126456052375714) (lf 116561655005256) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852041) (lf 134703463465030) (lf 48933703852041) (lf 48933703852041)) (lf 69826438291503) (lf 3539321))) (node (node (node (lf 900803498022609028) (lf 1008916274136809483) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 106114751766673) (lf 8486367067296275890234) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 666609716570521612) (lf 14295916691) (lf 14295916691)) (lf 2007229)) (node (node (lf 12013756563) (lf 15435874344) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 8265096220299510841420) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 909808493958610964) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 532505) (lf 7822320301741961707564) (lf 532505) (lf 532505)) (node (lf 55531042086981) (lf 134699570364428) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 882802289357127728) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539285)) (node (node (lf 11745468587) (lf 125358553464916) (lf 11745468587) (lf 11745468587)) (node (lf 13893214411) (lf 134705073340504) (lf 13893214411) (lf 13893214411)) (lf 2105583) (lf 83565568262155)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 7527109351664846848054) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 7231862342004387381256) (lf 112713566560397) (lf 112713566560397)) (lf 2023635)) (node (node (lf 774698310208405636) (lf 864774695634141208) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957927) (lf 7822320312737077985344) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 828753600296828940) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249067201)) (node (node (lf 1499283) (lf 1008916274136809512) (lf 1499283) (lf 1499283)) (node (lf 140200551866551) (lf 9150611997831264501844) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357382577569822) (lf 747687703466000420) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473719)) (node (node (lf 15235113123) (lf 112162400469046) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 1103486373316771876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 122058139484240) (lf 15503777959) (lf 15503777959)) (lf 3375461))) (node (node (node (lf 4630585349) (lf 15301640203) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 8043681236124437119030) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 882806691161735176) (lf 6375989319) (lf 6375989319)) (lf 8523800679)) (node (node (lf 1695883) (lf 9150449835259330035736) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 9371954901322555981888) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287234073) (lf 6272586620770541846548) (lf 53332287234073) (lf 53332287234073)) (lf 3383707)) (node (node (lf 120407194820755) (lf 1117015860944044072) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389105) (lf 630578722877046792) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 90165859713060) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 125355869642884) (lf 136351925076026) (lf 125355869642884) (lf 125355869642884)) (node (lf 15503843527) (lf 1103503965637296166) (lf 15503843527) (lf 15503843527)) (lf 15235375275) (lf 3482023))) (node (node (node (lf 319495) (lf 1144014370239397942) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 8486511180285328752694) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 1071931485487562760) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 206716307144792)) (node (node (lf 9731940489) (lf 918828887084204072) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 8412697192288196706376) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 738671708655091732) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 778271) (lf 7084369473998944649260) (lf 778271) (lf 778271)) (node (lf 14161584323) (lf 1103472078054785036) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 882796792335859750) (lf 1876195) (lf 1876195)) (lf 3490125)) (node (node (lf 22542605918217) (lf 126457259802696) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 134705074077790) (lf 13490512069) (lf 13490512069)) (lf 13503584176538181550126) (lf 3391869))) (node (node (node (lf 1138699) (lf 1026932871938015243) (lf 1138699) (lf 1138699)) (node (lf 864788446912544912) (lf 7822320309438543102010) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 6125012663782550487052) (lf 14698569923) (lf 14698569923)) (lf 69826975227999)) (node (node (lf 5704425477) (lf 864791188308672552) (lf 5704425477) (lf 5704425477)) (node (lf 69823216705591) (lf 9371900864724097204300) (lf 69823216705591) (lf 69823216705591)) (node (lf 761941) (lf 6125057707475405668378) (lf 761941) (lf 761941)) (lf 3326247)) (node (node (lf 794689) (lf 9150485875051465343020) (lf 794689) (lf 794689)) (node (lf 97926681115943860034904068) (lf 1103472078591655956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789605) (lf 96762929479728) (lf 15369789605) (lf 15369789605)) (lf 3359067)) (node (node (lf 12550758563) (lf 123159932829786) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 6051162634893771505672) (lf 13893198019) (lf 13893198019)) (lf 1007735) (lf 954846689523597323)))) (node (node (node (node (lf 1597573) (lf 13422911560) (lf 1597573) (lf 1597573)) (node (lf 103915460059277) (lf 8486340043499488362550) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713499443340) (lf 828753600028393480) (lf 112713499443340) (lf 112713499443340)) (lf 1728691)) (node (node (lf 918828891447050372) (lf 102264782405656) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 8486403099391829803072) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 765688908372852748) (lf 16577716423) (lf 16577716423)) (lf 2105569)) (node (node (lf 1677893641) (lf 981896874993221672) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833759) (lf 8486511200076538052698) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 792723699739787300) (lf 123710025195679) (lf 123710025195679)) (lf 3440955)) (node (node (lf 55528088969251) (lf 125356540198966) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167501956) (lf 134701180911652) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023753) (lf 882809986475393086) (lf 15504023753) (lf 15504023753)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 15436177510) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 9150485880549023481910) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 7231979435594699227144) (lf 14966972619) (lf 14966972619)) (lf 2040055)) (node (node (lf 927837191354318986) (lf 9150485864056349065240) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261784) (lf 7822338331533634011208) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691900407449987383320) (lf 7305604288900155785236) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260681)) (node (node (lf 981871590588432522) (lf 102266124582956) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305118384) (lf 1103478674856214536) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510338129) (lf 855785095410728998) (lf 6510338129) (lf 6510338129)) (lf 3162439)) (node (node (lf 56628003282983) (lf 116561118134336) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 1103486374122078256) (lf 48933166964805) (lf 48933166964805)) (lf 15168258218) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 900825483422728199) (lf 40133852274697) (lf 40133852274697)) (node (lf 35737416605737) (lf 9371981917422762115126) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 6272559594774731063308) (lf 6107603027) (lf 6107603027)) (lf 1007675)) (node (node (lf 1204243) (lf 12482723880) (lf 1204243) (lf 1204243)) (node (lf 855787295844221082) (lf 8412724213885960978504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 828753600833699860) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391773)) (node (node (lf 1302683) (lf 7084387488397454164012) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 792710508485935116) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 999890383050244134) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 1333088032240467976) (lf 119860458373196) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 110514207752328) (lf 134703328395332) (lf 110514207752328) (lf 110514207752328)) (lf 1958063) (lf 3506557))) (node (node (node (lf 614411) (lf 1144030862041055243) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 9150485882748046737466) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 7010456379322219577356) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902398014)) (node (node (lf 954846693886673028) (lf 1144014369366392872) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 96114251522628260181950494) (lf 8412724216084984234060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 828753601236353050) (lf 14832853197) (lf 14832853197)) (lf 3195179)) (node (node (lf 2617548835) (lf 8265096202707324796972) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 1103489670777962516) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 104465953325118) (lf 61029808136231) (lf 61029808136231)) (lf 3539291)) (node (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 630578719991365640) (lf 1679437) (lf 1679437)) (lf 1007715) (lf 1138728))))) (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 59926672416781) (lf 126459138850916) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 666607517547266056) (lf 44535388872717) (lf 44535388872717)) (lf 679987)) (node (node (lf 1155085) (lf 1144034160575987723) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9371900854828492554298) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 693631314334793740) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153061708850118878)) (node (node (lf 12282175635) (lf 1144016568389681192) (lf 12282175635) (lf 12282175635)) (node (lf 106115691372719) (lf 9150611993433217990732) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 101165405241370) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 11476967587) (lf 9371954890327439704108) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 1103503964429336596) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 107764488208452) (lf 16040911075) (lf 16040911075)) (lf 3318163))) (node (node (node (lf 1597587) (lf 14228217940) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 7822284278442500816950) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 747672310840082440) (lf 5436465227) (lf 5436465227)) (lf 2040053)) (node (node (lf 81605370723245044590002182) (lf 119856968712216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577454263) (lf 9150503900445091135552) (lf 16577454263) (lf 16577454263)) (node (lf 53332287332425) (lf 101164465651724) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 12416393365) (lf 981901273039798312) (lf 12416393365) (lf 12416393365)) (node (lf 9371810785588483047582) (lf 8486529217773582450784) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862815) (lf 101166076330020) (lf 140202833862815) (lf 140202833862815)) (lf 3309887)) (node (node (lf 125905692565667) (lf 109963645616186) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 134702523793446) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876169) (lf 999903577189843006) (lf 1876169) (lf 1876169)) (lf 3457383))) (node (node (node (lf 10000375941) (lf 17046790270) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 8265096208204882935862) (lf 11879702695) (lf 11879702695)) (node (lf 1071978770998051014) (lf 882780299124572168) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023655)) (node (node (lf 5435957261) (lf 8265096191712208519192) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 9371864833728054919240) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 6493992585651732906004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 221197) (lf 119858310889516) (lf 221197) (lf 221197)) (node (lf 1153027620096901296) (lf 1103492968507588616) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589668572) (lf 101166210547750) (lf 140752589668572) (lf 140752589668572)) (lf 3342663)) (node (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1103503966308384816) (lf 48933703852101) (lf 48933703852101)) (lf 1639370194458083372) (lf 3449251))) (node (node (node (lf 79791760605869320014209030) (lf 1144019867797536832) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 106114751783085) (lf 8043645209526441345082) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 7305577262904345001996) (lf 1745107) (lf 1745107)) (lf 2105565)) (node (node (lf 1269907) (lf 14630469672) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 9371972920119112007752) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 882786896194338836) (lf 6241869909) (lf 6241869909)) (lf 3326241)) (node (node (lf 14966841503) (lf 7527136367765052981292) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 1103490769752735756) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162520133) (lf 101166881570864) (lf 59930162520133) (lf 59930162520133)) (lf 3424597)) (node (node (lf 10994466657705893576714) (lf 139651667968076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175256455500821782538) (lf 16442392656) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16040911055) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1144008871808172043) (lf 286731) (lf 286731)) (node (lf 11068532859376786292748) (lf 139653412798566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939107644646129676) (lf 828747002958528520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2007251)) (node (node (lf 112709673787525) (lf 1117019160754192486) (lf 112709673787525) (lf 112709673787525)) (node (lf 1396180759362289702) (lf 9371972912422530613306) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1098999269653364884) (lf 828752500785184780) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249067257)) (node (node (lf 1499289) (lf 1144019866924613672) (lf 1499289) (lf 1499289)) (node (lf 140200686117023) (lf 9371927890719907987540) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451359) (lf 84668301574170) (lf 69825364451359) (lf 69825364451359)) (lf 3359031)) (node (node (lf 12013854883) (lf 102266795671606) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 1103473179177041956) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 111063023091786) (lf 16040911015) (lf 16040911015)) (lf 3440993))) (node (node (node (lf 872488965) (lf 15033171979) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 9150449851752004452406) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 792708306576998408) (lf 5302214727) (lf 5302214727)) (lf 8523817079)) (node (node (lf 1695889) (lf 136349643374616) (lf 1695889) (lf 1695889)) (node (lf 136901614297241) (lf 9371900858127027437632) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 76971720179724) (lf 48933972287513) (lf 48933972287513)) (lf 3449251)) (node (node (lf 1269787) (lf 1144034160575987752) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 9372063005305799114848) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 882795692824231972) (lf 17114587343) (lf 17114587343)) (lf 3408193)) (node (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 1103492970520854566) (lf 13893181639) (lf 13893181639)) (node (lf 16040878283) (lf 108857557385286) (lf 16040878283) (lf 16040878283)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 1008906381418037302) (lf 13221666949) (lf 13221666949)) (node (lf 12819226795) (lf 8412697182392592056374) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 74772696924168) (lf 53331750363153) (lf 53331750363153)) (lf 1693419988264583256)) (node (node (lf 401425) (lf 9150593950447406153752) (lf 401425) (lf 401425)) (node (lf 103916399648939) (lf 9150539933640156676168) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350171) (lf 7305649324896429572116) (lf 122610379350171) (lf 122610379350171)) (lf 3260687)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1103512759717183496) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 855775194571587622) (lf 1859683) (lf 1859683)) (lf 3342667)) (node (node (lf 126456052433063) (lf 119860189937736) (lf 126456052433063) (lf 126456052433063)) (node (lf 12101460473106039095364) (lf 134703731900490) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1648378493358686254) (lf 3187075))) (node (node (node (lf 109960827576452) (lf 1008916277022687304) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460909) (lf 9150449853951027707962) (lf 12953460909) (lf 12953460909)) (node (lf 1794259) (lf 8191020978444014092300) (lf 1794259) (lf 1794259)) (lf 1810621)) (node (node (lf 14161240211) (lf 16643981352) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 8412670172889455689804) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 81369766690836) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 794649) (lf 8043681230626878980140) (lf 794649) (lf 794649)) (node (lf 97926090784102505085681668) (lf 1103503963892465676) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076771388835266596) (lf 882802289893998640) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178841)) (node (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 134706147213400) (lf 120410282221763) (lf 120410282221763)) (lf 1958065) (lf 774702701744422923)))) (node (node (node (node (lf 1138821) (lf 12483387450) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 7822257256844736544822) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793849485) (lf 7305649318299359805448) (lf 121509793849485) (lf 121509793849485)) (lf 2023603)) (node (node (lf 918813498284261508) (lf 1008889885857480728) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416639155) (lf 8043681241621995257920) (lf 12416639155) (lf 12416639155)) (node (lf 14967005383) (lf 7231871351402665394188) (lf 14967005383) (lf 14967005383)) (lf 2105593)) (node (node (lf 1499295) (lf 1117002666804314152) (lf 1499295) (lf 1499295)) (node (lf 140200551866543) (lf 9371981933915436531796) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321435) (lf 747687704002871332) (lf 15101321435) (lf 15101321435)) (lf 3522871)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1103489671851704356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 130854232637520) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 15301959780) (lf 2483134469) (lf 2483134469)) (node (lf 7449485359) (lf 8265042165009354391606) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 891813890416492552) (lf 7449731143) (lf 7449731143)) (lf 8523800631)) (node (node (lf 1433759) (lf 7527172385566955733016) (lf 1433759) (lf 1433759)) (node (lf 1116998273120780440) (lf 9371972915721065496640) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 66526963769369) (lf 828747003763834900) (lf 66526963769369) (lf 66526963769369)) (lf 3178761)) (node (node (lf 120409073901723) (lf 1144037459110920232) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744817) (lf 1103463281693196296) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338141) (lf 828755801064947750) (lf 6510338141) (lf 6510338141)) (lf 3178821)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278210) (lf 1103512761730449446) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15973761226) (lf 3391859))) (node (node (node (lf 581639) (lf 1008908580441292858) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 9150593966940080570422) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 5682263784414951669772) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1153058410315284664)) (node (node (lf 11879456909) (lf 1026915279751708712) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 8486484168583169130568) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 8191093040436098662420) (lf 120410684874907) (lf 120410684874907)) (lf 3277083)) (node (node (lf 4228112411) (lf 7379517379178834346028) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 738667312957390860) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 891803991053746214) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 134702925742142) (lf 110514274869385) (lf 110514274869385)) (lf 1958119) (lf 3416479))) (node (node (node (lf 106507) (lf 1144026463994478603) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 8043681238323460374586) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 6272586616372495335436) (lf 14698569875) (lf 14698569875)) (lf 69826438225983)) (node (node (lf 117108257235091) (lf 954863182198259752) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823216705567) (lf 8486484170782192386124) (lf 69823216705567) (lf 69823216705567)) (node (lf 761933) (lf 6272631660065350516762) (lf 761933) (lf 761933)) (lf 3408169)) (node (node (lf 6510092313) (lf 9371846803936382615596) (lf 6510092313) (lf 6510092313)) (node (lf 112713432342723) (lf 1103473178103300116) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369543845) (lf 999895880608383024) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 6862972516324592599178) (lf 125358956118106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 6124949611188743929864) (lf 14698537163) (lf 14698537163)) (lf 974947) (lf 1026904284635267083)))) (node (node (node (node (lf 1204363) (lf 13690830855) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 9150422830154240180278) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027404) (lf 7010510420318724866056) (lf 120960038027404) (lf 120960038027404)) (lf 1108019663920054450)) (node (node (lf 385041) (lf 105563317338136) (lf 385041) (lf 385041)) (node (lf 12416639143) (lf 9150485886046581620800) (lf 12416639143) (lf 12416639143)) (node (lf 1827015) (lf 828759097855049740) (lf 1827015) (lf 1827015)) (lf 2105537)) (node (node (lf 5972893717) (lf 1008918473160097832) (lf 5972893717) (lf 5972893717)) (node (lf 7084410014100092207262) (lf 9150593986731289870426) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321423) (lf 792723700276658212) (lf 15101321423) (lf 15101321423)) (lf 3506491)) (node (node (lf 24741763391493) (lf 126456051843126) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 134701180977188) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 891817185193279550) (lf 2040039) (lf 2040039)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 16643981319) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 9371846809433940754486) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7305766411889671651336) (lf 16040714443) (lf 16040714443)) (lf 16712130743)) (node (node (lf 1187857) (lf 9371846792941266337816) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 8043699260418551283784) (lf 1531963) (lf 1531963)) (node (lf 103972048137830297449857048) (lf 693635711844433940) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3293449)) (node (node (lf 981886983952621706) (lf 105564659515436) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9445602264933595545776) (lf 134702523547656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510288977) (lf 882806693175001126) (lf 6510288977) (lf 6510288977)) (lf 3211591)) (node (node (lf 56628540153895) (lf 119859653066816) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 1103490772168654896) (lf 40136939708425) (lf 40136939708425)) (lf 130857051963562) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 981890281211904064) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416572945) (lf 9372062982216054931510) (lf 35737416572945) (lf 35737416572945)) (node (lf 5704933443) (lf 6493920523659648335884) (lf 5704933443) (lf 5704933443)) (lf 1007725)) (node (node (lf 1220755) (lf 12885426216) (lf 1220755) (lf 1220755)) (node (lf 855787295844155546) (lf 8486511190180933402696) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 765693306419363860) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522845)) (node (node (lf 12819095707) (lf 7379535393577343860780) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 101164465954828) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 828759099868315690) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 1333091880732508168) (lf 123158993305676) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1663051) (lf 134703328460868) (lf 1663051) (lf 1663051)) (lf 17114718439) (lf 3539325))) (node (node (node (lf 1155211) (lf 1008926169741606923) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 9371846811632964010042) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076821) (lf 7231817308207136849932) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544365527102)) (node (node (lf 116558434312338) (lf 864793387331960872) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691405495) (lf 8486511192379956658252) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 747682206444732442) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 2885984291) (lf 9150539918246993887276) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1103490770289606676) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 104465953390654) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162463)) (node (node (lf 59926672416811) (lf 125359358771296) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 5682263782215928414216) (lf 44535388921925) (lf 44535388921925)) (lf 1007699) (lf 105562444922920))))) (node (node (node (node (node (lf 286725) (lf 900814488306286603) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 136354743648356) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 6051225685288554807304) (lf 59928551661581) (lf 59928551661581)) (lf 111830139851395718072385586)) (node (node (lf 5167751181) (lf 1144034161448697946) (lf 5167751181) (lf 5167751181)) (node (lf 1396149973036711974) (lf 8265123232001670463546) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 102762974726248130400518164) (lf 8781343810401557757964) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153061708850118846)) (node (node (lf 1253523) (lf 954868679756480552) (lf 1253523) (lf 1253523)) (node (lf 106115691372703) (lf 9371972922318135263308) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701915) (lf 8191210137324945391642) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1103512760522489876) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007367) (lf 999906881764573252) (lf 15504007367) (lf 15504007367)) (lf 3342687))) (node (node (node (lf 1597603) (lf 14630469643) (lf 1597603) (lf 1597603)) (node (lf 846773498580123788) (lf 8265006136212335362102) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 7231889363602151653384) (lf 5436465223) (lf 5436465223)) (lf 2007269)) (node (node (lf 1187979) (lf 123155503644696) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 9371864829330008408128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 101164465717260) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 12416393353) (lf 1008922871206674472) (lf 12416393353) (lf 12416393353)) (node (lf 9371806279240076607646) (lf 9371972933313251541088) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070927) (lf 1071957877390688292) (lf 14967070927) (lf 14967070927)) (lf 3326271)) (node (node (lf 125905692565637) (lf 112162668904506) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 101166210834470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711983305) (lf 891820483728162884) (lf 16711983305) (lf 16711983305)) (lf 3539303))) (node (node (node (lf 11074117765) (lf 864791193341919286) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 8486457137089800208438) (lf 12819243183) (lf 12819243183)) (node (lf 44535523156041) (lf 882780299661443080) (lf 44535523156041) (lf 44535523156041)) (lf 16577781943)) (node (node (lf 139273) (lf 9150539907251877609496) (lf 139273) (lf 139273)) (node (lf 11585104751532957843482) (lf 8043735289215570313288) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 828752501322055700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162383)) (node (node (lf 1812111373) (lf 123156845821996) (lf 1812111373) (lf 1812111373)) (node (lf 1597507) (lf 134699301863432) (lf 1597507) (lf 1597507)) (node (lf 140752589668572) (lf 999900283486847014) (lf 140752589668572) (lf 140752589668572)) (lf 3457353)) (node (node (lf 100067236438178) (lf 139650862661696) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535120437257) (lf 134702926594110) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 954873077803057163) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 8265006138411358617658) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (lf 2105533)) (node (node (lf 1466515) (lf 15033172008) (lf 1466515) (lf 1466515)) (node (lf 105565801365676) (lf 9371981927318366765128) (lf 105565801365676) (lf 105565801365676)) (node (lf 6241869901) (lf 882786896731209748) (lf 6241869901) (lf 6241869901)) (lf 3195173)) (node (node (lf 532511) (lf 9371810775139363586092) (lf 532511) (lf 532511)) (node (lf 55530505183301) (lf 1103492968776024076) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 101166881636400) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473749)) (node (node (lf 10994520702000933650442) (lf 119860995244116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 134705073340496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911023) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 12214255627) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 139654620758136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 6125057697579801018376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007219)) (node (node (lf 112711552868493) (lf 1144050654123114616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1396180759832092710) (lf 9371981919621785370682) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1098995421161226388) (lf 7231862344203410636812) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105599)) (node (node (lf 12282224787) (lf 918844280247222312) (lf 12282224787) (lf 12282224787)) (node (lf 105015911309487) (lf 9150593983432754987092) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393756454942) (lf 999883785980477466) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 15235080355) (lf 105565330604086) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 111063023157322) (lf 16577781959) (lf 16577781959)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 15033524320) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 7527172402059630149686) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 792708307113869320) (lf 6375989323) (lf 6375989323)) (lf 8121147495)) (node (node (lf 1302667) (lf 139648178307096) (lf 1302667) (lf 1302667)) (node (lf 136902151184537) (lf 9371927879724791709760) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426865689) (lf 6051225691885624573972) (lf 66526426865689) (lf 66526426865689)) (lf 3514795)) (node (node (lf 6107389979) (lf 1026943867054456872) (lf 6107389979) (lf 6107389979)) (node (lf 106115691421881) (lf 9371981942711529554020) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587295) (lf 891802891542118436) (lf 17114587295) (lf 17114587295)) (lf 3440961)) (node (node (lf 125355399856260) (lf 125356808634426) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503794375) (lf 134701315129382) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 122052099637328) (lf 16040878251) (lf 16040878251)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 1026920777309929483) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 9371927874227233570870) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 999873890375827464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 206716307161204)) (node (node (lf 663569) (lf 9371954879332323426328) (lf 663569) (lf 663569)) (node (lf 103916399583387) (lf 9371900862525073948744) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 7453223277486374420500) (lf 121510733439179) (lf 121510733439179)) (lf 3293455)) (node (node (lf 253979) (lf 139649520484396) (lf 253979) (lf 253979)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 7305793449980110340134) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 1035927981531652258) (lf 123158724870216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101460469257547055112) (lf 16443179088) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1648386740299874350) (lf 3219847))) (node (node (node (lf 109961364447364) (lf 1117002668079775816) (lf 109961364447364) (lf 109961364447364)) (node (lf 11879686289) (lf 9371810782835944980538) (lf 11879686289) (lf 11879686289)) (node (lf 1728707) (lf 8781316788803793485836) (lf 1728707) (lf 1728707)) (lf 140753864720572)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 8486457149184428113996) (lf 69823350956087) (lf 69823350956087)) (node (lf 794717) (lf 999880487445594132) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 532497) (lf 8265042159511796252716) (lf 532497) (lf 532497)) (node (lf 97926681079912863791333380) (lf 1103512759985618956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382180388) (lf 891809488611885104) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227993)) (node (node (lf 11611234467) (lf 136353669906516) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 5460866824533992112136) (lf 13758980291) (lf 13758980291)) (lf 2105521) (lf 10201686040)))) (node (node (node (node (lf 1204357) (lf 12885426187) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8264979114614571089974) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 738665111048454152) (lf 121509793800333) (lf 121509793800333)) (lf 1859795)) (node (node (lf 7527046280383705464964) (lf 94568200896536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091751) (lf 8265042170506912530496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 747674509863337996) (lf 1827027) (lf 1827027)) (lf 17249018081)) (node (node (lf 100066162573458) (lf 1144024264971190312) (lf 100066162573458) (lf 100066162573458)) (node (lf 140200551866527) (lf 9372062998708729348180) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195727) (lf 828755800930730020) (lf 123710025195727) (lf 123710025195727)) (lf 3359035)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1103490771363348516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 7305793463174249873470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 15435874311) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8412616117599299239990) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 101164197216264) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 1695903) (lf 7822320290746845429784) (lf 1695903) (lf 1695903)) (node (lf 136351858475160) (lf 9371981922920320254016) (lf 136351858475160) (lf 136351858475160)) (node (lf 66526426767385) (lf 7010456383720266088468) (lf 66526426767385) (lf 66526426767385)) (lf 3211529)) (node (node (lf 120409073868947) (lf 1117019159478976552) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115557171377) (lf 1103472077786349576) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018385) (lf 828759099599880230) (lf 53332690018385) (lf 53332690018385)) (lf 3195205)) (node (node (lf 30239321546787) (lf 109964048269376) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646665) (lf 134702523826218) (lf 1646665) (lf 1646665)) (lf 15973761194) (lf 3424627))) (node (node (node (lf 1122313) (lf 1026922976333217803) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 9371954895824997842998) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 6051198665889813790732) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507)) (node (node (lf 11879456905) (lf 1144008871808172072) (lf 11879456905) (lf 11879456905)) (node (lf 102816351084699) (lf 9150566955237920948296) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 8781388850795878055956) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235)) (node (node (lf 6375596059) (lf 9150404810258172526636) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1103473177566429196) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 891803991590617126) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 26940786647049) (lf 139651399532616) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 134702925807678) (lf 13490512009) (lf 13490512009)) (lf 2089199) (lf 3441021))) (node (node (node (lf 221195) (lf 981901276328181844) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 8265042167208377647162) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 6493947545257412608012) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 117108257235077) (lf 1008906378532012072) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216672799) (lf 9150566957436944203852) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 6493992588950267789338) (lf 15101305051) (lf 15101305051)) (lf 3457321)) (node (node (lf 10625756967207314849808) (lf 9150503889449974857772) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 117111478853827) (lf 134702523645972) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099004218327990436) (lf 882809992917844030) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440987)) (node (node (lf 1417261) (lf 126458467762266) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 6493884492663606050824) (lf 14698504387) (lf 14698504387)) (lf 974931) (lf 94567328481320)))) (node (node (node (node (lf 1335435) (lf 13690830859) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 9371783759039157452854) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 7231871349203642138632) (lf 990904631520952460) (lf 990904631520952460)) (lf 991349)) (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (node (lf 12819292339) (lf 9371846814931498893376) (lf 12819292339) (lf 12819292339)) (node (lf 2023647) (lf 855785093665898508) (lf 2023647) (lf 2023647)) (lf 17248821441)) (node (node (lf 48929945329673) (lf 1026932871938015272) (lf 48929945329673) (lf 48929945329673)) (node (lf 9371810785588751548590) (lf 8486529214475047567450) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114603743) (lf 855785095276511268) (lf 17114603743) (lf 17114603743)) (lf 3522875)) (node (node (lf 55528357437477) (lf 136351656640566) (lf 55528357437477) (lf 55528357437477)) (node (lf 56629748359235) (lf 1103503965503078436) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892553) (lf 891817185730150462) (lf 1892553) (lf 1892553)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 16643981323) (lf 10000343173) (lf 10000343173)) (node (lf 7449468967) (lf 7822338321638029361206) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 855758701360300040) (lf 14966972615) (lf 14966972615)) (lf 17114783975)) (node (node (lf 1140957193) (lf 7822338305145354944536) (lf 1140957193) (lf 1140957193)) (node (lf 34638576115739) (lf 8265060189303468556360) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 693635712381304852) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 981886983751221386) (lf 109962706092076) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1153027620231151800) (lf 1103486371437723656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600517712) (lf 891813892429758502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227975)) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 1103492971191943216) (lf 48933703852103) (lf 48933703852103)) (lf 7315693645) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 1008911878976176192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215841098488869093392) (lf 7379562422871689527354) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 828743704692031500) (lf 5704933395) (lf 5704933395)) (lf 893021)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 9150593976835685220424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 855785094202769428) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178785)) (node (node (lf 14966579355) (lf 9150422824656682041388) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 134702523580428) (lf 15235375299) (lf 15235375299)) (node (lf 1859779) (lf 891806190613872682) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 1333091880732491784) (lf 125358016593996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 50033081294923) (lf 134703462613062) (lf 50033081294923) (lf 50033081294923)) (lf 17114718415) (lf 3359103))) (node (node (node (lf 1269899) (lf 1008926172627337306) (lf 1269899) (lf 1269899)) (node (lf 12550824099) (lf 8043699252721969889338) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 7305604284502109274124) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388959)) (node (node (lf 954846693886673028) (lf 900822184887795752) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405487) (lf 9150593979034708475980) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 6494019610548032061466) (lf 15101305037) (lf 15101305037)) (lf 3391789)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 1103492969312894996) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 1071961177267748926) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244383)) (node (node (lf 24741897609229) (lf 126458870415456) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 6051198663690790535176) (lf 44535388921869) (lf 44535388921869)) (lf 1007667) (lf 126453166161960))))) (node (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 548869) (lf 548869)) (node (lf 11068262641749675245580) (lf 139653278580836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947140) (lf 6125012661583527231496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023669)) (node (node (lf 81000834017446539126980612) (lf 1026943867054456843) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 9371927876426256826426) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 6125057699778824273932) (lf 121510330671253) (lf 121510330671253)) (lf 1153061708849987774)) (node (node (lf 12282224793) (lf 1008911876090232872) (lf 12282224793) (lf 12282224793)) (node (lf 140200686117047) (lf 9371981929517390020684) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701903) (lf 882790194729222170) (lf 69825498701903) (lf 69825498701903)) (lf 3244337)) (node (node (lf 15235063971) (lf 9371972904725949218860) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1103472078994309146) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 108863999836230) (lf 15504007335) (lf 15504007335)) (lf 3375457))) (node (node (node (lf 873787397950750852) (lf 14630871130) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846771849111306380) (lf 8412580088802280210486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 828759097586614280) (lf 6376005711) (lf 6376005711)) (lf 2007253)) (node (node (lf 1302673) (lf 125354526933016) (lf 1302673) (lf 1302673)) (node (lf 106115288719513) (lf 8265096213702441074752) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 882782498147827724) (lf 53332287332377) (lf 53332287332377)) (lf 3318163)) (node (node (lf 101715094446217) (lf 1144030862041055272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 9150621011627589025888) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 7305793448880598712356) (lf 17114587355) (lf 17114587355)) (lf 3350935)) (node (node (lf 94569074278532) (lf 116560715481146) (lf 94569074278532) (lf 94569074278532)) (node (lf 113812943986883) (lf 1103486373450989606) (lf 113812943986883) (lf 113812943986883)) (node (lf 2040009) (lf 891820484265033796) (lf 2040009) (lf 2040009)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 954863185889493046) (lf 13221601413) (lf 13221601413)) (node (lf 16040468655) (lf 9150539923744552026166) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 891787498379329544) (lf 53331750412361) (lf 53331750412361)) (lf 2023607)) (node (node (lf 3288473609) (lf 9371900836136794882072) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 8265096218100487585864) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 7010501419716539875348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 172045) (lf 125355869110316) (lf 172045) (lf 172045)) (node (lf 4765294659) (lf 134699301928968) (lf 4765294659) (lf 4765294659)) (node (lf 17181712606) (lf 1071957877524906022) (lf 17181712606) (lf 17181712606)) (lf 3162443)) (node (node (lf 126455515504802) (lf 112163608428616) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 134703329247300) (lf 48933166948361) (lf 48933166948361)) (lf 69826438291535) (lf 3506553))) (node (node (node (lf 83572548509828) (lf 1008916274136809479) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953460911) (lf 8412580091001303466042) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 666609716033650700) (lf 14295916739) (lf 14295916739)) (lf 2007261)) (node (node (lf 1728659) (lf 15301640232) (lf 1728659) (lf 1728659)) (node (lf 1564735) (lf 9372062992111659581512) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 891794095985967124) (lf 761947) (lf 761947)) (lf 3309861)) (node (node (lf 794655) (lf 7527172396562072010796) (lf 794655) (lf 794655)) (node (lf 55531042054213) (lf 134699570298892) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426148) (lf 999900284157935664) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133)) (node (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 134706147213392) (lf 120410416455883) (lf 120410416455883)) (lf 17114718415) (lf 3539327)))) (node (node (node (node (lf 548899) (lf 12214951990) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 7379535399074901999670) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849541) (lf 828752500516749320) (lf 121509793849541) (lf 121509793849541)) (lf 2023651)) (node (node (lf 112711552835717) (lf 10200875032) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 9372062984415078187066) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 8781388846397831544844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249067233)) (node (node (lf 1302675) (lf 981894675969933352) (lf 1302675) (lf 1302675)) (node (lf 105015911309471) (lf 9371954912317672259668) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913288357932668928030) (lf 828753601907441700) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424567)) (node (node (lf 12013887651) (lf 109963377180726) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 134702523777060) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 12348751952) (lf 16577781927) (lf 16577781927)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 15301640199) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 7822320307239519846454) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 855785093397463048) (lf 7449731147) (lf 7449731147)) (lf 8121147447)) (node (node (lf 1433739) (lf 7379517368183718068248) (lf 1433739) (lf 1433739)) (node (lf 105565532897432) (lf 9150593972437638709312) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526963769417) (lf 6125012668180596998164) (lf 66526963769417) (lf 66526963769417)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 1035951066443415592) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421873) (lf 1103458883646619656) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371954918371161129118) (lf 891802892078989348) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 126456320278586) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777987) (lf 134701315194918) (lf 15503777987) (lf 15503777987)) (node (lf 16040681643) (lf 130849266401360) (lf 16040681643) (lf 16040681643)) (lf 3342703))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 12819226791) (lf 8412724203990356328502) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 999873890375893000) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1693419988264583256)) (node (node (lf 5436219409) (lf 11543085096) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 8265123239698251857992) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733373595) (lf 738671708118220820) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 516127) (lf 6863008545114027376684) (lf 516127) (lf 516127)) (node (lf 13624713411) (lf 1103466580496564236) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 882796791798988838) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039078920) (lf 16443179096) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 13503584176538181550126) (lf 3375485))) (node (node (node (lf 109961364504713) (lf 1144024264971190283) (lf 109961364504713) (lf 109961364504713)) (node (lf 12953460881) (lf 7527172404258653405242) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 6051225687487578062860) (lf 1728659) (lf 1728659)) (lf 2089087)) (node (node (lf 5704458261) (lf 837769590141796392) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956063) (lf 9150539935839179931724) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 999880487445659668) (lf 6241820749) (lf 6241820749)) (lf 3309863)) (node (node (lf 794641) (lf 8412616112101741101100) (lf 794641) (lf 794641)) (node (lf 97926681115943859833552900) (lf 1103466581033435156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369789637) (lf 891809489148756016) (lf 15369789637) (lf 15369789637)) (lf 3277145)) (node (node (lf 12550774955) (lf 139652204838996) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 5682227753418909384712) (lf 14698520779) (lf 14698520779)) (lf 17181819056) (lf 864774695634010119)))) (node (node (node (node (lf 1335429) (lf 12886040640) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 8412553067204515938358) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960038027460) (lf 738665111585325064) (lf 120960038027460) (lf 120960038027460)) (lf 1859763)) (node (node (lf 918828891648401546) (lf 100065759117336) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819308727) (lf 8412616123096857378880) (lf 12819308727) (lf 12819308727)) (node (lf 1728711) (lf 828755799320117260) (lf 1728711) (lf 1728711)) (lf 17249018049)) (node (node (lf 1253401) (lf 954875276826345512) (lf 1253401) (lf 1253401)) (node (lf 140200551833775) (lf 8412724223781565628506) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 828759099465662500) (lf 140202833862875) (lf 140202833862875)) (lf 3391803)) (node (node (lf 24741763391523) (lf 123157516910646) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670172895966150788) (lf 1103492970386636836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 882809985938522174) (lf 1892581) (lf 1892581)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 8486403093894271664182) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 101164197281800) (lf 13893198023) (lf 13893198023)) (lf 17114800375)) (node (node (lf 1695919) (lf 8265042148516679974936) (lf 1695919) (lf 1695919)) (node (lf 1116998273120780440) (lf 9372062987713613070400) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691792317210304249880) (lf 7231817312605183361044) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227913)) (node (node (lf 837756402512576650) (lf 100067101294636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 1103473177297993736) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338137) (lf 792724799788285990) (lf 6510338137) (lf 6510338137)) (lf 3227973)) (node (node (lf 30239724216359) (lf 112163071557696) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453701) (lf 134702523875376) (lf 44535120453701) (lf 44535120453701)) (lf 15973564586) (lf 3473779))) (node (node (node (lf 22541666230281) (lf 1144016569262653498) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416622121) (lf 9371972910223507357750) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (lf 1007707)) (node (node (lf 96766755176584) (lf 12214255656) (lf 96766755176584) (lf 96766755176584)) (node (lf 855787295844221098) (lf 9371927884122838220872) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 6494001592850987663380) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375389)) (node (node (lf 6375858207) (lf 9371765739143089799212) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 747674512212148236) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 91265371340838) (lf 1892579) (lf 1892579)) (lf 3244369)) (node (node (lf 1333091880732508196) (lf 116561923440716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13490495625) (lf 1103503967247908926) (lf 13490495625) (lf 13490495625)) (lf 1958095) (lf 3473789))) (node (node (node (lf 352267) (lf 1026937269984591883) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 8412616119798322495546) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 828747003226963980) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902529086)) (node (node (lf 83572884127876) (lf 1035927976698888232) (lf 83572884127876) (lf 83572884127876)) (node (lf 96111964126363120197550110) (lf 9371927886321861476428) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 828752501724708890) (lf 14832853205) (lf 14832853205)) (lf 3522857)) (node (node (lf 1335331) (lf 9371864818334892130348) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 1103486372243030036) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 891817192172601406) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 7305541231908302716936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 974899) (lf 327691)))) (node (node (node (node (lf 1597579) (lf 13691347020) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 7379562420672666271798) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960037978252) (lf 7305658325498614562824) (lf 120960037978252) (lf 120960037978252)) (lf 958565)) (node (node (lf 647199) (lf 112160387203096) (lf 647199) (lf 647199)) (node (lf 12282388647) (lf 7822338327135587500096) (lf 12282388647) (lf 12282388647)) (node (lf 2023623) (lf 882806691430170636) (lf 2023623) (lf 2023623)) (lf 3187075)) (node (node (lf 5972893705) (lf 1117004865827602472) (lf 5972893705) (lf 5972893705)) (node (lf 9371810785588751548574) (lf 9150612001129799385178) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101321375) (lf 891813892295540772) (lf 15101321375) (lf 15101321375)) (lf 3244351)) (node (node (lf 10773096719422698307588) (lf 139650191573046) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12027628456416746422278) (lf 1103512761596231716) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16711999689) (lf 104459510874174) (lf 16711999689) (lf 16711999689)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 11074084997) (lf 11074084997)) (node (lf 7449600047) (lf 8043699250522946633782) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 855758701897170952) (lf 16040714439) (lf 16040714439)) (lf 2089207)) (node (node (lf 139277) (lf 8265060162915189489688) (lf 139277) (lf 139277)) (node (lf 34638576050203) (lf 8412634141893413404744) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8781343814799604269076) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 8043618172539877081226) (lf 112161729380396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231151792) (lf 1103489669972656136) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 909828290939273254) (lf 140752589668572) (lf 140752589668572)) (lf 3260743)) (node (node (lf 88858040197222780681601030) (lf 125357211287616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 134701986218032) (lf 44535120453641) (lf 44535120453641)) (lf 7315693613) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 1035933476740448320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681342992) (lf 7527136375461634375738) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 7010429357724455305228) (lf 6107586627) (lf 6107586627)) (lf 1711434936395595868)) (node (node (lf 12013707411) (lf 13690830888) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 9371954905720602493000) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 101165002588180) (lf 1810525) (lf 1810525)) (lf 3244321)) (node (node (lf 1564831) (lf 9371783753541599313964) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 101164466003980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 855785096081817648) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 134703462678598) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114718383) (lf 3383707))) (node (node (node (lf 1400971) (lf 1026940568519524363) (lf 1400971) (lf 1400971)) (node (lf 12550824083) (lf 9371864826031473524794) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400632900) (lf 7453178237092054122508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310388927)) (node (node (lf 116558232961156) (lf 954865381221548072) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405471) (lf 9371954907919625748556) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 828755800259641370) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 3422904355) (lf 9371927868729675431980) (lf 3422904355) (lf 3422904355)) (node (lf 125907840344261) (lf 134700107169812) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 891820490707484740) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277151)) (node (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (lf 811091) (lf 139646432772107))))))
set_option maxRecDepth 524288 in
private def p31613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eba3c2c7270f091d76393875c8f071e0c3d646e78f061b9a3bfc7ab0efd1dbe3d5876e8dc31eac37047358f9a1cd2372c7cd0dc9197e3ed865e8fa31f6432f47b98fa2197a3dbc7d70cbd1e9e3ea865e8c0b1ee430246a38f6e18122e1c7a70b85004635180109c73014471c4ed581a200ec0334e278c72389a6fbc07f1bed0fde04083f6813301ec04c409580f602520f9c07f03e5371e03f8dc68917189c245409380f6024a048c07b0121025e03d80968aeb18942ba44918c4e1242246c627091912263138488891f189c24746538c46194a09cc07d027104de03e8136827b01f409e4e8782463a1a6e8c03f1ba13b4e347866c9da315740134ecf865208c41304ecd8d3214fa765c2e304453b2630485b89cbf00ec72f4ec7839e0972762c52f1d8711ac26d4ec18baa3afe34686888e471e0c39143418cc619ac19d43398682199419c474b8e4e1d2a39ec03d0e793af60c082510d97162c0e340a381461b2c3d5877f0a191be637c81e49d7700fc0354eb9876a114a75bc6cb0145397e0928e5e9d6b0f5403546bf8d7e021a39ec12100cd1b2605186c90f761cf474d4e9d9c921aca362c0a31d3a1b12353c04f00f21a9c74f4de9809e37a2759c34b07c938e611a8e389d631cec3a4c7cd0e913abe03f824101713ab602780a30d8a1f2c3598061000a06c2755c26d01713aa605186c50d921f2c3dd86b30e7a017c003839e8e731ce43e5875308a53a9e12180b89d4b0f1422646df8dbe05d2751c02b010d1b3605186cd0b9f1e0c3d685ce9bd3074c6f44e9f8846013c1a58e9e9d43013c74fc3bf074137a66f48e389d333a640514e9d8f961d4c2274e9b809e0efc1d14e998d921adc03046cf8d9e028a74bc6730a210be633982f89b9b14e46e64e958d6e1d5a749c6c501453a462cb81a89d1f07d412e41b1836207026f4cde904c11ece3e987b30c0923be17588ee9d1b013c0e8802f00b93a2e35b87069c8b14e422947218f561c8236ec0a30dba05d2350c0110146391435047378f761cda744c18304493a1e06d8e628e871c9c3a146bf8d7e028a742c045042e3a0e0c181a68d8f1b1c0514dcd8146114c6e686c49d0309ac1124e7f8d6e1b0a0f0c07703c11bd637a8e6c9cfb39bc3e24e6d8c3a39b237ac6f50f8939ee175832a8deb1ec437a81d69cf31f8438bc7d30e2d39de069821d04e138fe03d80d3043a38fa73ac243038939ce3268e718cbe1efc3e987d09cdf1ec437a4e6980fa39a2711c61d08b212b42718e228d5b1ab43b34e31848638c2736c62b0c991dce3e987728f831f0c3e04e158d9a028a327c61d0c56193c22c84e30f7e12043b0c7d30ec11c561958e150e2939ae0ad83249cd3037409e4e6784ea0bc416147dd8fbe1f7470e4e65888214ba354c0d10d51398e0af8297022939860f186f98146391437c4e5f81a2019a72bc17d0af2070a376c7bb0dd91b7e36f86b78f761ada72ac7df0e291b063608e5504b938de3e686c08d6338dc12e46798d6219e2728c61d0d623872727c6eb0ddf1f3437c46e980a2395a35fc6c50f961afa354c07b1c9d1a9e3a180a30d521b3a34fc6e90dde1a7c35386b30e82394272ec6c90145394672880609cb71eec39e4e598dde1e0c3a04e5782fa070272ac7cd0e09394e05186cd04be1c2635387089ca3001c1d04e4f80760242726c05d1c6b028c71a86b28da71eac3694e3d9c7a1ba2725c7cb0dd11b463e686d09c931f2c39c46a581461b24352873d073d391e05186d11c8b1f3436346dd9c6a1b72721c325048a0d0a720c0a704e138fe02280909c7b1f2c3594e3b8d4e1bba0d8c6ef01461a9c36641a98352005c0d8413b80fa04ea71cc17d037d38de05187031c6b1f2c3624e33814e02a41924e3183020712717c62b1c4219da716c019004a069a6dec6770d631f7435887cf8f9e197a09fc07d027d0c7e3158dbc863b0c7c059831c9c5702d41904e298d1a176c34247138c4e0df427f84888d5f1abc3894e278c4e194a712c18b031a186a711c4810ece193c356c6ad0f8d38863ee86b10f7a192a70fc62d0c9538763158e0c9bff37fc38a46ab8f821aac396832a9c3709541954e198c76188c34b82a90ca5385e6ed80269c2b1ac43944e138c6619e2708c7290e171f7c3854e0f8ec21f4c3c44e0d8caa19e2705c61d0c5e1932704c1bb050d1d8e3e187629c0f18dc3424e05809206aa701c7770f1e1c6a700c75f0ee31f7c3b84dff8fbe1ef26fec6ab0e1e0a223dac4c30c0a1dd43e187b49bf709bc6fcc267017137de12581f29beb13e41f784169be714f43c5c7c10f861e2a6f8c63305da0a1a6f7c01500460e420c2c18503060b726e5c3551b9537b606d80f69bd703dc01081ac9bd31ba43e587029bcf0b8416e4de585c619b26f1c4371bc30ecc2c2858d0c35377e30f856d1bbb197c3ca87c30fa9376e0c281870c35376622080b89baf13f420d4dd5884611423bdc7cb0ef5374e27e841e9ba303540354dcf87ae01aa6e6c7cb0ea5372e040843707ed372632f832b0fa21f4c3954dc7831207ca6e2c61d0c9a159c3df87938fa61e4a6e1c2090dff197c37f87b10fad370627e866c9b7f13842614dbd8c9a19dc3de8dbb8fbe1f726dcc61d095e19426dbc61d0c5e193a234c46708d2009a6dac65904ea0ba41604db3831209240e64db18376075a325c61d0c95) (ReplayFast.packedGroup 6 0x214c40b485d8036004c31380fe9097341400d80ad022a048c42588530d361a6442e484b8d32212a7efc505098539fe1748e7e9fbb020403e8ec29a0b14c4040801b015a045409188130162004c03e80ff08c6136c407882710a604b440b869110863b1417885051a0939fe42d82f10d22221243ec02b00be39fc3dd487590ea129443e4847908e12944254fdb8c72194a640c147028232027ecc2e304d60d0a7ebcf8508fd3f5603d807d1a06050c6524fd38baa17ba7e8c61d0c961efc3c9878f0bf2159a65ac6390d2e194a63cccb5028e31e266ec1410286317a42bcd01193a051466e485380f6215c4298fcf8286327242bc07d1a02214e0b882e905da214c78588569f9b337c681814519493f2e1248189038d3f261218fc49f8f063c0c8861a9f8b06040e34f13869a3c4a7e1c57907453f0603c842d0e8d067e0e88179033d3efe29a850e9f7b056c16981369f7718c433b4fb9848208447dbc18303e51f763ee87bc9f6b11b424c83590c353ece1fe83fb18c13ec6799839e851b0abc3294285850a17dc1464087809203f2019c033010d3ebe12282709f5b185c2da4fab80fe092c05c4fa981d20b4409f852706393e9e026857303593e9602680269f471a3c3414fa18ab2191430d46c184d20b8c0468224810f0ff40ff86c1010d3e7e05b80ab038e005c0354399886e0e627cec15b05a6092c18d4f9b85f609dc16b4f9989f615227cbc54d0acd3e563ce87909f271e343f24f918ec61f8a7c7c4fb0cd93e3627d84888203037409b40fb8202005407d4f8b84960c8a1ccc35507650e3e1c7801907313e26349866c9f0f011c208834f07213e163b387d09f0713dc232848a9f031d843c985650bfe11fa7bfc4ef06d2102a7bec465091d3dee17582c49ee313e4315855107de13547b885b29ef30e1c2474f7788c612327bac69d0a7d3dce34c85489ee317147b7c5030ce93db6231848a9ed70e1c2ba4f6987de3c9a7b3c1ef1bcd3d962a885b29ec70b9c16c4f6189f20fbc26a478b8f16192a7afc50509893d763b387c70c953d6e315864a9eb3092c1904f578f7e192a7aac3610ac93d4e2aa8553004d3d4623584d69d5709947554f4f85c219b27a2c4e31e893d362ef80b89e9707bc2da4f4983de0b5a7a3c5d50d0939c6738864a9e8b11642634e6b84960b4c735400b80a21d0472d8e3b1cba002c0e04f43802a069a7a0c4f909b51a8e2be87a30d453c8602380929a0b3c846824f3f87423a740304f3d84620ca417b4f3b8c4a06b279cc5570b653cde06083ff006a021a79ac03107760e84799ce9d00bd3cc601d80929e5f1494796c46b09a9151e0ac80e3026d15062a386630a813cae06a8dcf8082373a794c12302293c9e23584f50a261352792c12902293c8e06180350806021a790c137027603ac26a4f1f805e0182768c55f1da13c76320868286af0d641ab861a9e371d0c1cf46f980ee08dc15f86f883cb1bbc0f24f1989fa105a78bc46309113c5634d833c9e270f441d94f11884e1d1a787c15f01713c3619a866c9e1718fc347851d0d0d3c261e4805f1e0f1af43ae84529e0b01246f54f0382c20452708ce1106553c062f386829dff0494731801500cd3bf62ea85b69df713843d346c588521b1277cc16306353bde27f866c9deb0c8c13b82dc85ff0bfc05c4dd982c63762779c5570b711c4e23187129de314ec2264eef868e0e7a776c5d701713bae02683909dd315dc1d94ee786a20e526ecc2531bb13b962a885b89dc713fc2454ee1804a06b276fc02507253b763a386cf0d661d0c0308007073d181638e86049db709fc07b4ed99c2a1e0c2e64e979d2e0c6a76bcddb035d3ace35b80609d4b10fc751c34d07653a8618e831b0c7e3a5e12986829d2718fc3414e6782be396606d81149caf0d341e883949ca31d4c2264e458d02094c1914e2f9bba15aa1a8c35306a2186a709c68f0c7e14743414deb81b637a609180f69bc739641d046bf80e61afa0d8c051036119e632a86788d4f10ac3534dbf845e37a234fc0530d3d1f7e1aa8de28fb7032475247d9884e39123ebc0791d651f5621a8e968fa7014c72b47cd8caa394218fc655063d1f2e0248dea8f87109475047bb80e63a8a3dcc6591ccd1ec602481a68f5f195471747ad8caa384a030c04f00c10176027805c80bf013c02f4063809e018a262c6570989130632b84c08ad3187c2b4456b8c3e15aa0dfc051037d021e039808683c701dc0f1412f80ea04ba1d0c05307410f8603c83e0873f014c1cf43a580a60e921d1c0530745070e02881c2838301440e043df80f20f7a1f1c07907c5121631084848907188424144818c4212020f2c07703c90f9603c83e48c9b187432646758caa19d2160c6590581131e32b84c68987195c26147ab8cae36fa163c659058d0b1632c82c48587196416146518c3a194223fc62108fd19de32a86768cf7195433d456d8c3e15b22b2c61f0ac9159e30f85668f431f0c3d0470f8f861c3a3cac7c30f291e3e3e987b88e9b1f4c3a646fd8fa61bf236cc7d30db100463dd80108edb1eec3b647478f963a4a398c7cb0e8d1cbe398872e8e3b1cc438e47018e621c0237bc7310ded1b6e39886da8f1b1e3c3c647778f1e1dda3b3c78f0ecd1d463c787508f471ec43d1474f8f621d3a3a2c7b10e891e5e3d887968f3b1f7c3ce47278e4e)) (q (ReplayFast.packedGroup 6 0x138c22c847e9c43388433a505f81da214282ec6ab0ca1416e2688138a0b3069c2ba50578d1a1a0a641c1470282320a82ac68d0cd9414e27c841a9e1b13fc2484337866e3c32828c6cf0eba1142827c7850a1941360bc81bea0971ab43285049877e363a823c3c91b0d41162bc900aa08705f40d846e9846a1ba2820c7dd1cd93e362318f8ca07f09dc16c484589c6211281ec1d11a4140ee27f8f16997332e40a18c62a0730efc67550378a9a159281acd3103a2355a819c69b1fd540c627f8f6ca05f0eec6c1502d828e050463e4f7988c613fc7bc502b8c5619d2814c3ef0b65409e1758e1c97f70d2c1ef4bef97de2fb40a18bfa97df051c0a08beea04b35fc6194f3f801e001479f502387f20e5a1b6c03100be0db439a86b4993316fc64c4d7f877e0f146bf50218d6639241cf4f35868e3cd280fc1cf03a230b280ece8b04b9406e17687ad06561cbc3f35019842209c280bc2df067d345e0e981d11a2d405600783a4a027133c1fb4e7f8cd239fa808c6b90e7e0efc79ec39f000e017a34fc14f1e79070634f81c0a01f09dc17082d8a01b0d1c1dc839ea01705e4804c23d03813ace7598756a00f00ec0688068a00b10fc1d94f018d1a3c02801c41120030d3c1fb4fff8c821a127fec3010a4e04fa7fdce25038904be25f812e85f3055c11f82f89ff308d40e14f2f89f20f9c7974ff781a201aa37dc1e30df61c9c2e5484f909e172a7fac38d009215d27f9c5ab0c353fc628e868f0a7d3e6e16f8f9a9fdf229c07789e8803b071c00e80b89fdb1efc3c985648f6b139c32b8275025a1ed27f5c2df0cd93fa62ed863d0d053f9e2318fe58c8e186a7eac5bd1fa93f8e34e8de49fc300f403648198c820c1c40c4fd586ca1592779c3671f0111e62ff84790ad510761f7841c9c5315440f485b49a0317040428cff8f6e1d3c2064cfd8c8e1282260c4e10a0a1302679c5bf033a09641074cdd808e0262659c08100fe3bca658c63d1c51325e0ff8c96993306742b64c8989fa216a63cc76708fd31d62e2867696df1e3c446c7bf0ca1222e040807f1dc92186659814318b907f60fe8860910318bc431c61d1ce52186409880290bf01ec009807f003a06b4113485380f601fc112481385c634020fec1fd1025214627d8f6c909f1e0c70a48498286315238dc2550bdd160e30e82f1063d07f6040807f1faa07f43358663015e02b464c833e865b189433641fd83fa1a6c42441fd80f601fc03e83350b060cb438d807b00fa07f40fb8c74865b0cb4096885310be21422c1c32d066a07d4009801d034e160c096884f10a6217e15f8c7890a7214c1be882690bb1fe40ce883290b7020403d841a90a3218c0a1886300f601fc0a08c58909f01ec03f814319112126040807d0cda182c42e84db104e01ec03e812d169e051c5b7484588b212021bec08100fa13dc1be480f8a3a150238dcc7303fe33f22c1c07b00fe01f46378cf303f233d21bec46509b506be056801b022a06bc407837d055a20fa1bec80f015e02b440981af0b060df4192869119ba18fc65a884f110209d4273812d05861c6c3bb88450bea18d4261888b0a06176c34148459026160c0d780ad101e32d44278275015e0df41928cdd19fe22021bec01b015a0df240cc6910d0d203e2c188188ff71a4c7ed4583835e204c00d80ad022a02bc00e82e7196221240968851108a18fc42d86230d16381c3438fdb092a048c0e282810c36160c430880f05d21fec0dd885e90c301ec03e8caf028e31c242dc84f05d22182428c1af1026214434b869110b5214640980ad003604540d782e710a2213c178888d0c7e3d1a73fcf3b044d32c600d80ad022a3f7466e8663108a214442dc84f05e22232428c2ad1fb5212644088491cfe0ba47ed82ad10b5212e3db87970ac906be0d7884b05ce020403f885119623f562f585b6996319ac331833e90c701ec03f807d18e6051c65848519026212c43a884590c62144175884490c70ba417888629f9f089c785c013003a06b2740c2891a0a1932680c07b00fe3a0266ec08100fa11ac29384dc99b719643c7484b815e02b40d78819109632661928875810201fc77e484b803602b408a8c790cd6198c091833c903302b4057831b00360df608a807b18f2048c7e7807d1a0106be0568fdd102602bc0d78f6d1032212413a8fe106fa0b9c192884b10ea22163178fd490971a44425437d9fba21247b68c7905e22214785887506fa01ec03f82bf1932051466d4c7980f6337463c4fe1902621243178275015e02b403d831b10b60ba41448cdd058637f638b870c98f301ec03e8c7890333dcc40c48479bfa1f8a411cd05051120660d78f6d10262064423812d06f92066416812d0c5e3db440c882286fb01ec03e837d197920662528f5d10313f56144864b1a0b1abc3e44cff825a0b0c6fe87189033138403d807d08b21294240837d828e320a0d7c0ad00363f744098115015e048c0d782e7064a0c6c348884b104e214c23184891faa203c30e865904ea20b4273812d095e0b0c40c871d06fa0e0c32f881f0b7a20ca429c01b002603fa425c51d0a8506be7ee8827101e02b400d8813022a048c0968853015a006c08a81231096004c17180ff08c6122403e807f19fe01ec63b8013003a200c04281fd103e33dc1c381ae9097212c00d80ad022a048c19e880f10a7) (ReplayFast.packedGroup 6 0x1eaa1c8c017004a0e428e3c5f51fad3f7e22c8fdea38b077c041820ca383470445c51c3894a12a425688b6a383129c2558adca37f2c3c2578acca37b2c3c25988c6a377294c2518a389487290c55351b98c5a282a861c25906552a4654889d313fe128c4f64a919522430c25789c89523273425489e6948712bc54848c5948612a451948b9919622e425188c4a1c713a487151b7a35a0b5a8dac62b0c5e18b452c51b389d613844ec51b185b20b6c03f91aca35f01f403f82da9b4314dc29d8da09b47367c29c8da2a35b09f413f8026a3571a441808686a353189482a50ab8c8e42aa8d3cddb034d45463459150a1ef118c87b51a58caa18ac2de8862a34716fc7f64b1b963613942708afc96372c6c2758af4a343276c27289f096df18745b7519f89da139c4f8519d8c4e13fc819519b889214f28ccc61d1ce1465e30b82d6a32b09dc7f35193869e46460258392a31f119427b8488960f18ac3168b06a31b0674472518b89da27fa57cc4ed09e62be257fc4ed09e62bfa8c4c4ed09e6276a8c3c4f313b9461627b8465009a012424751838a0a1dd43f18f5f1ec738740958f62a3030bb46e44af196161394578517f816a04e2584c4e709da2c22355c6ab0c9939ce3168e72a2fb37cc7ad517b8b7e1e3a63ccc790f3145e6335813905b945de27184ef13b145d60e28594a2e7128c1b3847ea2e3138c2778af6a2df01341ca516d86d23e028b5c4a5159d45a66608cd50af2332a8b3c0ef115945962ce89d49deb04e477a516389fa3b3277acef505b5458600b8e74a2bf1e743de515d8a9a18b46e2515b8c5a266a8acc4a513f9386e1738e1aa2af06744704cfd88d633f287cc62121f13f5e3108fd6a1f313a487c515581f62dc28a9c17102d222928a8c6370d05453e31a861f1ce545162789144a29b17142f7514b808a02621aec02500320d72205c085081545261b49066a28f1e9c3ca9066a28b13cc4eb514385be09dc17d82d8a28309c489946ff8dfe083282cc0850fa21d44205435d86ba0d3c82c513f8aea168c1c8513d89e213b42798ae8a277171438d5139808a024a54fc4f3153d44de12a8222a1a73e0486951358c5a193265fccbf028631b2899c43b0bdd44c62de8fec9f0b3e14242512f8c16181c250512d8c3243a277ac1391de942be8578686a257379c894c2d702b604e2893cddd0acd449603a8073106e3f2c2bc8c70a247190c30d51218e2616a288fc5ed0451444e27f9112a23b02d4191511981024464244511b8c7e186a88cc34f004e0374245511781ba03da88ac61d0c3e2812856d0ad0e31444e1c38488a223008c00c80fca21f188c34a866ca21b0ae45c7510b8c660bb433b51099d5617ba883c6910d05441632184a0a207190c2ca51018c7a165286ed0dd0fc543fe0828026a1fb056487dc0e3027143e62528e70a1af195486b50f78c7212826b3cd630a72359a87ac459098143ce013827f21e311bc30d50ef85ce4102876c04d035943ae2829040a1d3184c2504f898c463e22873c0ef1c45439600c81aca1c7129424247dd8fba192a870c38b21bf06942ba50dd8f8239b286dc61d0c4227b286cc26b2109435e3c790d58f7e39b2869c7bf1eb5434625184a515c1433e0c181ac9cf339e433b50c78a76431a677cceb0a7233ba866c6550c5639c2865d0c717c54326315862f133d431e29c8be8a18b0ac45e750c3894612944e950c1894a129c4554d0189e63402792c1611e491be60a986f8a11b03248465011819240427dfc4271f7d3ea60b18fa88d4f03243534dbf818e36fa097c155025d107627c841c9fcf189c7f3419f805e067a7e1c4331f853d7e2708f5e8fb303343ec4ecf81963b3a3eac1570fa91f4e11c87d2863f187418f509b8316426a845c04d2115420e2119082a0ff057483f50bf82ba416a838c0d320e13f6634d8fd8a17b0bb43d64e4582c6391277fc0d51dfd42ee06a8eb48f7702f43dd50a58d224292839c58720e542e63468fe89fef00ec7fb50b7855a32d2703c68b1c0d371e1248dc690df167443741c18af2070285ac4412167093405c50b18caa1eda441c6550cae220a857c61305ad42b63e0864ca15709dc15250a98a2614fa853c19d0fed42961838ffea14706742df8f96a143090c0e5509f833a16fc0ec8f970de71e4c3794fb1804200540d64ea99d52000c0068fb0a13b0e548188392a1370a440e450998302072279fc00d073d070679f81c0a12f11040b186810a5d3fe60be8ff8a12b18fc23585270941424e2938f50a123012407f508f89f6122a846c3c90a76114a798c0d11e6103e601e80db024203e2845c211211315cc0c181aaa10f119426b410182ba04022adc55b004d38863158e20a10b1a6c2f7508386920fec1ef5081864a0c8c16f82dc89a7162480240eb81d6134c09f4ffd82b60b4c125829701c60c6c735813f08d63ff431f84a09e3b0c8478e831aa0ff10e4268852ea0fb038c731507b8aba0fb42d95079803203da794c0db05263ca283bc15f064541d60f78222a0e7183c30486151c4a090c0e35071842a41be0238090a0db0f0c2018035018610941a3900d0e76396c39a875706d6129c226506b868e109479186c320d3396c1cf50678b7a15927f6c62d0a9a3fb4326440989d61022832c54d0c9a1efc3c987b30cb61592804c5792011418e27f848ea0c3))) (q (q (ReplayFast.packedGroup 6 0x1b3a973c63503764a1a38acdb505d21c528f9c5051b761dc48f98674a5cb1884278878ea5c705040a38b4e98f705040a38c7a995f32bc62b4cbd98d2050c65e4cb7828632da657c143195d31de0a08c76a5c326640ce8936a34f00fc8d352df805e017a96ec02101ed37a606d804b1bd14b6e7e381f2a5b310e42689000a5af10e480052d583121b2a969c4bd02714b461a98392a59f3f1c6fb52cd84621b722c3c5870c354b2e015805ea453005491452c984ea0b0a963c15d026d4b1603b807518e548a601183929b47009401192289b4336846d152c3831209240e2400f807a37b2006c03d01f9002e00583a1001a003c0d84ef1877a3bc2960c3ef1e814afe27a851709ad4af612881caa57713dc849501d818e407403052b98846113a7e8c61f1fa217cc2f89126a56f18fc3418527256b10e41fb52b389fe107a958d1330bae16ca957c30506714ab62e290d8a557139c3c752a98c3a13cc86b520b85c609ac90552a7809a4902701ce0309854a968d880e3004d211e31988470f59383e707847e9d33013c74c52a38b223c4a950c43120194a7e215834b073d06460f981910b654a7607190bea5370d1c1dc929988fa0daa94bc5510b694a562ea85b4a10f13dc8435293818e0182948c5571e954a3e275878e8f030f6c2d947238e461e02946c275050d4a2e09587b8a5133e542bf528784ea0ba414352858baa3d927a4c2e11e91499e7a581ef232d4046212901086271a341894b0989e22c2283ac2e120e9498627a92668ca71954930463b8c761a5432950658c3e4192941c69d1f31378e2bc8de320114a061e2803100bd45ee30f917a9f2714f47c98e0c9f0b18847c2426384d2098c05c527f89ca1e9a93ec4fb1fe149ee09684c29e9b148c2a245dd8bba3d3293cc5211e010c261858309017149de28287aca4eb010403645958b6a371c2ca527380fa020426d52318732105a738c97b1ce146ce14c861a812b034404a51a1a3664682523c2eb134523164628a46956f48c455b52719a72074461747258aaa1c92937c5510ae949b610885eea3ab191c8ea526b93ce41844f847638ec643d2934c4b315d149362ec924d0bdd499e2898f50a2ef45dc4f284e513ad499646e84af11c9498e32c89b2a4c3195c32c8a86a4bf174c2da525d8bee38326adc64321e1345603e807f05b9325e6ad8c971a2949060409240a4b7058c16c494f85da0bac4a7525985d60b0a1e7d035079d02be05280af04e1495e152925582160ae2929c2e9133d49464bd8fe588d63f92927cec509b1491605b9244a49b090412385b4a49709040f9524984b20772720c0b31c813ebe1908faea48f17ac7b25245815609c2921c15901c604527a1c0211e8549061a78026a47f0d3c89983f6a383470453a84a91501470625291c0a47b140c8204725802e009489f45cd8b9a1c9c392523b84d608a291cc1411a0548de1ad83f6918b2314257922ea46b093c0e35233887a0eca918ca8f05d2296a8f8c5511eca16e40c18a6a87d70fac20b4d679ace0ca48f8522f945e28cc2528a389243170449049358af224d2411c62b10463d6a916c9131262112448f4a2b8c8a25ec30d4a1b943628aa47dc2eb141d23c6016805e91df23ec47788f0984f29ac7b24c0f984e303c68b8d0ea3bf17044f151c1895e29c2495c92720c224aa190c0a9014e0c82738c64721e129ae2dc85d903e525a64b684a512d1260630e91b51ce125ee13c8a6a92e325c44c084a312f546ee05a83b2984f46ec6134a6b84f6009a47dc2ed05e223ea45bc251038d22d645b88b509662b1a45bc4ad094a22da515ca6b05e228aa8dfc53b1af122e68e088b923be2c328ddc1d5039e306273cc64708de09ec30d4b2b8a0645c258acb15245a46fa554c2eb1cf20b12523d1bb148d290e5218a9b1552128c5574a43948612a42528a94962b2b9c58a84a3165548b625484a515bd48ae17582c0984f34d468b8c26a4530a041a84ea980a63aa2530c04b01f9288e53082f11445286e17682eb1435489e38787e281c3037c070861aa44b11b41af4df1837637c237cc17d0df12c9e49881bb164d46e63268e6d2371488e4c682f1134145c686e902a85ff0bf417f4af1a2e22bc2910c5030a7d487e45084b51391487678184a0a43702a40538322a43346d43255217848a0c8a90ac2ed065548461b492108a3b147485c5157a2ae25023bac7750f9d47be8f7820ea427428c8f78cf2a4230d9c560520f86ca3262189c3130bbe1a12906c5210d11482e34d833ea4131a6c6fd83428ab7190c30d85598ab2156a903c377091d481630184c2a4071d743714f638f7e1ef43b98dbb1ec6130a3eec62b0fb948060268ed6a3ff1bf439551fd8d1a1a128fdc52b0d0547e63468ffea3ef140c33c51f584b208228f9c5f50f5547c629c8d788ca70aac32951ef8e021e6a8f6c19d111d47ae251836720c147a61b391e4a3cf06ec2be43a7874e0d7a8f2c7632391478e1578fdaa3c3010c07e51df89622b2a8eec2591b61476e25589cca3b317142819150a3af11b41d4835ea19b187486651d588da186a3bac77109851d8e3ba876320c13e2e16e8f8b05b1474e3c787e10ce919ee3c787e10cf546ae31f91aaa3a3090419f51cf8b8a4212203c4a306c6112423f84070e9e1d928e6c5032171472e1b190609be737cc32551c988b2) (ReplayFast.packedGroup 6 0x42345cd46c38d864dc610a86090bd616d29b7c62326dd4db602180fe8d8709ac018836126ca199c313841f0d862d9c5a883c504224dac73f805f0d7a1d743ec8b6b26da110495c8b6507ee13445a7814121222d3295cc3fb25714db630485b48d874d94312862304d607d436183b5078a16a45cc821118ed1b0e018862326da2e6479186c30d6e017c9b7c11722194db6018862726d6017c35a81471c6e42447918b7ea6d7189c08b8119010e4d8a9b4c6250cd23f3e1368eab1d5e01ec7e7536581b64d929b3c11701f54d96135862326ce0ae49b28bcea6cf4d941358103218b188c862536584d604fc08293638c460ae45ba4f0981923c229b0c13f16e94d7e5a3813f16654d7631182b116754d6e7e58fc9044d4d6631182b9167539fe01280191cfd4d5e313811701f60ae408c8b749bcf379c0ad82d691270574265813a9123224c4484a158c2e16b4840490785d60bb450a489382d605a44834891912605c444853558a5e493c05c4a8381d204da47dc2ed11f529265248a8305d22aaa9a9c5c10419259e2de89669f233e44830535181aa4d3e020806aa69b0354037534b881e132496b5123802e00941ca4aed89e213cc5764cbd88c6448a641cc8319794d261c18f16a49f02c4056808100fa493a9a3c2df1a291036042840c9093212465653459cb64a7a9a1c2771a294d0603f807d04ee379a65cd02d19714cfe040807f0b714cf63a192e8a67701fc03e82e105b54ce6012802305012a0627684f115012a9e2768aa6a66f0b8410a824505ba056c05c4a8589ce13b454241eb85c246c40f591b6a363009c09a91b0a667154401181ef04fe3d2c7728de7087604d41fb50df871a437a993c1ef05c241d498bc22701a6024a898c5271d2543be7e590730b69425e276878e9ec718b44544b87970e27b25dfc3e90b652e1e1b489e08d0b03240638bbe88f7126c1ec42bd9ec627a209fc6670cc2152415e810b08f62e1c8988685057a03b498b93130c4604a4158847b170e44c4303860b027e129408484a121de482c84b90d8827f188c98b82bd01da4c4c094847b170e44c40ca89ff11d64c9c082810903a2075429d8623056219a45df8bad02820cc49618b89027e089a898c6250c4644c425292e3940a23ac0ce894aa263189487dc8e513f606744a24b8788f611f415e9317022e1894311862702162e1c0d48b35172600b4062847715220ed41e8805f172a2e6435986bd0a761094724875d13fe27ec1d191311de12e1e23b8b869dc301347708394970f0af407693172626188c09482b10c0e189c3058a910d0a43ec08484a121de27c487e92e32416182c30384a10a06188c4ff86250c4e0b9c8208a010a560c0418489ab011a022409683d9072e3b845c350ef8a06188c4ff86690cc214942938263140243bc19f50fb81da4c4c31181290562181c33486610c16041408484a126664b8c87d852504c60cfc7fe8224a66718240a0853b17122e6485f8e850b714c9e29d8b448d0b0af407693170c46189c5488685132e27fc317862513f60e6c9898129056219a433088e502120eac1d6826313fa0cfc0dd854d05ce41962bf931b05091a1624d9326827f199c303860d0cd2182c131821505ae04fc29284d5086e128223dc2bd08f6189c085899288f70af40769317025211dc999847b0c12181c30686690c46189c305828305624c4c4f68109094218bc281864d0f7a36ec38593370d0a27bc70e82f122e2269c2e282d920fe16ca342c6610cd20cfc313862513d22384303852b0d0a098c7b19064a66f189c31189ed0c5e0b9c820828913de09d418089a6a0cb1894220826303524192999c4770c4e126c99389e6a6371abc3d25317857a4c5c23e931b07ae04945e3531b8cce19842a4931aa62f11dc23d82bd0a7604945e650c1828e2d9a832c53b173111de33386610a910af63338661057a11dc25684b30a9211ea7b1c19d128111ee31389e688ef03bc98b42bd857a188c45542bd8c4a183433486230c4e228486088a7114a11f423b847b09524ccc44e88ad266a18ac2818513114616744548e6d208241943df8f630ee6226415e84c2a66b199c330853e9d3b3a7494f53338cce3fc2998c1ef1f354cbe0b18faaa65b0f1c1e48bd8a657023411453299c921cca993c5370a762f92992c411072d4c8e2a6884aa6430f445e3531f81924a0298ac01f26294c762958f00a637188c3138a90a6332b648688ac8a62f188c31389eca62718343349312a62b199c31286270026020420d8396a62734540d75311871e2cfa94dc03925354c3e2ab85b4a3cf18d48f3530d8aae17842da513785d236d419581df226d4c2e1278ffa9f033d04080c10109a93d5e7c08f56a61330541e08d2c9dbf005c76f530780860262977d2ef1ed94c162f090a49ad70f146b54e719ce2009a981c63f0a5a1a1a980c2f10c5e4a346828e6ca1a70d8c27785bd21a54bfe22084391e71496e0ae925aa5fb11ac91b528d83764a3297dc04f018e08b475b52f98c4e13dc33652f78a0a40aa97ac4f502714bce3358224812b00ec04a4de988c63db46f48488a5e3214427d92ef80961222976c2f104ea0b02975c1ef05b60b5c30b80e9217e16e292fc621114131de2ab925e98e3174c79c4ab5828e31da534c147028231c2514cab514d20bc451441c188660702974c14f019a)) (q (ReplayFast.packedGroup 6 0x2f9c9618c591e7a109c63340ad816602b45a6802f006231546308181038e0714322829f021a3c8a075c0eb18bd28a62c881c680cf029c05981c5002e042403346cd814e02cc3668be7038a005c51480668d9b02cc5f686cd1f8a3cca366cbed009e052c2bb858b0b2231b4631843302be05640b08c5f18a631ac11f867300ea03143665161823e31a2886c0cd18cd43060648e98a0fb15dc74d504584863f24799c1cb1e663152821c42306920f82806c4250eae396c8065023884a319a12ec22d03ee0972805cc67084a109c5c48c629ffb045c08a4dcd884e3732532c03f18aa073c5328c5a94b30f5452c4f9f87aa16447cf83b28027004c04080a518ca01ac63383d51e02318a7dec0d501713ea60a782310e8d3e9662982bb026d3cf603b82371cb93cce0e88c5d0536315a791c3511f493c0667480cd268a3bfe3ab887d18d13b1e2f58c6c9d6708ac116822f0466316462b92d518d93a36220843b18d6319403c81511cba396c674929e9cef316c0ea80cf04663f2c12e81f718b138f61988c5c9bcf10a46364a579d4e3abc62b8a5718b1378e06480609b53033c2294ce9877a31a2671c1f71d8d1ea655a8c5703021ea472d86fb0aee07245f3c29b18b91bee1df83a188660e8a1add16100d5070e11c86fa813716bc6368c6b086a0904138821103de026c62a8c5702f208f42e587a90dda402c0e181d105062fb462e8125055d026e7e58c670b22026a075c29518b9026e1208fcb0ba631b4214857704e2084c1ad8b4d18c617b433684cd01d602d41fb83f9081e31841a383b707421d0472d87830eae172c04d844e81d73f2c3088c6300a6174c63684290aee2f9c0758c5f18a608fc03a85cb0e4e4ba25f3ceaf1eb24bfc7804be580ee410a5eccc67156b15e421980cf18d221f41de8ab50ead2f4e067823d03a62f2e1df81c09713126c6354b85a0fa31725bec14d253a314a55bca8b18b92ad672d83a2956731a41de8c66951b2fb41e08c68951705340a8814f18a631ac62f9243022e049424d8bed18d2318c1e08a8b1cb61adc79e4a8b892a12745a6870715164c2c62b4a8b89363ff462c8c63248604945f68c690782045c5458c6d1c8a0c9c1988c5b03a60982545c7d31f86001c79947d3886615e40be8077047a01445a68de30742074c0e887411cb61d0c62d8c551c761af43e98283018a397454581171e6a017c6308029029a05440a78c5318d6317c03e80e3093a12541988ddb1f520d440134a8ba486299e0a68c5294af29941ea8a5718c5299606a8a59945201ba52bcf2b18c2035403b823d00a215e4219834718ba3bfc0928c5f00de0ed41d0933d18cd28a60928c5c874b15e41a384330749289e1e884d291871a342ee85ee917322e462283bf1b5122e61db83bb189522d645c88b5238612d425788c292ef16fc2de8976943344d48af8b7a90c32ad44304a17a31a24b24b2ca29151a0ba452c495994ae2acc1748a8a92af255c51382f114cd255e17682eb142d254651482ed05d628624a7c94f12a225641788964929f253c4ab82e912bd164e2c992bc9437286c55b4a25944a0bc45324b7b8a9a15fa5bcc2e11bcd2dce2138f0896db12944de4b69893e186a5b3c89501de25025b1c68d26052d767d98ce296ab2d5467483ff18cd2d5620183fb18c91bae0648eb325711b969b08bce843b1b94135821d26b2042c9ae46e584da09ac39e86eb024a2dd4135826d0e7a1bac09286e48dd7188c15c86ea90fb109429d83bd08a51eee00c83b28dd74d8c372c13f179d08769b8826b043a2d743728b4d027e2da2372c1231ced087637580c90dca08740178b5500be1ad471b805504d607d443e8f2307f20ff43dd8b6304d61eec0a3812316aa1b940fa86eb019221f41fe83f9043a00bc02f86b51c6e3c8c3598e4b0cd2065411386250c4e2de45be838f0b5e2e141e8859d16f64d6c5b981d120892d8e3128627178e2f2c1a78397009604a23ddc6270f752d56135862326ad1eee07d814726c51bae311826b0dd6045c15c8bcc8dd71b94334821d032a089c9b2862703ea1bac07f804b16ce02f443e92cb0d661eec7de814317111eee05e8073009e2f4c5ec814f02862e242d790bf17ce2f9411f84350e8d1bae8608b7e8dcb0874312862303ea0ed42f585a90aee1eec5f386e5175a16445ee83c117c51b960e8900b0dd61b940cf47bb8c4618941da85a90bd6087413580c907920efc5aa87bb16c6045c15c8bce96c7188c31285a91d1a2ebc2c88bde8f770f241e283b50c4a189c0fa86b51c6e1eec1fc838f17b52d562bb8e7716da2d8c08b859116aa07447468e3d201539fe02683969cef188c15c8b5c97b32f841ff8bd89727188c8864b6b86922d3a5b0c6c3089d2d3e1fd92b90d871d543a483e0843b031410e85eb0d862e641e48b9a8d87182410885b4843b1b0c9b286250c4e099413581f5043a2e645ec8e77042201349b58b671cfe408c43e421d8d864d94313821d17262d3c5b0814721222de25a7c625009a189c1088e7f072e0fe49b2826b03ea4dac848887d169a00b402f86bd0eba2dac0a08b4e96d71f642278b6b084205749b44b938c4e2e4c5a8814716e24c9602580fe843b1b0c3128627043a2e4c023936f069e4c929b7c6c3043a2e4c023826b26de4d943138b9726e6017c01680ff16e14dce21186bd0eba) (ReplayFast.packedGroup 6 0x54c62d824518be090462c82bf0486055662b817d014207920a9c15318ae317407280e700420a6c13481c882a7002c054801502a6074c5ec8bed1d6a318a0a9c0cb01d6002c05b80e318a601d4050802302a631ac21a82a317da2f6463181550aee0f541d9415580a2032c70a870917ca31641258154854703ac02880e318a601d40508e5d1cb6385471d82a318c615e480a9008854703ac0718c5300ea028400580b701ce03940118b4d05460ed46f042a39d5a3a642bb80310d99054e8e18051019603ac00580e318a601d40508e150e1238ec0a981559d9e317a0a9c24b18b205f4804858681d7038c533400b854631b48e180e318a6053403a80a10036019c1f180b9017603ac62b80510d9e1d741d28c630046002c2bb83b309360ed463587d918cd002e0758c570142006c03383e3017202ec1d28c630016319421980e701ca2d345f28c590b622da2005c2a318da10cc00d806707c602e405d80eb18ae038c62980a1085e054c63185790015054e0a9866f054631b4217801b00ce0f8c05c80bb01d6315c02880e318a601d4050849b18d605542884153854631b4217801b00ce0f8c05c80bb02a6317c0758c5700a2038c6298075014203642e88c630222126c1928c6b05760554723812e8ba30a8c63680eb18ae15e433f42a380ce054c62f80e301ce03945a685d10546186c0888a14854717441f18b4d00ce038c07280e702a6317c3658c650866006c05c80bb18a6028406c82a3064a0c8c15d83271bf6316c13087050da204bc24e8c6a8d9716ac2d786d50c3519fe219801b00ce0f8c05c80bb01d6315c0718c53014210ac005c14d1566002a2e8c01b00ce0f8c05c80bb02a6317c0758c5700a2038c629807501ce03940508b4d0cde19fc340861b18d605542d58c65085a144625f8eb70efe1442219c01b00ce0f8c05c80bb02a6317c0758c5700a2038c629807501ce03940508023169a0e946318de1076a0f441ea8c6118ce2fb4634803103a6317462d82970662486c0a682a11dde1acc63587470d02379a1d2c01b00ce0f8c05c80bb02a6317c0758c5700a2038c629807501420e94636857917b210cc62d814d18ba385414b83310f06486c33785d0874b0e9462c85af18ce3c0463243a581c6039407383e30036019c05c8b4d01d6315c36580bb02a6317c0288c5300ea02840ef86d50c361f5c3408c6b02aa1b3c3a583a50b5631923ebc06721021be614b8c5c8dab19fc151908087c74434210815318be02841f18c5d0da70a5c54543e3884203ac62b805101c6314c03a80a11c2a1b3c3c1874b0da631b41f184370da90f8e0718c5300ea028421080eb18ae0144367874b0da63194636842100ea028402886cf0e9638543c18f6507c612fc635843d0dab318c2bc85ca87c71084011801507ca0f8c1a5834907f2318c63083d107251b4e210843f088210ec6318c6b18ca0e9625f87d682a70e940a9910d01c6314c0758c5701ca039c3658051169a127430d85ad0df1054e1d2910d01c6314c03a80a102a603ac62b805101ca039c36586cf0e961b5436980d9169a31ac6fb8c65097e04bc15f8c590b5a186c1f2834b093e318a6fbcc5300a216bc37cc6f918b11b2e5a686cb18d610c42168c6318ca2a362d58b688dab44340718c5302a603ac62b805100ea02848058eb68d97319c21285868cfb19f430d43a5a21a31b40718c5302a603ac62b805100ea02848e18eb71cba1dfc72d81050d96318c1d28fc318c20ed493a8a8c8d97038c6298153093631ac63486731f7e319a2c3c49b18c503ae5f380ea84d32d34321858681d700840e240a1814208ac01081c5014209a4636823f01d509a6050822b00421b2a050cc57046a316413480230036005411e8c6d00422d342d680a118d6127487940a198ae08d462c823d18da16bc632823b18be09a41698c530576319c050809d01b214e425f812f209e1b52134cc57045e316c033801b045643c411d8c5f017208d462c823d18da00845a68df70b5a09a473c831aa1e3315c11a8c590476317c11e8c6d0456019c5a6936126c60c9413d85ad054643c29b1c23d18da10ec632843f18c60d2c2208c6b046a316411d8c5f0142036415d82d318a612fc09786d50e960f929b0c23d0bce31b29abc09d02ae2a2c14b8c5ea61710dc366930b17d92e160aa815718a6317c985811717094c2e0188b738a6a2dca777c04f0a6a109c06687470ea61f6c77783f91b9612f405152d5831a06242da46c3885231945aa8eef06921b0a95cc1511b99470e2148c66a31b10a411f8e5ca0fb053c62f504583a64a4a799c44d07f21b246e54eef819a31945aa842308991b2625e850c8543031408f805e82b30efc21986c902ae317c150857702b10a861df8433054205660668c690a6a0562150c57918ae0a8485046c9877e03342198053047201dc3a386b31dde1b242bc8c571f923154017904500c11b2603b82390866014c06686c89ddf014c06686cf0e8641f2033ceef17da019c1da8c67014e31a49a783c318c13bbe0338c67079231a2033c0671ddd02b63ae87d880cf319c06680ad00ce315c028814b047605846e68c6a9ddf057c62f46cd9e2631821d1c3b71ddd056639c83a2821b049403740ad80ea05646294067815a2fb45f38066815b458405680c5009e0584635815f18be1b340a5805d0d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x32c0098bed003a08ac128824918da316463384290136318c1df806118aa1ea404f85770b95027e0098bed003e032c00e824918b2319c04d8c63077e01840758c548137026c633801d04a231b405b801f0196004c5f692a30b2231841cc843318c9026e00e825118da007c633824918b201dc11580cb00262fb41da806118aa026c04f815918c5027e04f857701d72f9c84c409f813e03aa04dc01f003a08ac1248c5918ce01dc0ac8c63013605520acc3a517110556009839b07b1018601781d500c21aec384825c8137004c5f681d518aa06047d3401d98ce007c0098bed0136318c212801d0aee162c6368233013e03ac0ea8c550f52172a075c0cb00262fb40868029000e00c401787c318c231543a0857303021c2474781aa813f004c5f686b31c921bea00ec09b18c6007c12a801317da019c7e28c55005e075408686bb0e1239dc0e381890039026e148859100ce10fc00e401f98b6026c00f8c570b2209a200fcc6718b6019c0ac801f0852108c6368c65048e020405c401f98b63b1c62d801f01d6316411a8c67019a004c5f6804f02aa03ac62c817d18ba316c00f809f20fa091419885eb04e231b40fa81c282b303ac62c823500262fb462e8c67019a316c04d801f009e108421e843f18d631b49ab815580ee213a075c01317da055462e81d118aa319c0668c5b0136013c0338eaf01d6422c21e8437087e0cc46308c6b18ca31b462f83c500f208f40a78dcc82ab319c0668c5b0136007c0338c5d02b23abc0aa8421087a10dc21f8c5518d63194636817900f208f49ab81b082b3317463380cd18b6026c00f801317da013c0338c5900ee08d437486ed1c76086c0ac80b9084210f470a935718d5056604081590ff9086e62c8077019a004c5f6804f048e09146368c5f20fa46320acc5850b1216ea0aacc6718b6026c0098bed00ce3abc845843718c2319401883c50dd5026e04d8c63003e004c5f6806718ce03341df842502b2319474f8e5b0eae055462c807f1d4e315c2f5844f18da3ecc11e85cf2116074462a415598c6007c0098bed18ce05646328e9f0e8238ec21280cd02aa315c11a8ff90d4e05ee1418ab682ab077c0ac809b00ce41cc0aa85ba82b3026c03380811d4e315c6318dfb00262fb42f58c6d18ce08f42e781d118aa17b45a680eb02b219b410d9297035105660098bed047a173c0e88c5501d631640ac8c6b18ba0efc9a58c61068e1f4a075c2412031026e631801f00262fb45a6817b0cd60f8c28885eb18da319c2e88c5720e64d6c217858f0cfe319421c8c6b02b2316404d80eb0c3519fe0098bed019a3a7c72d8efe8ba307d4210801317da08f42e781d118aa084462c817d0385173e0098bed019a2f2a288c26b07c510be9618e31044d0f8e00f85eb18da004c5f68c67077e03349228421009e002c033842f18ae0f8c62a8c5d0662317c14d814f25863ff462c92df0d6e3cf2217c01317da0efc210823d18ba0cc462f814f0d4e319421c8c6b0fb219cc2e7875a87c73a447e4417b969a05ec1f1924482f707d400f8421169a17ac63685ed0cda084c10d8c5918aa05ec0e143e3866e3172086c3bf1bc5007e633801f0bd631b40868c570af2318c2bb83e307323194217801317da019c066851104823abc138843d042231ac62a81d1005e31a42c3c3c90a6a3c1c6f145118bd631b40868c570af2318c2bb83e3073216da219c42f078a2daa1f1c10d18ae17ac636823d00ce319c1f18eaf0936316463580770749007e0868c570aee019c2f5826718da319c11e857918c6007c1da83d118d231841f180b9010214ec36143e3887a10dc6358c6500f20e9200fc0cd00ce470c0098bed009e007c1cc843d18ca31ac03c8e3d18be19cc0ab8ed8874b0f446308c69076a004c5f68b851ddd0d5674e8060834307440bc802f1bc6068415fc6e70d75007e05c801f076504362bb82688027319c009815118d6126c6318f0116fa3192009c067021a316c06a8013057e0f8c1aa8c6d18d610e452b42bf98ca3c0415f8c6286ab140c0868c5b1e5631841d2843307aa42ec1aa8c690a823e7c1e1891114ca315a219c427021a316c7958c61074a033463183b7068e1ce41cf43e38876091c7de42bf821a316c06a8a58821b002c0338b4d057e318c62e83d5024a043408a806d0156125c14980191bc10afe15f8c6100820f5c62e812500d90e9629d8c68857f0d1c1db84251d66033462e80530016019c09281151cc60a0c62f839f0e7e396c3908e5d0d3e01d47d242a398c6315c1178053019a108455a8e8d18d90626636843b18ca11046358ce9069601e402980cd0842062462c822d02a21a92148d2d5145109a65f390a083cb00bc150400583a608bc065800b00ce1adc3768063000a045c141811482ab09442c5801c82a70d34513412f82a23f02075c29118b9039e2d78c648143319c2138c6a800b074c8228005037d002e05080d9169a038c07280e718a601d400580eb02a631b41238253049a094462d8c5f18b2315c06582bf00a20554631849b18d62a34632812f085a391a0aac00b02a631b41288c57048e316c0508051019603ac0718c5300ea055481186c682ab002c0a98c6d04a6038c1268c5318be316415f825102a9054e005815318b6090c62b805101d6038c6298075014207948e1910d0d8d07960718c530016) (ReplayFast.packedGroup 6 0x19ac6f44deb9e2e3db4713838d1bd53a7671e85a11c7a3a7475a85a30a262a4275ac2e10cd63a7a759c43503853ab62d584d49d3b38f432e82e105c63a744e185a30cca19a433585511d4e28344d882eb13a6165c50486311d3e140c28989ff08923e4a74ece3d0b463a72754c2eb0fb93a9e2358527212618fc343911b02b62a0a74ec2e105c619ac33286510f7a1f1c6dd878d1cc23a7474fc5471ea13a7632e85030a26391c8cd8e9b82e226d2723c9ab137a409c50049599c8e27ea4abc95712b13a5e2d585ee9d23190c31c85a89d1f19942f74e8d9c6227ea71ec6650cd642a471e4e778a8e4aea730c5d52261391e4df8173114d38f62de89fb05c638c60b889be8e7f1cfc26d4e1785e21eb26fbc0f301ea009a5f3c5bd17cd21f6066887c89d313a48b94cbd8c4e32f26f3c2e125d5373603b92fa97f710ac5fd4dc587f6410a353c69b0d4d0e8e21283a29b4f1a347a3435b81aa0d6a6d2c4ff240d003e090800e9a1302f49654ce984d63b2a654c2a7255d325e31f931c98eb01cc9624c6d88c64bc2635c07b262931a61db906a851b1a4c1464033818200ca203c4e9080d319e27a917887d713e41f54c6585c648ea631c4fd0a91138e2718fde988f06a40d6818325e5310e30e89f69173012470b433381ee03ec025918e865f0cbc199866c82b3056445c83c1077a0ee4621415982b2318c1e383c3188d318e6d283c9188105660ac8da698c340946c34c5f849e072a62ec4eb06d212947ab495d92ba389a62dc70f050d316631a928c8faf09ac3eb923a98af17148b84c5581ea0e142464c53a55a479a627c601050d2fb627e8ed28eeb139c096877497cf13bc8b64be5875a190c23184a097b3187486b4bd38952472a5e5c4fb0a7d2e262a691e6970b16841c74b7d8c3e15342de8ddd1fa92dae09592608677189c19d4b698952434a0acc1591b552d368c28ed683130b8c34d818895930e3c1ca80471bad2ade0a8814f0fb92ad630f862115912ace2e09096951b13fc2444a8b80ee3982533c5130a8129968df8d7a94b34ce41ab4a5781b64872514c1f10325289e09692c8942b15348a4495d88c63db4244804b0726008c1a9834d0942058409181151e523f9a497c2f112b91ece32c82750f65244629388f588d63d82460c7a123cd213e2a585f318ea16d23fec0610c2a4b023f4c2ab1fb51f5e0d48e8903591f4e76885b88f8713ac8cd47a988ca0fbc7c0848e8eff12bc223850722f91dae1848b630bb91d2e2c592bc8e8338743f087170ee64814161473f826e04f40ae84d48e73012c88883948dff020c0fc8c968df727ac07788a88df31a747f546eb8baa4292374ce970d0d1b9e6e583d88dab0ba41788a9c8da7043421290208da31e9c2fc85648d9b146c2a046cb85c207bc999912a8d874a3498d91e68d771a4c71346a785c64be2080c1011d851a96684814319511a7e02180928cff17d48cc45d18d3219b22e7c5d50b7718fc8fe458f8b72089c21d90028b1300940f9824d20f516161f78efc8a23157c030450f807e01b2227d1ef0acd10fe32c91988867058c658442f83de0b8411343e389fe3e221d2c6991b810cee34c8f8e854727cc4718943214627d2148c5d3252109a62ec8eec84bb0e2483142498bf2371210dc663083d07962f88b6e837f008c83c41bd81de27920dbc2df067906c645e88bf094a23020d5c8b70b690626135833a82f7313c6288673187d056645c83c5189105567b292d10b6504be231911281d7170482c40e78b82021427986fe81430bb4861409f83de16e204dc0270abe07c4030c3ef0b7100a630b860f0549007e06e8138803b03347884013808e4902005c3e91e7100160098bed22c2018462b80292016002c00280bb00262fb40278c5d052e317c0a7823b0e8e01dc62c806118ae004c5f6801f03a23154002801d18ce02ec8458c61250217ac35e8c6d0eba470c8468c68803f018462b802902160a0c0058e4b000a319c05d801317da013c00f87e91c721adc62c86f918be053c11d918d0e8e31b421180e680cf14e4287406197ce00a600e806118ae09a4321802880c300140308c63093631ac0a88c67084e31a429d801317da0f242a0800b0176013c033809f075a244451988690135027e4978a51106e026e0db874680cf0014633806118c631a429d849b0a8231ac00580bb00262fb402785772616319409781b9037a23d2030c00b1c920074633801317da0efc7e18ec68053002c7248005003a319c054801317da2d3413485771ff6125c631900b1d35002e634800500262fb400e802918ae09a432186b318ce02ec052800b169a0f2408f81e5250231546308e3103020a7c79140298ed61acc002801d18ce02ec0098bed003e074462a8c5d18d20f2408f853b05424a0425b802918c211d4845857318b2395c11a8c63084a3aa4369907c803f001463380bb00262fb463483c9023e018a00ec01301ae0016633806700c2318c00e8c57003e004c5f6849b18d231ac1e48535000a1d5c6d4406780c2318c24d80a080c3319c1cd801f003a315c0098bed00ce2f4c1518c6d00c2316403f90b280c3007462b817d00ee10940098bed077e007c11781d30196013c76e842500262fb41df801f003a315c11781d300c206fc3788e4b0d6641140038f1a80c3007c00e8c57045e032c0bd401d803e)) (q (ReplayFast.packedGroup 6 0x26124bac5bf0b7a25d2750c5eb252d384621d90009c0315347ea4da387de3ce2681d1130c2a3daa67dc6310a0a38323d5c7ab16db2db48ed89e68f57227445284a311411d7e32b865913511b6e09688bc833f0ba470892e683170b8c170818b033e120c71e8eff05c60b840c5819f090638f4096817113e1120e4dd812d1341067e0cf85a70db638f40c582e105c619ac332875f0a0643f43d589091a0626ec4da89c11372141425189c522a2120c3f4898d0e96236c0dd8cfa9a0719940b887aa981717548a84b6d8962129c4e4475f833e1b6c71e818b05c20b8c33586650ebe1eae4de89ab13fa05a445287e9132e23943b4c8bd1bfa4b9a3afc5a70b4224247468171137626d44dc84a323d106c63f4889c833f067c0d8412f825e2a4236dc19f0b3606c617189c31c7a06c2161c7170ee60b0c30187aa890705ac44d440587b631c2200c219044215d47c385b8857f23ec53d419f9c7a0b84171819f135605c44d0419f9c7a062c8cf8b6d0c3a19ac32c819f13e204b460589e708b2100415f86d70ebe1f3c0a484830106101420f89da857f062c71e82e31f1e067c4de89f1025a395445e82be880327c44f38459025a19648cf861d06c2120c3af87690ece1dc436d87d11e8a05241ed84010106106c4ed4c0b9c7a062c0cf89f1025a0b8c4de8f8f0cd619a47b680f301ea302c68187bf1b463ad470589969b4720b42ac913513f9340e38b92c9057d302e17482bf8216265a0cfc18b05c63ca47c782e316da0b84332812d02e23a840cf89b9094a211470091c8833f0b8c1708f8f031605c440b816f025a045c335866903ea118c7b680f3091204f47cf810b131a0bc44e2863f1b4637dc45c8e251bd2003c6818cf719f2302c257819f057e4b7a7cfcf8f05c63e7c085898c9f3f04b431790ad25913a860b885030a0a271431f8687021604247504f8f9c7a0b8c7c78f819f0222927c7ce3d05c605ac0b489bc9eaf12944224f1b8bc23ce25b6cf8f1c7a3c6c5b68f5705c626e40b988a09f1f38f478d8b6d1eae0b8c0778f8182e2226a7abc9e701de22927a8c4a51e8d2db60858b6c9e8f05c44dc4f2982e226ea791c1df0b712db65b682e31c7a26340b889969e3703b43358f6c9e2325ec013855f1fcd13a682584e89bd7030c6f54f0785ce173a5b6c2e305c22db44d08e3d1dff05c44d54eef86fe49ba5b6ce3d05c63bbc076866b1dfe3db45b689b89dff062c1718eef137604b477f4f018a0a1d0277fc62f0c961efc38b92c90f720b9c2e789c49ddf0ba4777871702824b22777c7bf1c153bb621d83f69dbb0f6c2db4ed98782076276bc12d13ed3b3e8b389ee9d9707a42db4ec78046006407f4eb59cf2042c07b4ead83be31da701c4f1025a116470192c88e8304b427387409d5319ac2a44e9784ca17ba72bc04d0ae6395a723cdef264906f60de88a29c7b19ac33285489bd70ff421186be95d322ac07789ec8317199433590a903152a9e17682eb131522ce92989b28f9b05c44e1459f93421ee44c6452582e227120c5c2e305c2062c76583339d4e27120c5c18b05c6167c4e181b182e227fa0c5c66b08d63ab426b8503031618741718655154e0ccc0d8878f0fc240ac2e285290a4a49cc332910886672a9c17182e113422ba4553866b08d63ab476182e3031619a445984b31f0612241a7804b08d6135c2819273113613b419987cd05e2157c928898c91672ba40c588b295d32a9c17189bc954f19ac2358ead09ae140c17182e11d9605c486e8e46950339542fb925894330bac92e9258917f18b450c48bd85d24b22459c4ed2199167e17085a51d96167a2d2c54724c1167e332866b05c23b1c484818b05c6167c54089a51366269c4d586551166169c4d1459f8cca19ac48491890cb2167c2d385a525ca1c3445e89e313aa22cc50048bd85d605a40b888a50fd2265c13a8633051116960b889e68b3f26dc4de89b90c421edc3cb88b3136a16942cf89bf142a2702459c62106c611242518f85028e33fa0d8c4f1154d062e45985a71d6a144c28182e11c7a3b2c6f5818b05c63b1c75489e1117a042c0d848bd895a49a2459ce3d02160b842a3846b25823ad42898deb03163a5c4598ae9157212c445e48b3917e2af425388b2917f128c25588be9d2f37ac75a866b1d860fd407d85290a4a11ac9398eab1906086471e8eb50a5211ac33592730cd23a5c92885b5011209a274bc6651d2d3aa64db89a513c63aa44f04ecb8cd63a7271ece3d1d8f11ac9608ead85c2151a753c17114013a762a390929c7b1994334866b05c2062c2358e9d1c7a278a74ec2e3031626dc0c58991031619ac17089a51d3a140c74f4e9da17a05c43f089db0e2e4a2c9304e3d8a4e44c47568ea69bd70b846f5866b07de11ac7c090309bd7199433582e3031642a4498c56f136d24266f48e268adf05c44ed4237847608dc699433388d649cc0c9cdf71ed9062e74e8f8308d60b8433586651c7a3a746f58e7724e60b8c334848921520e342b9856f06f63b1c74f85030a4a14a40c980e10c36009c199818f03164a5c09085c51d56303c484917111d9242648481711261064e332866b1d3a38f49a482e30c8e11ac30990a90c863b1c244837b0ae649cc2928529032637dc0e68fe11d5609466078890839b36cc0e68251252d064e2b7857303da064c95e92969d8f) (ReplayFast.packedGroup 6 0x317635382e31dee2aea605c9cf156a16fc49e84bd12ce06c434682e31dee45e255acab5036239dc4e54ab592ce302c183c3071569302e4d189cf0c3a17f409684e7131e1f3c72a92c905ce32c48a789d095a71754313863f08c6173c88392cf228d2afe6fe82c092cf259c4da496f8d1a06c477b92f912de22343ba496f8d1a06c497c8ef7157e17044b7888d8c7e22324b3cad312cd29d60b88a7495a304b4568488d8d1a223228bc4fb0d1e145c2a14adb89da2732539c4e714e52b6627984ed157914ae29580b887ff0ffc56c83fd07f6327a56ccd81080632821ffcca31b160ffc6c14309860e06bc1844ad3a4fa06c253cd15d13a106c653c81b106022b4c31b8da6952b1a442918a95067d2b4e0d88a7906022ad665885a8952b09bc3488a948ed7325c3b54a959bf617749064a9381a6025a53cc9b5101e259e0b889cc92c306748518259121f1e6c37b8db0911b17540f7888c915f0b9c2dd488da28e1a0a436c0ef113921ae2ea83ef0b0a40a40c8860f0496369a3dac4f51fe11dd62df896683632b840d846118baa145c48791111d82184432092951f3a4afa33fc67f1fad1a8e277836918ba17cc2fa8c7920cd1816256888c836327244d1917d0eea06c43758ab5139e166c4e591990c0a237422c85fd0d462742302ca3302d642dc45741b193921dd443586050d1a27340b581b08c0b1dd44d1859b139626d422c8ab50bfa273c096898f13a2153430246a38a9a09d431a81bb0f6a4764351460584ea18d430288bc90d71dd431b862322fa13f4769927905ca302c644868d0a463aac7e94775939225848be8775192e21ac252886d14f121ae8cc8c9710d629e63b5826f152642124a9d1c114f11dd654a8961156a17f456c8b090eea2b4456a896b0b7e1e9c3e08e1f15a6176c8528db714611dd64e98ab512c22a544d18ad9161211644e789530dd61dd24a9c62f127a16fc83547758bfa254c2df917b0eea1efc2ea85031c3e2b6a56cc9cb13a625848be89a3139e116455a86eb131e18bc8b185031c061ed4173854d1962274254aca9512c12a661358a978baa421254ad0d91527176c2d4496193922ad44d1919b2362258481590d10b7e2a4c8b58ad49527116431f868d0bfa17548c64961961225845498171159d258655a85fd08b22a5c56c8a9b12c22a542df90970eea1efc2818a9895b32b642df817112d92b664e984590bfa1e9c3e08e1f02e22b6256dc68d21721a0c3208a3695b317f456d91cd0ee92a5e54b817115b143468688ad8a3631a342ea91b10bdd2a6685c8e1f153146ce63885a8a36309b42d490b9196231c463b8439265d16562ab85949e330f6c78c519ba2fa466627e8ff0a32f077c2da47b38f66158c830518d8d06140c3ba517da2fa271a884c68d24f244228bec9c922f2273c27785d522e6268c8c6917d139546361b485bd206e27428bec45922a2140c3c8877124f5451e77e9147252945e62d49173a17232c40b185db0c7a1a342ab8c7118ee4bfc6e58fab0b2a09b42f7488d97ce22328b6c2e30685459e2f492f885971544312902922ce18442f482caa2cf0fbc2a885b903e24b048a48df5059a0e2c1bc91b09e0f37d41bb83891e0d458630b82771c8a16d28a4d2c1026a3d841f782d30fa616dc6ec808b20a53ac60f79197013d0f9675883e4891f0e347fa848ea257026466e804524dd17f632a85fd13a939865648df48597222c2a8871b059637d22fec5fd15c31a3473042cb80c20e2c0f882cb08e52b2e565921115c1444627a85170c2a183c26a85ab121d3e8e27a85170baa3afc94a890f0592181c7694f0787264b0409a809a9c133b4430d490f8a2e3e8a38dc4f90cd917f634685d50bfa1cb438d8f068bfb195c2ea91110bfa17c43e0870f0c9a2b54703859b05ce0c444878ad31c1228c2783c65722562a4c783832aa28f157495a512b8c7e4444889c3011b4d444632c89a2a21b0b4c09d4c41983a15e462051018776353a878c34706d5335e2de90b29987073c59b4c0199ae30040e88cc2a1bb13d42e84f7d89ee3df286bc6630bdd434e72586b3208942ee212839ea16b19046d350b38cae49fa62ec5bd18b934962de854d228d347e68f85791a4942b634c85eea127139c66d508b8aae1784880507da05218547b0507983aa308a839c1f105b941ae8cf875f2331418e30d82d525b523de316862f11ed41662d985b9049a4b6a827c275132d1dae3b583090b753416174928d1a0a44d264dc18b0451212664d8848a097050c0a080049ac7051c6554c9b828e050463740c18182328c0678c9a818303040618d62a08719843348342a0573f044b850258636441c1924c7f80e601e463f502385c20b5a738d1d51ce140666fb848c88e7186c238c47308e2009a80ac42908a524263498908a01713d434a90a8a01342449928574a00710547904ffd813e10ec7a54ffb808a06b2547c6550cb22a3a0f1c17d046a078a7fcc55f03da16d27efc2e103de08927edc07f21690b460ad82d115053f5633583429f9315742af8df69def189c77b4fc585be0b5a7e0c4a9094a25b27dfcbd913fd3ece4768fa5833a25327cfc68d0bdd3e3e32a8b7c9e7325ec8d94f1582be3c547204f2986e60faa77fc077045a3972758ceb1253d3ad60f79296889f16fc12c819d089d261620d906f082d25d64ba8b030b82))) (q (q (ReplayFast.packedGroup 6 0x4640ee50d18a9e32f2854d0a1257a17ba457c2550bd622bc195509783762702835c4ed16dd419e46d819d12752b7e1b091a28a5b2b7c500452b8a5a14aa815c1b11599146627a85188b4b19242d2430986020c22351c4a50d453e8e8888fa2a02b033c80a4d058c5a3412124c5f10491019e21380669de303347784ffb82b64432758c2e11d613fc628f85408a471a3c2914c7f80ea31fa6d2c4671b49163e2c785b48da3187c36846c38c6a1b0a726c04f1c992d3e2118b4e9acf140c6b3495d8c722572075c4f301d5161e06485869f8301ec99b46d3877e1b4a124c65b04911bfe12a86fe8f5313e43d44fa981963ea200ec1510039019e0a8806699c708b467141c1847a0702778c4251de125c68d792a492d325a44b84c75a24a31d20f5d33b03d53e768d791b69e5b1a647a7497989ce27624b4c9691f8212bc4bc48c780960e5a25ac4a9096a231a780c3ad0c86118c52b8f769da705042714ec18cca088a749c8e5094a238273bc997094a264a343c15f0d0d39ce2968e929bff12944f44caf826632bc26c861924b532be09984da95a30b8c5688ce892cb3aac1088b7892a325444b245bb9e1e16ea5b1c26f14d3019406b45dd94d232ba2ddc68d260617742dd4abb89e22aea594c31516c52a56317915a8b3f1a0454a44838906167a589cb13094a2ca2528d15913d5291652884a5148911b6011846d24392a7e2788a9e923713cc276891a910b0b7c4424a3d89e213cc51e4c9f89e2327a58cc4e509d62c62080c1011f0528ce42881bf14652a0e6ff92ec947f13cc2738a3e8a53118c27b84d509b629ec2948a828cff19fc720c5fb08fd23be47786769bfb0c9419f4dbd85c236de56882229b17034c34f4d83a52e3b942f383f692433f2c4904d81811a106a131c26305c60cfa2efc4f109da279a18bc3170bbe47e2650c5271e5915162348544993f13cc48b4921838e090c11148d5924223522a2cdf7211d146628c8544969b044407b4aeb8c4a154473c4adf93560bac4de41ab9f9606aa45bc1c7116e38a256bc5c112792b4689c8224959f0e34563c97b1fcd148e32083190a461a1a562c5bf087d2b0e2de928e957b13d43364abb89e62baa0c8c1910b6d040623284f702012ae630a84d4953b029c055852e8faf0b8c3eb4a7b8c4e119430d42a5854a29de1868f0e94eb062c1134a73a5de4462248c4ff0922122c24483771bed124627f846708d237dc1c4849094e313e482984d5011611c2537c2231ff6089252ec21d1c81290e25684a9113928d631584e10a0a37ca519cc6d07263e3250fc465143d28c632c917a945f144c67e41b785f606da50fc627169925b632a8dbc92b70c1405c495385c2499a462d10b227648522adc46d0ab5221617f91b685870bc493b8505025a0b0c3f047dd8b4a274a2f2d2210cf1169630e85fd0b4a263c36a85e50fba268c4e788850d4e31744628adb0f9d23162df893c910b272c178869b0c3a17f47808c0b0b7a16fc55e896d05c63bda3eec5a5131e1b542f287dd0d360bc491e8bca904713ec85447dd89f61a6c53b87dd215229ca3eec4fb0c4e43542fe917b1fc6256a2f2c6d5131e208c44285e526321f74178861d118a2b1c7808952918b12944e645e5910a273c46285e509e613c47b48ab892a72b1486a871719b61ee497685bd0256077c3fe8ab8918b187486a8cdb12a616f446249538e2e336c3dc85bd025a283c55d488594ee29c44a984f1141e469453748238daa263c4d182f111091f7627884ed158d1ece271814110891d0622c87b28b4b169436a8a3703620afc27d86990e3348f42a146d5836227522d2c1b1057e1f742d287410e324704521931902e22b1c27888230b7a2af436a92ed2592077c095812d0ffa2b3a411c61d19b6328238cc823143e283c38c8ab9145b16f49544719941e13c45ec85bd145a1ee438c87c11c1528b6095812d24c22aea50fc1b1143e1b543dc4a1f825649845684a0f8d32318a411c69914ee29c42788bd90b7a318c53747418b4a1f740d88a7b153a2c543a088bd0dab1c643e086d48e8304ac096926115ad16963ee81b1057e28ec51a8a0f145e48bc27885a514621d042819163234a28b23eec1b1057e287c3ee8a3314ba09d44114a5d94ea2972519ca9d02e22b7a3eeca1f03620afc5198f5b0fba1efc281888515852b8e0fd816d15152b0e2fe8a7714e24b942de8c9e94671a6431781b114f62b8c56684f1087e16f46318ac2943f06c415f8a3b146a283c50f8a2f0c561f742788503087e05c42de8a3322c628b2651c3f50b6532863df86d4910b09d44424c9fa2c629ba62ec2f11b7639543d68503259204ac8434c0b825a139c47d4ad38d3a0d0a462ca911ed2271a2d2c5a5118923ee3e78e550f71230e66d87be8dab1934736862f1475179627884e715890c1e2f185e501710afe15f8a1f057e1b5452e42bf857e0ba447d8a3a83630c1c4b38e19060e259c0d8863722250cbe0268f768363302c183863712ce06bc0d8830b15c22b4a185cda706161754346862709fe1dd419788c298172a644b34ab5844a376c7fd4a379d3627324b7c61f109525ae1259146860f0c1c4e9477584de17ba183c1b112ce1dd418086272066137c16f8307196225bc2fe88810c3a17f47398a368eeb259c34681b1139e2ad42df85bd181631743ba886b12d5) (ReplayFast.packedGroup 6 0x2a841588033235a253a019c64911161544937837b071a2a84019882309ee0ac42d1898114da064c0368aa5949222424c0c6491549208e34c8822806749bc1c6837b0aa2222c3128aab006525fe4c090cd0cae2d7c57b808512fd2aae30c8613235a41641fb80b7015602d496d898680671924019926f071a0dec2a8888b155629b40138105208e192415885a300da2ab41fb924504a12ab6823864905623d942f58250955719245508aa58562253a019d26f19ba411c158869914c6175c2f590011aca348c6528d431b1e363411781cf00652a86937837b0baa1a3495b8f6494fb2c2c25485fc947f29f451f4a879c821e3a205c4f30815253e18e926f19ba32946bd894f143a02144f148cd894a233253fc5e90bda3d947c38228944730bc69c8d791a3a30cc0d0490b94460afa47cc7c90e5e1efc38b88f9120644dc4854a4d8f921cbc3df8717149a2a1c89b8aac94db411c51441558722055245dcaab02e22c3a25ac4b5159a12b445d4a639eca17bc9229000949330dc69181d103aa350c6b285eb21dd240634e8abc91ff418452482f105da11fc53184571ee123f647f88fd120223462549060838716f42df88d0836b0bc473687bd0e161efc38b831f208210d4315930104ea4bb414381df036a31dc0e185c1160128764a78a110b822ac2174c6590c5e218c550894f05d2170455248d591f22354440495f920629b450e8a7f12be09642e0808511022d4c5ab8b5903a23cac5984a9fa4963a8248ece6d17b21ef45768c9f147a2a7c3858df091a7234c2e0891ca3ff49c468e51fda52e3d940f980b72001393e0f6858e9c733aac8e641e39c72393c0f15005873240142db51fb841247fc86151ef96f204e24b5c5d50d1a18fc2e78ef912d61a0a579c63503764a248514aa18c5e09d47404a8595e628fc5428d05154147a60e78286a3b706748934d2586d234928ecca930bdd06360e492c3031a4a52586cb0d06d22bf2577c38b0ae92b2e5778acaa3a702d409d4e2f8c3e38ba77cc68d0baa3be46d3435f86be009a6c1cd83069e3b928e6c5d51f3d45ae2da85b70aba0fda2f3c5e70b65407e9938043085d3be677c8682821b00bc0864a7d94fa36d4550468987ee4b5c3444f558a963d524c3c2690b690d7e238835e92ef25dc4c34f85804e0fd43e94ca3a03e01fc7688ca3004d3c7634692b507ee3afc05a8f1c9d3b17cc8934b058a9646da52ac54d0af929167c291b68dd313c48b546878c5a18bc52245278a4e18fc74e86630d0e1ba2512c5bd0cbd241e52a89071449261e58285c1130d2c8632a86571641258e2de85bf12c5472e30f9322882f435c20b51c985ba3f5c00f511d8c2a40a2191c2d706463f5e16b815b05b93a961cc8ea50b653e16010873e95634aa45084a5f873246fc510c0252391284650882f105da297a508ca1105d62882544c0b7223915ee2a6857b1f2a159a23cc7b71f0a3f5c3cb84788b1315742c4904894ab2a2455882e914a947262ae91b6a38730c415f4c5b8c6619dc62d87e2a36319548e94b119e4e04248d84b0b8caa195c585435f87ea0d7a581d31704452bbe5778b03162129262788a129447286c2548a139492288c17582ed14252c0e1b1836716052bbe1b2836715dd2abe0b58169155d470630a933f08d1232e2a691269163232c0b888b0a24f187c89351bf876640141cc80b7032146de53585b282ab49045358154a36304e47c54e67a486399c16c458b8b1616d2344c5e70d11466e207866ca31b18fc2f391faa2fb4cfc738504987da16e2492c4390b6d233625688cc9247249428289229ad715cc2d44d6982c60c92616c0a7064930ae1dd8d2c983b31dc1cc46dd983a1b72614cc2d18520f1c1e48d68985330ac1e18c28985b35ac6164d5b8a3e146c6fd484990922fba670cce120920eec1e28d9a99c3365c61c83bf1b29156e2ab855a996f32e45f783bb18f731ec65b80048ab7356c2ad802696bb0e648028f6496ab2d545ae8ce0a2f3155c65e515f97fa073c5ff5101816a3962489c02307292436486891325522452424c84903a2177283cc4f322f5412661d83b7187940be619902ea08f4b0c3a592968fbb30c43ee4fe389f63f8a610d26f24823b9260ecc1d18420f1c6a74c1d87920f0c60e503598ee4a5c2d4502f9b12412461b501f8b6a16dc0408ed09ea73d4c80f8c1703a6346a7a9cd3720f2344a745cc171a620efc6974d7fa06a07441e28d2a80bb08bc02e4d6b9ad635c236ecc231aa20f146ab40bf817e1b7202ec0c703a60984745805c983f354c60f4927a19a249a60acc13182a0edc6084c1f984230741db8c1e9aa7354c1e283bf1a99354e8808d5298c303140ba4c3198c230c48178c34986735fc61a83bd186535fe1e09046986335fc1db8c308c4318843db879706ce15942ff8fd696333d4c5634afba2be1932579cb1915e6138457d44e5913e1394451516b89ce2c2a4bcc4f312f129f627984e714f92a8627984e71541456e27389f8a2b313c427389e49f4313c44f745599f4215645154587884e161a368c64d0f7e1f043c986d08e831d843a0514f8a0615028a3c65911010c4e0c58313165301fc03d82268627062c31f8c9716520c4c755932b017144967fb8c18a233177c440511386c20f3a888cff71e5608a2886c5a3114d441e45084a511490fae1bc83eaa1ab)) (q (ReplayFast.packedGroup 6 0x44ac1b08205127a251449f8449079d08162cb85c113be26440dd8d13040a32522e1c93d095e251221fc033073a165c47b891b11ca260446e84af17b210fc47688d90ab70c042e745279566237a1ced28300650ace5ec8b6f034319644814179a192218a06cc9db095e271a01bc9d1095e27f2019c5610c921544937803303ea00dc1c3837f0562411c0c5911101b20acc1288179063a242c68e8d39185e35e41e481a08567062c937837f070e189453f871a82f31924019803705620364937837f03164444823855121c20e1c1b0888b0c4a09442c78e4f063a077c0bc855b04e619443df82b30e2e1d848ff82c111f905e68238649056249bc1bf83870c4a46d453f864b0cda103c0bc8f6481b349bc0c583790aa24384445862501b218fc128858f03d23be2159c55124de00cc12887bd1b761efc3b08037070e0d845099061149a23fc4ca425185c207bc2c740d987de40a403081ed004e11c47a08f6101d219f201bc03324de154444586250ac21924293803701b2411c2d182b1031623cc18e81f50722391c6f7890b05020944752911114450946321855b0c36011c235813d10ad0366019818b006e149c93788f303ea1544445864921be0e0c1bd8b0303da009c15890470b2e46d432681791eca036406d8f8281b3154493785971d4a411c18e8561200202ac9a78c33057e288a01bc52724de00cc47985510c4a192445d803708d6062c06c83911c8e37bc140861b0c52190c0e682b10c9629fc33681791eca3e1c2678fcc82f31ef46dd85c50bd608a47fb8c0f11de23e206cc033031600dc32488bb24de154444590df06f613dc97c8b0303da064c1599047067649d42f68250806f192401988bb24de23cc01b8e471bde04f4158923919bd00de93780330aa2062c2c781df1c9e149c47986530c9222ec18e81f5111618942b0861d21be0dec01380d90562411c19d86510f7e1c5c51f878f0b2e3a94482866d090e35ec6918d4319be363c6c482bf120e25440288179006e11241ce85c3142221cc00849058bd217b47b2822907ee02ac049482388de208a46ac66b0451149e937803311e6149c46a48f3a64e011c21748bb83ea49bc2b083b507ae0ac482388ba91ab00cc9378d8303de25aa45dcd231a86363c0d08c3685d31754174834f1ec9208e072911a8a8b17f456c8b6e85d3175478e8f648067165c2a8888b0c4a00cc174902909f217a433682cb05c90ba69378033070e19242d182e915221924174926f006615141c3904705620d8490c87bf0f7a1d846dd88231a46350c52481cf1e563592411c92b1046241447989232179208e83088e28a8b154431292950baa3d94207905505ca0b242e742e9941e00ce2d1864900660ba42a28a671521151617480330c92168c548803305d2168c93788bb14fa2a846f78e470e4a33742a890470c920ac434c8a63247e29ac77288230a8a327c5ec88d4904749bc5508699247e3b9417487250aa2298c53588bb0b4637bc7238cdd208e192415889810a8b303c556927485d349bc445837b071a15147c1894f0a8a49bc1c6837b1116249c2a28917236a1544411864d0f7a36ec27b8a6d1d3e140c48c8aff05d1151648a926f071a0dec01990470c920ac42d18551111618945508aab1176247453680270a8a2434607810524e92436324891b121a2f642578932923b46d417286530676218c542891a922b49bc1c6837b111624547c1891d129f036c013491d922a49bc1c6837b11162474493d1ad031e0b948b39296923b245448b91b50c9a1ef46dd84f70cba15445368e9f0a060ba448cca1d1c390ba69378cdd208e257c174899e922f49bc2a885a31d4a425248ad26f071a0dec66e90470c920ac42d18551111618945508aab1302303c93a934f014e02ac8008f650bd243fc9378551004229b409c82e5065a121c43048bb8baa1a345314545a4de0e341bd80330aa2168c75290470c920ac4445862506760b948d68a6d08d2151430d92750c5219343de8dbb10461a642d1926f1542298c6198bcb181e17142ea8f6f122900ce32485a324de0d8401987251bde253c8da864b0f7e1d8448b897f124e246489e867f219a22ea48cc2b124de222c31290dd09ea0b9448c80411239249e64f867f124d25fe48b864924de0ac401987250b46253c8da864b0f921cbc3de8dbb1bde411c4bf8981159a328c0208c0f0bda2ac2566d26f129e46d4325897f0f921cbc3de8dbb0bd22ac65588acd0b822bc64a28aed82e224ea566c9b7118a2642558d1df129926064c088de923b189486e9047181e17ac48e497f94ce245a48ed297059a498248ccf85248211c416684da922f192493782b10066168c4a791b50c961efc3b08def19ba411c1b08551123244f4280897f122e2a846078041123a0552550c5ed0bd6298a48ec64924de168c6f78e470e4a3374158924118423d942f4832d059a218248cd26f0c920ac401987250b46253c6f78cdd0aa2411c34c8a630bae17ac80091b715422ac46079275123209cc48e8af112fd2ac664f897e95431544019872524de1a6453185d7200246dc77285eb0c920ac42d18e47129e46d432587bf0ec237bc66e904715422ab648c82d510c12a861b09275181e245e48b89818b82233a48cc6991d522c4248bc91720c224624a7c5d50d1a44c453140338c92222c937837b071a) (q (ReplayFast.packedGroup 6 0x6d60da8033140e278c2de89010c3a13cc2d28a01125622b425986510f7e336c49989b2925713cc2de894f125626ca4a7c65910c6042c86445a5836a169448041b7854e06da2d2c9e30066281c2d288ad0c0a248c4f74933920224ae13590748b4b0b8c1358ce9241641d418281e902be0c920dac9010b4a06d2493d14d25ed246693b92f705ce17144a945a5923216948c491a513b63f64153816b113d24662d291891cda1efc38b826b19d241d40ef91a5123116964918c65010609ac17185a5060a451473687bf0db218ac8d289d7113e03bc873814916d627622d2d14519d2077c1358e6d0f7e1c5c01990750b4a24664c892ed1349169673687bf0c3a16f42a28b6906d216947f6859d133643644d785c50b0506d64808919036924761718904923300cc48c891d1247189c7f149198066277448c891d93f63f64153891b82d6229a48cc9e909de39b43df86d90c560b8c1358c65060a020c7f788a71c4605245b589f2921717142ff91e6836b00cc4ee89010066239c4cc92a9006606d413590751359240e1248e9d10c524060198903120223b47d2824913c625344bb861d09e637747cb920f22ca282a480c9031216240473687bf0f26195448c88df193245ec1b0918f12f1246673687bf0caa41e2480c93f0b7a2402485c90b1205245e4ef836913d5240e0198a070066251c31586551206461c431491586d215b2486c4a91de5242e47b914517b1241634d866c873f4cf41cf49038b822772480cbd911ff13cc49f48fd8466414247cd2030fb123de2df85bd127d23be2df893e91a70b9c8e787ae8387070c469487380fa020426c478197b2281a33fc4ef09520d8c17440338b2e00ca33ec5c50f01163e445926f15d60dea159c463203105560858340806700cc2a8815511160acc937430d8aa216e4708929685d3187417487bf0c9617c48e342e98ec22a1a0aac2e9061a0554019926f0aa2168c752818b24de168c888864902160ae46198a4313910ba633e830d03160c340aa86250c9249bc2a888f30b4619fc1b08a7f0ba2437426f858f249a077c17486510f7e1c5c3b08689137227bc4f289a7025a3dea344c48520c206f2186c1550c920c3433e867fa4de168c93a82b9116a2a92186c5a306190e4605b8e2a861b44ac0aa8689072219f4019830d061e49bc2a8888b02aa49d434c88ef256221ca1c8d26f072219fa477c6250bd62a8494b82c921b91a260aa80330c9219f493783910aa20ae40d590ab0cff0b942a88625153e1a648db90dd247d19f6085803286f70e341bd8b188ca70384804434190a231b45a64305854e2b4a0aac033111649bc2a8815505670dec567415582aa0c1401986490b46042c45a41558b4600cc344859724de37bc1c88551006618940d586eb056640cc0aa42b3a4de0e4418285510066140415985eb153e16cc2679142856700cc375855124de0e440d586531bde0d0417d815582aa0104159465380661a242cb926f00660a9c93a83910aa218940d586eb0566194c81942b3953e3d4c1594653860a140401985510c4a09dc7f24305a4de00cc33f80330d3a154493785970b461c9434483051d4a19f416f8335145e194a33fc551071a222c1bd8ac6860b44ac34e855124de222c2d187251bde19fc8db8a9f02aa44cc020833906060c14439c0d701711a262a8926f0c4a31940238fd9241644fc147829906a119fe34e81b68567327c4c082b28cfb189434e8551120210fc54f8653a47e46da21fd0fd22850a2e13a82c6806f077c94b4033806e0a2c4c98033087d0e760dd8c86806700cc329826b18ca33a41ce920a8ca700dc14589d7228a00cc32489410b822f644f7872524de168c3298a90887f165c01b828b0e4a0724019926f0cfa337447089eb13ae1a244a0428b8b2e0a2c4cd862d132200dc51e8725006649bc2d183610cfa263c49b84a90b82192c86687bf133e1d34329840d0892265a145c037006618bc33f864d0f7e1ef43b0843f10e61c2c8a2859724de0d8433e847f130223bc30181bb051510fe317867f0c9a1efc3b0803700661a6c93785a306c219f442b84a920c210fa477c9490b82277a21fc36111de170445d843e91df250c45dc4f50a91215e56b89c68cff00dc8a2862f10ae21cc32587bf0ec249bc1b0867e90e719242d18a9090af00dc8a285970e4a0724019926f0b46194c33e8cdd10e62f6442b88ec90e712a45ec89d490af278c4a68a0b0d1302140dd8c948cfb1a6c171826b11e6319467481e91e42029c54b8dfc8ca7154434d85d501b22a5c2d9826b24960d747d183010d11170e254847e8a8b336c4d3443f93ae41844ec40378b4600da1e7c0d504510e76125926f03de47346168f20806f0e7401980370c9231944098ce904d63fdc9618c0f056a154493781ed21be0dec87f439d873a00dc019926511ca237446f84490d3609ac35388e3146a15144764037873a00dc1e740d98baa4a5a01bc0d90066165c312843f006d151693785d51eca2b8491f443f8c5a462430e913510c61efc3e085fd095e170a1e7c0d9073a15141ce80d9006610fc312861d0ca21efc3e287c10e8a170c3298449079d194e8c4861d19b643344d2855b13c5170e8c489db19b642cc4d589f1040b13dc81940d9873a08142e185c101b10f3e93790472225081632887c50e8a10fc1ce926f208e) (ReplayFast.packedGroup 6 0x1ef46dd87c50f46249c83089fd11ca158c629494f8ac227d4471854d2602479c4d485c503de24c67fc8a6e922f265c4938994921b1c6c305860911a5207e47f8e6d0f7e19542cf861f103e1e3c73687bf0f26467c2ef846511a646747aa87a8903f16fc34d88ff1cda1f143d187bf0ee61d842cf8937128a2524467881f0a9a479c8ce85c51282129448687b31285243688e84f91cda1efc38b92c111a604ac30487b91fd624e247fc59f11ef1a7463148ef88ca234e8148f610b8a2caa462ce6d0f7e1c5c2c192ed0b8a465a461ca0f0b3d207e4a488cf260224e22cfc5610b3d1e061b388d08b3f207c3c0859f1261207e3c0859f136e2644317829f0c9a1efc38b881f18ee077c6da89a5052206a240fc9b7132218bc32687c90e5e1ef46dd87c51cde0a7c0ca89df0d32231446f89e31b6209547e9459f8f02167c8c489910c5e0a7c0ca82490c9a1efc8bd893f103e212e2e990d8903f1e042cf9189053e065412489910c5e19343df917b127e1ef46dd87c50f4609ac40f8a9713c5207e135869b13b6212c252881e909709ac4ef899111be2e2498085c5134a234c4a9481f924e275c35389d88b3f212c4618781053e167c3df859d103e271c8a2890d13ad212e461884a8b3f39b44f1859f0351230e3c089910c5e23dc46189df18ee0a442cf81df134a278c541864c918744d447b87c50f46237c440d0d90b8a2e22425c29f032a457453e8902903f248c0d4478189e616f414f81951205145654a851d21910a7e28a8033053e2772381c27d14511b6e1ed8f228a4706ec5014515853e06d40198e8d0a4649f428a8033053e461c3c046d183160cea291c033036a0a7c746851500660a7c55d86d08a2b145408585228a2b145414f81b500661704746829f006626644a3862f031619343df87c90e2e1cbc89b89ad02b741d40ad821d21b9056e0ad93270c2e006448045238a461452368cbd9101e281a291c033053e05a44534515836a00cc14f89be86fb062c172429f8a460a7c28a8a9f0da2145414f81b50db61c0c49589b714e211941be827709f6189c40f810325de156447f481f82d2227a36dc29f0a2a13ec31388ef0316174228ac5150a470a7c0da89308a2b451414f86d10066212c291827702b6260446f415b885e4c9c7b38f4920ea25fc00a815b02724bd47fe851507e62ae2291c5230c3a278c4a787bf226a14744ef45238db6207c29189e28db7203c4bb45238c82148c36d484b853e1b440da8bd91cda16fc3e4872f0e0609dc4db893f1e92386c83a47039cda1ef46dd829f036a26dc4d2914f204d15160428cf2853f0a7c36885450b4b0c4485a454589e61b4414f82770b4a16f45ec85f106c21514431862d22f2282a2a2c657231e27e228bc55714550a7e14f88810a8a145c8a245458da20a7c44085bd036a00cc30e85f106c20da41b289670a8a1c0c32c88630cbe17dc38e927d1096178498681df05820b9c7ff86631e2d1c0e38188630c5a26bc8c78f7702162f9478d81bf256915162f8861d0a8a1efc89a859d122d22062de85a509e62f642f883611f1a3a9a28bd1890a2e25e2425c62d02e227f2381d18f0ebd16962de914517b216942f8429f8da206d401985bd13424aa42798659138a17c4431836906ca18b44dc8967138245e41d6829f21151b6e2ea91088da3212c36888c3110245148c48979132218bc32687bd0f921cbc54f8c5d05da2694861892b127d1b46461888110961c0c4c8862f0c9a1efc3e4872f0db6260483a82550bd61b441954981927e23dc4c046db8e2e06d436d86111261206e25e8dca8e0722044f181b50c92212c15888c3110218ac7368bd90f7e1ef43e488f70e2e36ec385872f13220bb485e910b242a207440d843504aa096c12b816520ea1d1c4d2831d0e0636d49438ce31a39230e44081b5136d220627985bd109617c41b28369120606745ec81b50066192415886d5154a220446186590b3a06345d281bb122e2a1c4a448c38b7a230c7d2892b13dd2a9601992e1132624ac4c5865910c6167454a4aa183be48aa425c8df09e616f42f8836106d2235c47088810cae463c47146d185ce254a2f8c61d0da217cc2f8884a953f49f44f14a87925626ba36dc9b71322269436d89d8918718744d990c911861932542d0cd1f663f42102c6270cae19644fc82051365290e521921e94ff428c44a4a2f9e4e0e6451748ff94e22f648c788ff15be29f627989de94e325e45ec42cb91160b2a347c68f1e9929b62a68af29453157c51445198d3a14623bac69b0ee929ae2ae904894c7196460545bb992e16ea131c0a504c529360538dbc949302945384a3f8cc63f52200c551080128f606692b894470d245a74a1d84d62b42185c87506152846167916089d31294274497f81a63f024afcb670b7e3fba4a7ccdb1349070e0f78de7215d06d60da85d521b2070a2cfc81305c643642cf8540838706d437581b50066253c2ad918912be070c46c914711ad257e4a781b52312257c2ad88f712fe26060ce890292ff24dc317897e918713cc461497f90c6240c32c819d127125ae4818863033a195c4a1495f836a1bac4a781b50ab600cc57c894713ba26644d685c1228d25466fd833e929f203c0da493383be3b72495c1ef264e23cc80f801500323df4480861723de3d9a480c09f1ffa0fda2d2c36913dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c58184871bd23b345608ae716163684582892e961740bc56e4ae7a05e2b9a581d00101563c84231908f16052c160428b5b01d52b068178ac0960721249168a70960349bc2d1900125ae43f42cb839915fe44b416c4aff815602dc33282df22812bde2b88af315ee008c09c813d014e44e457cc2e11d6a07bc2f5822495ef0fdc48091d295e738b47a1917f07ed291e52389b492ab06940d18026925f24bc4aa4af189ea13447664adf8c36376c07492a695b3031403149359a4230d46a08d871b26074449a4ad38b462b4c2ba8ad79e5617ba569cdd10bdd2b462cb85a307312b3e11781cf20992b3630d85711f610d4606d835111712b1683389be95870f5c93a4abb8bd219b22acd3430ab1259e4b388dc9317262c8fe48c9962e05ac4644ab989263782558ced10b652ab67b38617013d2aae1ed82c703be3b92550c6011542213a552c7bf0f7a1dcc6dd84c0953f108c1fd87da952f40c47904a8787920f040e98d6c950b09648fd4913802a244a1e7ced5079e01ba234c46909192a0e62f92bd1c0d29f62fa8e0e846b0b9c0c4417d82fa08d45454a71a096320465d4a2b9f9648d416b4a298aaa068c2ba48ff9bb623fa4b5c6a912d5289e27c83ef0e7d28467db8986931716b42d78c2693030edc2c0497f8aa23f920d5c551205106060c081aa8b17155c6e3858a92ef0fcc0c8496ba60e04a24b4c61f1585259e0ce893c8b2b17842ca494f811a035a498c8e3033a250a0d0c655034111e630f836708f124768f6889487e302e4134913303210e9e1f88375074d24661b389d68bf7187c2778d2487273b8c1c9848c8bf31954893456b84ee3d2223cc4790bf217ec63c856a922f349c69483bf182923fe7e38b0291a713c4450455984ee1562466d32921e123167fb841e918709a486c48afa61e16e42f19236860f0c1c005488587de39821f6c3ed004d1d7e1f683730aba475a374c8cd23790cf6721833c8613325c184468f89c622e2343d07b0b6a07c4013459fa20e12b425989e68ac714bc7328bbe89c700948724483835206d2080c3ef020110be2df91da87cf04b427143338d360b8c2b14323825a3d7a10cc3e90b6d081617081ef20ea10bc535807b011e46b47ce8a8912fd05e62cf8179043221d4346820505c207bc0e18efd062a0fa471c4205840a08640bc831b8d1a17542e78e731d2e0c6a10cc179040a15844618323219219343de87c91b76086419981ef05c21cbc1f38171137624644c643e787ce26f210cd0c90c9a1efc38b821902e227c44838997144e26aa1f3c997221648542e2825512610c8e461859f02f2087e1f784f9249e11ac7978ec31ec2057420d808d26aa09a4765421989062712109c6990ba631dc2f7821d04260e920f2c1ef064504c6644869909fa0fbc2b18df50836011c046821f043217bc3fe87d3026209a20bcc59f040a19242b081790d1a079477b82e522421a347f48cb1142245e20f2c6e903ca16741f386510d0e19321f3c7c90e5e08142cf8179122217540f2859d07ce1a342f788af12750f9e54a868e83cb1ba42cf8179122219242b081b103ca25a432887bf0ec225043c0894283cb2c2432485bf07ce2a440f246e9901e05e2347c5bf0c9a45643df917b12d6195c47143e78b7e19348ac87bf22f617c432b836713c905e62cf90c9118605e4374894d09fe19343df87930ac216fc34783e7249e11943898f068dd3167c0bc82052192230c32687bf15e2195427f87930b7e45ec8cf924f08ca0f9c6fa92c111a60e2409a8ed082f343242cf81790dd237d41b0894d0b7e27bc27885f082f30814461817915e11d06281907c82f319542df81788d1f19343df915b0d1d1ba6374864d0f7e2534347d17b082f195c4fc41798bbe05e2102c4170c4e08142cf84ff1239196e27c924f1101158e27c83ef0e36182c30484d51e8240a40ae8d8104d1105e20b820486030c040e1441785c6167c2b1869b102609ac54c8fa12192267c4f785211402129432687bf0ec2196c4d981ef11023f7c53586c113f2023c830888506c2175c1f484168cb71c5c30f8cdb04ea1d044fc871b0c16182496080610256077c16345219532204c17184fd0ba2436430686090bb20bfc9058d6922c514568cf875e87cf13fc23283ef0f521cfc1b08021160a1592185c6490ac216a2102c59f0cb60f9c102863f061508162b18a012192253410284ed0b7e218a1f3c59f233a06bc2b185150a4225342df8205233a218c8ad83e70f52174c1b091a31415196e2b1868f11fe177c2ad8a0113de129432887bf118a253432d917a918b28042528a848d1f158c46181af0bbe1a3c31788c5121b17543ba876a918b28044d9894d13de1294562468f926e39dc4c589970b7e19648354521a2c613f42ea8a970d1e14843ba8df88ebf187c3af878e8a331cc472843e78a32322427e8775210a26141f38dfa89834bdc33e84c091030fbc04f8eb10c2a452217fc1ef1e923ff436082fe903f3b4c7ab45638ac6174c86c85630aae167c2e990290b3a23fc73687bf0ec219548cf917b127a24dc4a18781118a25048ce89388ac71a6c47f859f1cda1efc32a861f103e0b8c77b890d0ac62c243c74563903e23fc2cf869b05c6243477b826b1cda1ef46dd87c50f46245c4a78881124e158c4f348819d26220452845639cda1efc3b0826b0d36) (ReplayFast.packedGroup 6 0x350c00e84971a8214ec15086bd0eba050c67c84bf1a7614641fc83fd0741146624b8d410176029c0a3844d19b2108c48344bf85f230646a1802b092e0a8435e875d1a8214ec00e80a7153e051c58142f99a86007424b8d410176029c0688c910a760be469d8403028e050c66c8cf901ba007c69f84bd0846146484142f985f234f400e80ab17460d341e98ab885f303446488d43003a350425f8d3b0d920fe41fe8d3f069e0be452d46c99a82350c00e8ef10eaa02763a480d11922051c66c80a7013a050c25e858d803e33e225fc0d119223504201900d1de10e8696c8d3e813b029c0a38bfb1605019e0688c191a7a125c05d803100be1acc6a08e49074500766a08d45003a14d46a1401d9a8a027469e801d192201cc0298d41092e28f40338d41084e125c1d08c1901aa34d41168d33160a1d5c72d85af253e34fa1d0c1511a82109c24b80bb015604343ab877d089a0fe41fe84031a7e34ec3649000821b00ac24b86b710cd019e6a38053092e350408687d90eae1d4c1d0877b0b92019a1d0c4971cb60e82086c0731a82125c51e401d813a34f46a2801d1a7e034460c8d411a8a12fc0868d3a897f2a7c3aa87491b89043669f834b02a2034c69a80531a82109c24b80bb021a34cc8348efe821b011c69f80d301a2350425f810d042e4222086cc19181e043468744bf869635042138497204100766a08427092e02ec22980531a82109c24b87570ea6396c57b8f3f003902766a2858d097e34fc04e8c9115ef034c57b409d9a8a163425f8d3f013a306406a8af79a6a08cc1168af71a8d027625f8d3f013a3504213849701762c6435986bd0ef61d747994b198056125c43344bf9a82109c24b8b190eae1d5435b8749097e34d406980d51922306401588678542350a25fcd41046208cc1168d391a8e34cc4339083097a12fc7fd8cf89633125c6a080bb089a0ff464880d31b5234d22c6cd411a8a109c2c68c9101a22c1460c8d41092e02ec5888b17823e350a588c04f0eae1d4c35b801d0006017a582c4971a8202ec229486782a634ea2c6cd4502a201cc6a08427092e02ec2c6874701461d4c25e844d07f20ff4582458d892e013c60c83d50a82219a24bcd4101562e8c1da8d4307860ef469d8d3d069a2c3c2c684971bc12c3e6a08b0b9a860ef4584c49b1a792c0e66c890781ba34fa2c6cd411a860f0c69d83c9183201041de8d3d069a02944bd91ad0a7602ac789858d02a603542a08b03067234e475f8906960b372c69f4b03814e02a405291ad12f64092580c3c7078234ec57fc1531a7903760a18cf901ba416a57bc5af1a65296e0a18cf8948f051c66c4a459832046472c8cd894571d4c846486d90da27224afc12b201d254630b85cf059e4a52464c1351f091f562a884f907de11ac1658a448cfb141487a867d23611c8e7c892768c6b19548c045cd8b4206c2265c6350c62296a21fcd571ae2074c62543f38ae60e3a17dc02d1e110be626892b4836f005c96e4029a2863e6c13b934726620bec16f869b0dd62bcc0d4802907b616bc1f985cd210a37ec09981b7087e06d477b916316120be487d89351cda1f048c1893111910be607d81a909960be46638ecf12be2f62265cb9f19aa19b40a38413191d10fe34d83f31f36450c16f82fb005216bc0db82770dd617342d8933115e606a470c92e3087e0be47f380fb15d2335221fc69b172210fa17cc2bb05060be426545cda68e0b7c92d907f1bf642b217cc23f086a0be433985cc89972e7421fca470cd90fce014914307e643f2014c2df1f3607c413b8c7114564cc457981a90d36450c17d8e1905760a0c21f86090b5a00a433682a721fa12f497c871b099603ec0da92e315d2331c66a8cd305f21c8c3ea443f85be09dc34d934722860bec2d985d7087e04cc4a84af38d360bec16f855115e616cc2f5833e95e71a6c16f832d2286291e26790fc926b3ecc503492fa0a6375c54e42518aa207bc937825100c223ca3d6c633050e489c3d645dd925e062217fc2f118b1061e16f81ef04d633a47ef8a6f1f62138c022818704fa06143e98ffd05fe404a21dce8b26120f241de8c12884340e4673436d97e22fd40e78bf2868f070415f800f0b9e16842d18af70ae6165c905900f03ea0e64085850f057230c449a8a4713a90706007808106ba0fdc2a880b7015602d44c3834715e607047db4347801e0d741fb834721fa07021a3c35d07ee02ac0078551010202d44c380b703e609e47f3872483832bfc81f400f8b42168c2cb8399010243f40e085730ae2003c716914b07ee02ac05a842108763aec4c38e83009221842b082b5022e32dc63d85dd14e232e45f780c9068e3cd41b68579080632140a08cbe801f168449781f5038215cc2e785a30b2e0e640c4800f1d7644e457c8ac1057f17ac1089296801f06240fa81c10ae6173c87e85a30b2e0e64136800f1aea35e46bb893518d23cc464e400f8152029c05583f700462b9c15f8c311e62003c4304ae785c207bc77a4ac1a38624d66ba8d391aee30bc6af8031045e0eec0e9901c925f482c15841c18b9e16842d18597073200cc9379001015610ec6e78f21125e23cc63282b1143624d46be8d391aee30bc64e91ff01860efc0e0492fa4de173c2d085a3200202ac6e7830d006643f42cb8b0113161c9480080ab1e424b5c1b08b210732)) (q (ReplayFast.packedGroup 6 0x34ec0748d39047e350c6a2849b1a7a014c6a0805f1a7e01e400180cd0a764ba43ae80df81be3c82034c0e91a7208fc0a78d4300be34fc03c800719b211f40348c19028e324407f80f900be34fc1a4800719b200e41b587330e620f7c25e814121fa33e207fc3b51fed01a602783c7018a38d403440f987f23cc2074cd43000e336401e8d410a7603a417d8c1881d302f46488d431a8214ec0668d4500be34fc0038cd9161603fc69e80e91a760fec07c810c81d30f5c074410d87f64a6a074c0bd01d103fe001807b1bb2351c0b1805f1a7e10f405c822b048a34d480a875b14461e0c69d85cb069a0f4c77440e99fee324205fc0bd1921017e0038cd900be02f46488081000602fc6a2843909a2057405c90bf0276008400a80e901223d240f382e11bb209147148a6e81f31cdc3ab8ef0817f02f46488d41017e00ec6a18535084e02040038cd9007a000c79883f9082234ec01c847d0786030c22687571cb61cdc3b692a106d60dc425d8d3d068a05e421b8547093e25ec15240c3819a350205fcd43000e336460c802d007a2dcc6a040bd800e291a056c00719b202760ae805f828233e200ed31f1d2a2a7a003c007003a017c7c680db000e34ec6a180f918320f1c04e405f800e34ec6a1801d0a6200f435c876f1f1a03e460c83c70972001c00e805f1a7a3e3424d80db2122458c14f409d807a0272034c0310541017e00e805f000e3e3202fc05f017e324202fcd411a86001c69d83b9003a14c421280ad0186403422640079a82001c69e8d43007a000c1de80690eae1adc02f8d3f017a3244684873d183102f6208869e80d3001c69e887d1a85017e6a183bd2689001e0258003000e30641e9812100d1001e6a08007192200ac06d8d43003a14c401e805f07f20ff469f8dcb1e12109c2898d4480bf00f46a183c91a121af43ae80bd003a14c422684270846351469f90bf14b5001e6a1803d00061a7c20883f91a8234fc211810d183203241e480ff0eae1d5435b8749000e017a086c04b00060f4c03540ff9a82000c34f8d43003a14c406483c901bf0fe420884bf089903766e584a0817f036c9b6401d9a82350c29d801c806b0f4469e401d80061cf46a080cd01be351405f8d3b1a8600d41da803d183203fc6488d090d7a05843ae80dd1a7e108c00e40ff819a000c34f83f9082234fc211844d0eae1d5435b87490542001e00383e081bf35046a18535006a0ed4001873d18321f640a880cd007a1d5c3ac8b110d6e1b84684806325be318464882571a1e38fc69a40bf9a86350401e8003017e351429a84270e7a306498f86bd0eba02b43ed40bf86c200d4001873d08f502b600183f908061a7c64840a582f2274a01ac0350ff62a446a1409d9a124db464840359a82350c01a809d139a350429d8d42813b000c1e183c91a763064025806a806b027469e8713076a350c6a08475007a000c34f8c91006a34ec1eb8c1920221dbc29d84b6806b0e8c01a84031199027638983b51a8211d401e800307aa0f4460c8d3b231e00c498f8dcb0d3e1ad469f83ff0e6a0d241b540679e161a3a01ecb171832000c6a1811b0e7a336200ec3fd0899000e01e8c9101a230640018117023233640218dec800700f464880d11832034c69a80031a8a350424b80671a66007410b8c0f15b202b435e4067809e01dc1168a3c803b00f464880d11832013c0698d35000635140a88d410a72109c00e86170c26186405d80a91746063c0f99063059e33e469c807506524b3201ec14719b200f405381430b1900f601e8cf900ce050c64840678006007401e908719f2050466c80df26d900f66a080031a8a109c00e80a701d20b4409b8d3905aa09dc0ab8d33007a324406880d3183234d46e6853906521b846308117148900f600e82d11a7203a4053813705aa34cc0018d4502ae350421380bb007a34d406a8c19009e043479e403d803a03a4053813705aa34cc03b82d11a7208dc0018d4502ae350405d825503f2027460c853900ce0ca40a3817519b2045c01e8eda813b35040018d45084e007430b86130c32125c05d8ba300aa013c01590c11bd61afc6078d3f08062b7c69d4067800635146a0849711f1000e6a080671a76000c04e8c19263e1acc72483a31611027658480671a7603446488d4108060e8c04e873a8007045c0338d3b003a350424d8d3d084a03947818d43053a41b469c80031921019e6a080670852109457f8d4680cf350c03380bf1832047c05240bf81a2324400e86130c320a74072849b243a048452340a580ce007424b8d41183214ec14e80e509363c9469e804b20221dbc25b847501fd019e69c80671832035402083391a86019c60c80d51a6a0ca4118814f00063244039801d092e350405380a50a7602fc08b811b19b2126c72c8d3d12f6014c1a2839e817f01cc05f885914d21fba033c14f00063244039801d092e02ec027802b1a860a843598747046e050c67c82d50a8d000e24b8d41017603440698c191a6a0ca40a78d4300ce000c1d040678a76047c36f82a0803b350400e8067174610a421284231a8e34f469f849309323fca033cd4305f2306408f8d410a763c240338d3b05f2306400e80a5174600b40178cd91a1e127424a83508743013c7d48a2a80cf350c17c8c190742324408f801d0936019a25fc4231a7d0e8617c8c190056) (ReplayFast.packedGroup 6 0x226c06182d5113e16f414888a9026a457216ac2e10fda220418f9041114617142828f4b114a18241d242d19cda1efc32a889522f60b4444f808b05a7139c45142d1a0f22252166c8ab1136030c18f42cb805205e215fc59b11510a963758178853b2e247ca903684ff13b427388a514ce228a0f3c66b05ae0b6c13f92f48267154c2ba400f941e003a049c4f30b821e9a007c00f248e024c57892608127003c14e81e70aa21a640498ffd0a36165c854912b038249145e590fd06620b2c8048860812715441fb900106ba0afc2ba400f83ce154434c92b1054a003c09983f700320d740498af882671544445862521ba498409982cd130d003e34c85970b460a941cc855125620a740f385a1101e02a405390ad215217142d788bb001e0fdc80090fd05ce42041ae827315f23cc40ac89d3236a0c7c7408a3a854b3d9444582a51fe209a2152ce3d014e18940f38551013e44ac14e85a10676174415282b10596402497a8860859700540118f43227d0a9644585510b42079c14e86992562027c89580d7014e482409282b4853b18940f385a10aa2222c34c802904ee191c30d91d51fca24042cb912b04c64bf42dc8f6503e23f2c2f5917d24ae29dc06b8041007e15d2131d2452561079e2a881e70aea098c94b8fb92159098e2d185a10b2e098c5178aeb027a079c7c68551201215d431285eb053a2d7452f8dcb23aa062c2dc8e85054a495443042a58d320cfc1478fd8853b15440f385eb0bb2175c2d1880f0d32165c1318a2f15d6191c2ba81811116189414e92fd07ee044c30d835d01720d1c0c58321051e0d0a14ec5510aea222c8f8922512a9098e2a881e70aea165c0c0880f0b42168c445862504c60df4158831d21ba003c2dc91f11f7207d40d282a5244a0a744aa810500d90a962cb862516ba4ce47da8540853b0c7456042638d3222ec2a88699249a3fc42a881e70aea1a642cb8181101e222c192800f1eca47c42eb826304d1079e34c8f990aa21a642b981e7249a0c3401985970b463a9440785a111161894392898b031644442a0851f0a364b5c7558f650452011c89f82a5064a177450d82b1053a30ba152d1d505430a4c81789d283cf189427a851321ba3dd41be41e197b21a6426f82eb0e3104d60ca829e8137191c92b408b9bea079c34985e901160e2c1c08da30b51022e04581e703c21a6427c868d249e19941f78caf130a02ac76281350136079c346869909f219940f0866107de32bc4c280ab1d8a04d423580a90bd21a4c01283eb069a0dcc1a985a91d2215648ba408b89f2079c34c868d249e19941f7808b20fa32bc0f88a4904d1079e16581e6853b1d2c2f580031a2e23aa0f3c1e70115091e97088d68457247445341f9a1f605c4562408b89f20fbc7ee87fd0a2216142dc85b7119204cc30a826909aa022c49741eb8cd2183416e41e787de13e40f3866d059a3b0a0f3d0530c163d0409a81e109f2188c03f8985011631c40f881e7004d078627c82e103c20fbc65781eb0cda08740fc8229044602347ed85ee83f30fbc27c82e103d619b419681e103f2085c82941f9843a1834170885f044a408c0468dd90bdd07ae34c868d0cb5079e79485a883c313e44398880831f155c8cb417781de264a0a3c2b501bd04ee7778032821b051c0a08aab081103fe2a8809f0346069499983f5004d03e622c8aa481d3010c88b40dda39a17ac06e889701d2166c70388a9111e2a0c0dd800306620aba074c0dd112e22ac0bc88a70b2e223c85082b51152037e0dd800281bb17ac12a868d233203748528fff114a22ac44d82e720ba12bc2cf8713113903768cc88a504aa1fb42f585a1214a381c27688a711360b9c188831911320cac32c872b22f6225464b8eaa818b3c5c45040c385ce0bb417588970ad6226205fd0a3111d02f62d088a6815b18b457d857c813b4bf406e406989fa443a02fc50f079d00f6175831e80730f2468c403589fa0a7a00ecc0519e2074c67a40078c5a132a001c003017a324400e8d3b000e0fe47904007817a324401a8007009e4492003c0691a82033402f8d3f085a054403c800719b200e472e86c70dde050467c803d003a34ec1a68003017a324400e8d3b008e02440fa807b01c643f42a3802703d60aec169817703c234ca01cc0bd1922007469d8039007a054c6a38233047234d48388d32807b350469e803d077a350a01ec05f1a7e0d2c72d90bb1a8100e60348d410a72033402f8d3f0eae375200ec035017a32440348d410a72017c69f803d003a449201ac0691a8214e4066805f1a7e10b40038cd9076a00d469d803906920fec22687570e6e4a646a14035806a0ed405e8c9100d2350429c80cd00be34fc001834b015a34ec85d8e5b013902b602f8d3f069601a46a08539019a10b41fd844d0eae396c85d409d8eae037a034c05f1a7e01a42118d4080d301a46a38d43013a2c0460c80ff017d02760348d4701d234e40a78d431a8a017c69f8079000e3364001809d183200b406280f9046e02b47ed409d80d2351c0748d391a8a001c66c8003018604ec0868237013a3f6a09dcd4500a62c22086cd4500d2351c22080e91a72053c02f8d3f00f2001c66c80031c2a1c2405e8c9100f600ec0a0809119f207d40ae80b9048e34d4194825e81f3013c07c4069817e3514587806881f338d4150406980d2))) (q (q (ReplayFast.packedGroup 6 0x51c0eb85b90b6609342e285d514020434318857b0736386416b41d781ba27fc2d089fb053a27f44a288e521461e6c37b90fb0b4e27342ae81d7216e00dc02d81d9037638644cb41d7828e03744ff85a113f60a744fe894511ca428c3cd87010dee16fc0d490fb0b4e27344de82590412075c0ee81df200a0b542db414781ba27fc2d089fb053a27f44a288e521461e6c37b81a921f6169c4e68399055226f416b814704b216ac4cb81d703ba347c02d82ab11490aa614e80dd13fe169c2d088e5139a27ec4fe894505520ba484f42a985f6095414e80dd13fe169c1cc89450b4206a487d88e513fa06cc0dd8997055242dc68f8c0f1daa16bc37f8c8a85f703744ff85a113f60a744fe894511ca428c3cd86f721f6169c4e681dd05d3016c16842d781ba27fc2d089fb053a27f44a288e521461e6c38086f70b7e06a487d85a7139a26f412c820903ae07740ef85b505ab17ac5438d1a85a342dc45242cd8b2e27ea14ec0dd0b3627fa0a3c94511ca09642b0894511ca43ec48790a2821b265c2b08577128a239487d81a9039629b414e81bb076e344206ec10d059a27ec0bc89450b7e03744fe862d0b4a26ac32c8146859b0434416890d021a037432482cd13fa03642d28db3132e239415880de859b043406e89fd0c5a25144d582e50cb20afc4ed91890b82218a15fc5d501b246a47b2840f239a3ee4937410d9402195406e89fd0c5a251408689fb0b7e051e7f6886306c2177c8c4919f01161ea2086c0dd128a051c08689bd140227f4937819511ca096437a81bb132e042c8a9410d828e1894500865501ba27f4316861d128a20b42a8926f11ca3d0c71682bf135647c498083db132e19343df87c10ee60434049865d13b637d44f8812d098e3d1422b89e70c8e22e47bc42bf828e15442d180dd24de38b45ae818111ca27340ca89fd0c5a2bcc4cb81bb0c9a1f14737827f9aa6076206ec59713f605e42cb89fb128a239487d80dd0b7e4c1465889bd05ce3ab454240dd8b2e43ec472894513f616fc3248a011cda1efc37e8c7701ba077c8fa89bc83c32a44174414786c2251450086550c3a15440a389db00660654075414786c22804315864906fe0e1c54887d51eba49aa075c0e70db603aa09ac5e120f5043630e92a92126336c4ed89f111de177a074c6490066168c6818a9081bb27fc9828a011cda1efc4fd82cb01ba31c407481a9036a0fbc28a40e993fe0b2c4d5882d0b3a03a44f883330d4e276c4f38a9117cd03a630e909281bb20b42df85bd128a276c34d86eb0b3a0b8c1998a01139a3bdc4f88e6d13ce1ab43c040c5833e26aa05bc55123e20d741fb80b7015602d450840c381fe094205fcf6b006500de01b80dd017b227c05e88a7006e02fc455859b0b4e22a416b889c817b227c01b800f0b2e229445484eb0b42168c455889d006618b416a84491be6140c0618819213202f2061c00f1f0102f64478147112d00de45680371142030c06288a7001e229416882cd113a02f4455862b0c96154407c88a304fe06aa05ec0bd018b2284168889d059a03141b380bf1156188c27e8f691146223c83087650ba21e5c0c58c991129030e01b88ad113e03a42d08135018622a2074c0371142227c277925f115a19543f688ab017e229c0078033114a167c168889d06c6112468088951b7228d43df88a30e2e1d343b080ff090a11fc44c8603021900de074889f05a200da074c8ad061a22ac16880e8806f0fe401b88a5001e1a6427d88a7017e25744554037915a0b3444e83f903c2229c01b85a1115500de44e83f903c2229c30e86490c5600cc0ca878b07f2078445386550f860afc28288951146039c13f803681d302fc453889d05aa003c452862b0c4a0e1c27f864b01d2165c91888c50f7a228c6dd92f702e2171444d8c31066e421215fc1710f86226c28286a7114509fe2e288ab05aa02fc453800f114a195430e846b0ba622a470f87af1c421efc17385031ec2227c5598171112a482c44d40c5817e22ac15f88a5059a0b4444e8655018a137c27c84ff1146228428283670d12479444787630eca04ac09683db0f2e22645568a7e818b153405f88ab0d26188c336818b112a16fc13f896f0c420d8406242cd85a2227416a88ab0b42229c17d87ab059a0c3627f890885f7283c168889d05aa22ac2cd88a90b421a4c44f80c309f6257216ac0bf095e229c00788a485a3169c45580bf22190b3645281e1913e13ac2b0865505a204d645380bf0b3622aa061c8a7017e22ac2d3889d114213bc7c740bf8c92030c05f88ad054a192406180bf115a22542df856101ba0b541158902818704d40618ae1115904d64518657018622b406e889f09ca22342de91731ec6218a061c64905f6226c09a80c311324104166850311461414452916303c216f444f42cd85f6192444d80c3059a41042e2850320fa28b444f42fb82f21bac45690d90b8a0be618f82db85ce482a074c41d08ca3df407492c085af16f470087950c3e42cc57088a285ab227c27584e50c222292169c4fd1e9d0b465be88a8817f22ac168889b1cda1efc3c9889505a602fc45442d3912a15840bc8e6d0f7e00a444c8a310aae1914169889f09ca13bc4508a1f03690b4e46988ef05a50b4619388ab1cda1ef46dd862b112a16fc44d865510c60b4444c902703c214cc45241359156) (ReplayFast.packedGroup 6 0xdc1ea924307a63ddc1d080b3000900662cd801881a734bc69583b71a6102ce65c8c8318f641b453840919b66426c62f8fc4804736cc84d8c5f204500662d38cb5055a386401180ed0166006428780d3012215cc02687d70351034e00c80ed008a034c2b984e32139034e65a8019055a143c05980ed1c3202467bb86fb10da034c0dd86dc8033006413580b301220392069c177112d024665a82ad1daa024200cccb5055a039476a80b3003202467a9811b006d006665a82ad1daa03b470c80d315260244837903110da00640ac40e5996a039407682ad269a02cc70c9243109103960598cb5055a386492180ed006e039400a806d1ea604740e7814506d9039608a80a700de1032059ccb5055a38640594023996a0ab470c8023016707240e5802101660452011c639196a0ab470c86230046043c1968335243a03942114335808a38fc70c8cb5055a11bc19a82e30122029c08a4335996a0ab434b8e63067d0cb60878e19196a0ab431c83d3083a0f84196921d0c320f8465a8331066a1a5c1568e192486045416c80b304d617ac8ec8f8908260642196c0d3002a09ac048410f9c3232d4156863907a61074236832d066a0cc4205842d0b4209ac13385eb1f1210dc010801508de0e4c2508971021e356c9258dfb0b6e25dc1f48500886f487423590fd109110b62d0842584d606a2196ce19196a0ab431c83d3083a0f8421284a10c320cb2212ccb51c320ab4212842d1e863c0a216c6970c7215c42b98cb5055a386423686230316214c51481a5044a0cfc4aa90f30496058c4118324884b32d41568e191f623c0a196c6230c721a5c70c8cb5055a108c2378e63067e0b8c1964423959a487220ec06f00da029c00a8114804732d41568e19081210740114409837e44041d940238c72386465a8423084a008c2044425996a0ab4731920a88470ab400c83990d2e188c21181151cc602d41d9835914b2405c2f585b2884700840118f4307c20cd41988971237d006600a8019237604521e9c3d301f51076037806d01561eea206cf5302360f82205d1af03f9102626990d8880708a401f8c4687d73ec4043401b803648a21f1cdab1b5e15e46ab43e19802457c0ea81d31981073e00e8c09039e301a1efd03d18690f4e2318a56879f329c65583c717f1006e010801b0922244a1d3c4fd12110e8e27085050cf50e8607788e0873f0d9448c43879eda198c71340c39116030a183c875121902c6058830686ff119c1d3433390260cca1a3c4f3068d0dce2e0840a86e3022c435400b8bc6002a1b5c1b31afd0d4630f8d248693094c74b43478b821032196c5a103510c661758aa0861b09dc07f86ca85f718bc17686aa85f300bc8698ace85d309f453742d79f6204e2166cb2714a5095e2b9900318c9062608680c503c227fc12b811711ca0a1c4cb8179056a27ec2cb89fd03760622143c0c5021a4ab40f089ff021a031437582f91401095e45281e113fe095c16b81790599095e45281e113fe095c2d182d113f5095e4528287018a043490580c503c227fc16b817913f606d42b9810d13fa23944cb81bb04ae273413582e305d208947fb86dc85d30b9c4cb810d03be07bc4d5904f157e316216bc2d702190a1e08680c50d360b8c77b81e1152227fc4fe862d11ca0ba44cb864b0f8a1ef43d1870b241606ec17382870c02314a174c10d114a0b5e06282d5854e3f62168c10b02f1078606282d10b36169c08680c505c6045c70c825700be078212bd0991b6633a20f0c10d018a166c2d389cd11ca016c70c89fd132e06ec0c481e10b420b5450086230d360b8c4168c1b0cda0bc40c389aa83c3317c611811b1d0e2ffa0c4c18918be000a0beca770ad5031606289fd021a20b40be85d318ee07a485c8f9f04da14aa0bec0c513fa05f42cd89ff0aae174c81489f118ee077c0868291135628042968e6d0f7e04b438b82c482fb03144fe82cd021a03144fe81e11402276c14889ab0cb231dc0ef861f0b7a05f44cb825725d905f64ed85bd021a03144fe81e1140205f48d0859b1f7d05f606289fd0c8a276c2de861f021a05f40f08a01052226ac32c8c7703be155c4de8a7b04e648ac12bc71d2312197a0f0c5d305221a34898917282fb276c06289fd0bbe279c2cb89fb0b7a0da42cd859d03c227fa062c577137a04340fa882905aa280431880c513fe46e43df87bd0f921c5c6dd870b0e5e095c4cb910b217a17142e382d7135639ec6da928702a2032c0be42d7821a3ad40bc89fa84af15dc06282d513fe46e43e4872f0f7a36ec3df8717140226f40868257063e387419585c50b8e172412a80cb05d207bc16b42e9821a3fe494b8e8f14dd0b5e4d58151105220ac0ef82c5025a028a062c0c50d2626f43f4915284af0434173856b0a59031616b89e7137a0b54500899705da169c4e6810d0caa15dc414882b0b4227ec472854d06ce06ec2fd89db05d226ac062904f0ed21b0c12b825b0f5a053409685c701450ba610281ef032a138c8b790990ad240143cd8d4d0dee3b646a842d78b4e273416a8a010caa04342d089fb031624241f184df16fa276a0f2c2e103c90b56086882d0553325c34685d51ce638e214ec2730c35082689a86410f921cbc0a341d786323aaa0a3cda71c364732062c0c51379043614e89fd01ba27fc4a285a10b4e27ec4e690fb0b7e)) (q (ReplayFast.packedGroup 6 0x5220e0c5510c4a1a6c7f5807500e601dc895834d06ba070420484cf18e507061a6912b0ab6189434d8feb0b5e4b0c2cb8ad106a639ac26781c086a701d40398c7d18ea32121a6d12b0aa2156c2d98ee518fe39ac34d85eb202d07863df81e1001e0a86143816b0517042c01b414980ea01e40a441e18e2e01d403b880d051620420a4c8211e8a2092052c149014a200441e85a10fee01cc1508837242620c2052c1e1014a2054181c1710311078618181e10603139c41241e183c249f403a807906021b5c3b8834d1e8a20821a6c30310490c061818149104a0c0409481690fe10c0603a807906b220f431d87790e3a0784181883d0c4601dc4068db510220b845f6888c83c320f41a681e106062094181888306a60c04273807500f2187c2de87cf0ee20d668a784c486a7062c41e806910390d360b88148860705240b883028637187c5124303814a0314805883c8603029440a817110620ade00781888543166c41e4149814a205209cc16326a904a6278807500e6052407ac0ef006d029600c883c813f16fc052819d013e17c41b08195013e0a7c81d8e9316de195c32c88e301162362052c5bf1206027e276818880f747347198338804f189c45a8bce803f0c0c4ad401b80260ac400d80d1003e46441a99193090e062c313866d0bd216ca00dc01f003603440098f8d0602463c013807b013e0ffc551817115f9027e8c780f5053e027615081ac80f7372c0908c30804f273c0bc8add02e22a6a00fc0130562004c00d801f01a23ddc9148f830272218200fc10924860adc430401b8026006c34f80a71cb2006c0948f3101a2004c00f9191069a40bc052401f8026006c0948f3101e6070c34f921b0156029c021807b01a2062c23186271f1a463c00f8a9d0636128447f809d004e0ebc1d98a5906b2027a18dc613093e0b643ee41298026048c15b401b80f6070c068801308c6214409482b71f063ddc197801b1dbe011c54e8027069a44142d4412990a23cc400981290601029605289ce8387004c0e18a9906350c0619a817912b1070e0c581c30d220c020e1c18b0c4e070c27f90548387189c31f84631256376c0e184f7257629cc65041c383de0344009818b08c6070c331848b091247246c191910c2e0d3c04f41c383de18fc0c5918d038645ac72290fd013a2ab21a1cab504450cbe54b8f7684cb3b5c4d840d18316189c13289050cc6004c197826501a2062c135834286ff065471743759d1208a21a1c2b5068509960c5833b01a209941c1837512b10dee570888d06350dd6197837501a20cd21bac01302f10cbe13280d10026118c00c863923c6198c7b683d114ad09962d18f7704ca03443e542659e2e198c068801306f6478c00980d11e021c4c7bb83751b1629d46d9837b231e06fc19783f704ca1b9a197cd8b053e0cba1bdc26b06eb062c3898f7700260344114869f014e3962197c2b114120ffc48f80df14810996055873c81a3118c197918f1eee3e3462a87130026062c150859d0b46169c42f8fc905660dfc1ba80d104ca09b48508eab0b760ac40d6815f00060a7c80f8a1b14ca0b32068c32f1eee1c4c8c782a10b46062c42f8fc90566475c1d4837b0b5e08940688db686f70cbc86b8f1686eb0cbc7bb8713231e0a842d1818b10be3f2415991d71e2e198c1358a6f0b5e17ba150c02505410cbe009832f00fa020455681ae865f1c4c1ba832f09ee0a842318c5521fd0a862af82a0865f0dd41c1818b0c4e19b442f81930bd23fe2150c1ed0811019e0258b4c8093245c60a83c51855004e085806704f6004c02480f684bb02041f640498026012c02192b30026019c02580491e2e198c1498e268093004c024829f008603d46368c650669004e033827b04f209dc30b864703160dec12e85291efa4be48c28013223d0976150806706f6185c231825d1b963ddc1c28c711d490a861bd832f054110262da8eed0b710a86231837b04ba019c14f840b1eee0e1402082a086f7019c13c827b03160dec59480270816042c6d28851053e102419a440b85260e1a204c06704f209ec0c5837b1652009c20592410812163c70c91b28817019c13c818b06f62ca4234437b80ce185c99f837a88130dd47bb437b80ce09e413d840906f606b2204c06704f211a2033c10b0812019c4288fe70aba15442af917903163ddc7c1811121fa43b45948027008e01044908849112110260338fe70aa2157c7bb90ed00ce3ddc23186470316189c594840902220e1470444099c3245e47f385510b51019e3238fe70abe157408885510316118c3138067165237dc7048c6d07a70a1c1e5c16b006d0e4e01786d2866b2abc458432d9ac20ca46bb42bf857e0cd4196436d87c223aa19acc9715c24004942432d857e222c9378ae10aa2169494a91cd042202da15fc5a50dd60df415f42ad82e22702068c0d107b1073e2a6842e82ef09bc8e6414584563fbc5b3819d0741046e5ba866c822b31346ac81d31ae5043e20483d281670e6c1e540198032169c65a8639055a386405983d30b361022059ccb511ba02cc1568037021e045447083a10956300c2108153069a395c668859b0b4243649198399119e2b246778a16822b21440b581e0821f32d446e82ad006e3ddc47083a1095633941b380e58b42239a059ccb5055a386420e8cb5055a18e45618ed51c32) (q (ReplayFast.packedGroup 6 0x19b423485008383168c1ac826b15320d4c2cb85af049a3f2c007818901860c9c0fa815909a6482c2a98ffb0aea07bc10b832502961b746148051019608bc12f81c10e0a111c71b83cf0d4a050c79b8d0686b3171490582e70b462a642d089d3063e27521a9c00f0b46030c54c826b05c633a411283532272482c0558a9d1c663b943658c1d246e43a21a9c2e304d6089434d86250cda104c77240c38d361894171920b06921c6c54c881306a633a47ec8a1d034a068c2b880a708e2030c772832507ea3ce21a9cfd90c4a482c1a9828f12fd0d4e86c846b1532482c735869b0c4a0b8c1a4871b06a616bc26e435382c6030c192434d8cae3bea19cd0971319092e2ea80d90aa21a34312863f0b9e0afc341824b060e3be4167849522350c3657780328617143c93a8574860306fc3df861d0f1e2f6420b42c7895e279a0dfc30123720c0416386511cda167465981bf021612d20dfc62708c621446368517021606fa180c80f058f1944163830100260c2c257810c86170b1c185864d0c5a39b418682c7061639b42cc89d4861b168c572430b8602004c328864d0c5a39b418584af061a16744c4809f16590c364e7809f12e50c2e592809f13050c06328864d0c5a39b43248b150b3a2c4a163c2c703120afc328864d0c5a39b425284af2056167452842c7857e1944326862908c6004c1528189095e06c4389829e854b189c6ed92011c0a1232151c6250ca501c603886c4853b01c447e428d80e23932051c071014508d60388e98841701c4367420980e23ada103c0711cb907860388e1483bb01c435841c180e2394a0dcc1b90ac2192446e8967033a07744e48605138e084c2d441b983c206e42b081b10bfa275473687bf03ba45ec0e08c71053e0fbc27389ca83c3045c2b081b113aa27245218605138e21b432789cb02620fbc0458a2111090776009893c838316fc53c41b986161a642b08c770ba649b40d4418d801e16a2094c65511f500e6094859b126200e412a81290cde037434589f5128616fc7cb879b0dee238c6d8899503ba016c3f4803680730064094866f01ba15842cd89bb128606a449882a311c61e6c12c86f703ba00e468d4149886642e2094c63710ea04a42ea8da702c64542094cc971c7103fe00c828c81bb27e406e80ff0362169c4fb40ff8b46173456a40dd939603742d182a513e5037606e80ff036226ec4d4859d025208244fa412982f2292c2ce8b1d1a0a24a206ec0dd01ff168c4e540dd836219242ce85a5031a05e415880dc81bf06a414f40dd94962c7406f8928815b16bc20c40a58536164a042cb23125a06ec527407984de0ce203bc00f035101ce4f080851295004632887bd1b761efc3b9876100ee01cc00840778a0e171c8b8407580a2013c0ed401180e2397403a89e50982117c230801080eb01c423f845d08b61a82039c6510f7a36ec3df87610372172405692f70bfe11fc4f24071814a01c43df864d0c5a20dc2cb8077014a01c43df81290c9a17cc736807300ea222422787fe80eb01dc05280710f7e01d4326862d106e194428e809f110e12cc08587f280ef029403887bf00ea193431688370ca239b403b80791016147440384b302161faa03cc0dd014a01c43df864d0c5a20dc28e80790b3a06c206ec0a500e21efc03a864d0c5a20dc3288e6d002621e4254886e80ef029403887bf1cda01dc42080a500e21efc326862d106e166405280710f7e01d4326862d106e037432880130a3a2194252886881bb029403887bf0c9a18b441b85e11c2601e6052807500e21efc32884af0952004c4f34077814a01c43df864d0c5a20dc736880b0a3a16644038db9100901d603887bf014a382c406407180e201d437e80a500e601dc4008079001e20c40bc85bf0b4a0834420819517b20a7c045830080f304a4052817101b901c60388129064e1b440b880c480e303fc03c8773103a0524038888100eb1c5c094807500ee20447bd88bd058a210440682e7216901e60e080791002065437e812900e601dc10382590fed07061a681c080f3208403c80a500661dcc1b8814880f3210403a8717025201dc7bd807900ea1dcc7a280a5006604a40078811011605c443d41c18ee61c5c094807500f201dc43b88711e8a21fc1b8808b11123dec42a40ff8dfa029430e807300ee0fe40e0882109de03fc0f0803310121704105878f04aa19548e6888883c31bf40ca81e1100103fe1fc80ff053e029207fc3f9046a1dcc38b812900e201dc418880d029236d407f8810846b0fe43b98717025201c403a8077106205243128551034a068c186847110223dec42082c70c820a720f0c07300ee4d4a0e0c74d046a2082094c1e1014a0d4c0948815014a39b442093050381078609481e101490d4e0bc8129109a18bc32680a483c3165c0e0d135106d04a640a87bf0382078409486a710620d3637e807300ee20042df90a7041904a6418834d0252208211ac07900e616f47bf4129814a05e438b86d900ea01dc408812909e228c416282a7046a20021a6c2cb014907863df834d06a61bac41881e106760a821a9c0a502f220c21a6c7730291078605282e3100216fc420830117b107060f087bf15e607041a6808b01850d363df87730c4a1a6c7f584df001e062403a8079104a13142828503235621020e0c69b05be1dcc0e0808b1dee) (ReplayFast.packedGroup 6 0x167402b40e98516021605780570c120874133826f26261dac2ce85eb01d2040488183b1010a02e2080c0af066201a431281a900ae18343118627258639d41ad85911f8a005c0128395009233849718247126a0bc40bc89ac81d3015c2ce80690c4a08740d486230c4e2e3c971817913d212a45e740c9943605e44ab40af815e087452e86230562189431381a9171e4b8c562824701ba485c49a82ed178902be52e86070c1a188c05782450486495a057c21d015e49147de810b0c4a06a431180c880af015c06a80e9043a199c31286230c4e3cac2f585a903520f5439e86e5024a397c15c841f090628249718ae922d103f69718b70810b19a4311810902260ad478a4057810a015c311821d0c4a06a4064cb9326b20ae4115811f179d015e304826f00ae4cfc3b540578c460214312821d0352189c02b803725c62cd408c915480af087407486230c4a06a424183f900ae2cd45c58b99171e013c2f585a901920cc45cf83b5172208f40a74057843a03a404280fd0c4a189c49a805722ae015c10e8625010a08ac07484ad02020874312822b095a0a0c0748113175e0874312848303a206348b8850322c6027c467418d83a200bc11e904d0de2392c3a186b30cce189431185a910b60ed46fd8fc31bc60eac5ee41018c4a087424183f90c46040202bc21d0c4a0214115848307f2188c074862713d212b402b8101966e2cec02883310bd616a459e8b4516960ed40668ab7047601c202bc21d0c4a0214115862713d212b424183f901d2013c5e783310202016c02b81d10bd62e9c5d98bad047e053e0a780708203189447340fd8c4618940d482b516762e3c00192e303a205e447340858c4a087407e81a902164c4c137876b01d2199c3118f73010a4b8c5c58b99173614ec16640858bd6199c7b98625043a06a408b862702f204040c680851bfe43ea042c625171614ec042418d8c4a189c5d68dff0109040631281a917c62f3c5cd8baf168e2fac06484290662091c0e88935005e08f414682f517a903f608580e9043a095431286230c4e06a4158935d00062f345c792e3048e00bc0e88ac5218a03742c3901b126903a612181cb038e005c010829b0c4e1b9408580fc81b335dc03483f31aea0edc6bc406980d204044e8406980d203a44da4069860603640e185a1139e06342fe818b00d20cec4e383511391070e06c85a1031a17f44e788dd039e24f20e0ce3b03c1063606c8adb09e613c44e383a7139104062cd80d881d3006406cc0d9139e274c0bc80d913a603a40808a37127a274c34c818d0426174c63b81b9a4da0a7a080c9d301b203a44e7869b020206e40e181c10da9070e26f85df0c4e37920e0c9d301b2273c0748101031203644e789d30c3a06fc3e085fd0f4e16f40dc826b13a6036434d81bf0f7a36ec49385a90ba6155c4e39029139506e64e980d901d224f2080c1b9006e0a9c7ec893c81d306fc3e087bf139e18742df85fd01264b940e089c71392272c045810081b3274c06c81c3001e092c0fa81bf0f7a36ec3df87730ec2154430e85fd13aa062456d8ab3138e0ab410f926f017e03a41b089c908fe418422b8f7113950ab6007818915e63a6a10fc00f0312092c4ea91f113460f6c1f783231395036606c81c3816624f206cc9d3049603644c7862f001e15442fe859711ba193488c85c1031227244ea89c713a203e498089cb0116268a06cc1f50496263c2a880d9001e165c46e89b513aa2b6c4e88bd92602215c8ce89a281b302fc0ca898f0b2e237406c89d08363070c06e41039ed2087a06ec3070c92092c0d8880f0c7e19bc0c485d51b4e21d417385a9055a18b432687bf0f921d843978e8d013e05e48e68255065626e449d86a3094a075c4db83d307d2179c1da80dd011e040c76840dd8832414c1b0906101b90ade173809a8363092c2ce81b1056e0b1c40783070c7e0a1c7a381bf0f921cbc3df8717060e13a4301930d1b4e16940ef82e70582051c4d042c7856e203c1838e31050d0ade1838179101e3a32110c27d20e507ce25482c68383195c95541a5a19606220d1c1f30042289a06cd1dd1cfa44d2059c1c10166036410891cc81671684059801f0f9a0ada059c01f0b420adc2cb81c1034622dc11085730ae206942d180b30562000c0b8825e816746e43e28745111618940b889b7136a271422484af146a26ec0098e7913720d7c1b180b2844308840e085730672084410b80ad043617ba19cc1c10ae218942da8ee50bd62aec2098224844307042b9866b0442107a12fc33911b5095e136932a8383095c0e086250316326c93785eb0bda466c7b242578382168c312855124de3dac20a841108022aec7b241d78d1a3ffc0eb85ee83830704007801f0066168408583348383168400f82b10b2e168c12f81c104ae4d447fb8c9a84bf3f2c3a590a11d8217ba12bc5a3001e00cc2d0859700060b344758003141206ec51c8a4108920f7a0e0c597145207242d0801f056200cc0018a09018723ac0dd899c803f007c0e080c305c6003c31289050026140200fc26b210a007c360808d0b5e31942b98418803f07044098257003e482a12bc26b0bae42120e0d0d905c6189448281c10ae6319454c85a104ae10542ee88f31c6507062d185a11fb20ad434d83530b5e030c1718813001e189451481c1024e3fdc6328419034a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c01f8045196d026e575855108c613fc2478f1080f332a42a8869b054e01e492683f0810f17140c74063801a00644fb817913e6007c4a18995010e27940078189060e27e432a862f0136168c87c8551094a192c3e287a31cde1efc3b08069233e1a6c471859713ea411c98081bb13520b7c7f5805d017649bc0ca81a70dea0764022820300c6324a05dc361081e11fc48585b28137003c0c489e5094a467c00f8943060e27e404d89d8810f003c8cf8189003e250c18389f9010e2764057c09b095e02962d18068813717048664087860e27e48ce8597135227d498088e2810b0674924407d8c3e16f418d8dc912de377c357860123d1018e2578e6d0f7a1c2c3e287a30c560f141dd8df30b0215fc3398c4e80c30c3c16b405d8abe00840f8827d0442018489440578abe008400b8ff90d0e0b92017c28302f226fc317802f0c9a1f24397863f028d00be017828302f2281a017c02f05da18bc326831f20821ef43e4870b0e5e0cac119843505da054406585cb00631c9c1058051050900be1768283005e0bec12a8699229a0c7a017c17902e218bc32687bd0e160bb449681bb050900ae065815103b9009e1b48e2e801b04640158669001a00bc31281a9007e3cec0138e5f06e900be018813f005e003401580270c4a19a43118b9b25c6397c1144031805e003401581250056009c31286690c46189c76a80fb045203f2017c62701ba17140178503006245c402b8ece806300bc281862701ba00342e286670cc200c45c0805722e215243744057801a0494015402f805e00ac303860b07aa1282018c02b0c4e049c07d402fa66a01a431381f30349003623b802f0056189c01886e501b60032018c02b07ae2f1c5e78bcd0cce19a433086270a76279c23e8121023500be5e68031179200bc5e74031979a01a401883b7178d00c601586670c4a189c020838f072a0d3c7fb841a805f00ac0a983d5178e00b61e180688057199c7b980270cc217bc018802d02c600ac08080270cce183422080e90d02094c76285af03d642041908283064e00bc59d8bb7000636fc5da402f852e00b601781010c1a188c016809b014900b6013802f177204045d3822f167a031c0578057076a1894313832704c21c1c35b90451e3e018c0168b91022e0fac5bb402f805e181c080860d0c46017492b80270cd2198419f405d8c1a00ac33482d9004e198419f80c8805f009c8e6402b80624a7402b81391d92199c3128627029e009c33080570bde171403e8101010a01741da80310a0600ac5dd8ba9172a08bc017901d03ea021a015c027239a00c40ae8ec90cc217bc7ed824d00fa1a1433386090c1600ac05d85490ac6253c04581a2805704040428057076a06341aa802b005e2d420c6c101010a015c1da8027177a2eac5cb8b65045e00bc0ff901c8177009c02b91cd0062057476486610bde3f6c080808500fa0ed433386250c4e011c1cb8549068a2a7425e80bb17c20e4c5cb40bb88560f9203ec03102ba01f402e8057076a1894304862716822d0c215834b0b6609a405d8b4516c20fe41fe83fb165e2cfc02383971d8e4d7a0a7c4e31d0a106c73f413980ba0f6208cc0270cc217ba064c6250c460322080c0570062140c01386690cc217bc2ce8ebd0b8a42a47e58223010e0a6c5c740878c4a188c31392e301ba021a074c68104a604e2052c2b11789021e8b8893480bb126c0184057810e015c034805d07820f245ee408780ae01a402e80270cc217bc0a9932c80bb015c03480270cc217bc5a283bd07862d040a98b3e80af2d1c018849b17be01a41df8be2806300c402b8b468063015c01386610bde181c305868500ba2f8c04380270c4601a489783d117822fa45e78bdb084e0ad40528031052e2ebc5ea81570462074c11a40af804e2e9c0e98bb880bb015c5f1802702161a1402b80af218a017482140af804e19842f780570c0e182c043c3c517b6054c250405d97d2109c08b8123218e2e042298e9511e1015e013805d00ae1a140678b3880bb017409f8b7e80bb036c313808714c20172043c1231799017601386670c4a19a43118627010e47845e68b99083e08a415c81b525c5015e33086670a7e189c02b8b4901d204fc59980fb004e048c82140578202017429a80af0eae1d6435b86e100ae045c0a88c6080af0f2403480270c0e189c30584a102322edc372932101b6021c0188057171d046601386610cd2188c15c82b5052e0cfa02ec027079219842f786070c46189c3058bc300ba2f4425082b5027e0294141811117062ec404382f9173901761e480690b3a04645e88117004e2f0c3308123054e2e0c854802d00ba2ec208cc62317a2042c1584101804e188c193810117862f44158829706522f5a080c3270cc2199c29f80e98a6a0312057c535084e1894313845308a20ed41e483c307f24c42042c085015e2cd40e98b8a815f07546614085804e2ce45c681d11741015e0ea9292804f009c02b860901d204040578085004e044c08580570cce189433086230c4e0ec41d6849b00d209ac2a181a91bf622d45cd885d0fea31ac1b58bae8203021408580570cce1984311862702020eb424d934d0a8622d45a34101804e015c30480e98bd6440a013c085015e189414d8027084a2e3a013c085053603a408b80af0c4a188c080826b004e4b8c47b84828203) (ReplayFast.packedGroup 6 0x17fc2a6847f129212a407e424384620b2c401858902f23c341c48ac6806b08c4183894d013e08c40bc81bf0f7e16fc37e8793060e15840d48935090600d47cb856d14160d8420f91c518ed08f626a8038847718743c78bd924c508c6118817905a20d04533803909ce195c0bc81bf0f7e0b448bd8179037e1efc5b389410ec221142568036846f45641804235a28a1e3a118c179013e2bb4143422f8b7a2452114c0dd22ee0c02110ca0709820a1a064c59d0191087e3a08038843b0d8c0344203a062006a100c94d11da267c4e28961141507fe805803883ef30440fb8c2481a7034c0ff8d29077234b20ffc3bd0786349a0f9c1271fc107c61d0888e82b305641ec806883d71ed401c400d801a0d0a0f0c00d0fbd07660068ab883a7003448241d1801a43720e5c00d20a9071e0068abc8387003479641bd801a11ca0d2c00d1171068e0068f38833700341d24197801a1be20c7c00d259d063600691a682df003496d415d801a3b9a0abc00d23a9054e0068fe4829f003492840e1801a03820a3c00d2065050e0068f4e827f003419b413d801a3faa09cc00d1c4904860068356823700346f04119801a376a06cc00d0cd90306006861a81474d042b581ef02fa3764492407b91163c2a03ac00d0c8e0a4c30d406b89f200e2008c0c9016603242cb801124de38b45ae811b01ba0654034800f03e62a5432587c51cde411c086806b11da282c4cf81bb04fd01ae064811b00d600446fa803900d2003c0f98597152a192c2a880f900ea03242cb801124de38b45ae8649023601ac6fa803900d2003c0f98a950c961ef46dd87bf0ee6279c97b8a350b8a0edc1e290351eca3a0c74283db007e2fdc0a18f5e80eb03242cb801124de38b45ae8649023601ac6fa8069001e07cc54a864b0f7a36ec3df876100f6171409c9034802301a4064800f023607cc2cb80dd152a192c3df876106c2028c01c906113de032408d8069001e07cc2ef85510b2e2a5432587c51cde0d8405187bf0ec200e483089e713d618743e0834d0ee61ef46dd80c112820044035807b0b8a3d9420883db0ae6411c7af811902860e72008c0dd0402065c0cd807513de059c0b78010818300e483088e0814703243ea806a80f700e406e906113ce4bdc4f7406b8192046c01983f3001a032401985511116192408d800f00d2165c0598e2d16ba01ac2048501016e3a0c819803f014501ae00680c90b2e00cc0598e2d16ba11ac03591a700f5028e1588c3080d7032401980b300d63a0c01f85971c5a2d7403dc15900d101ae0648597006615440598e2d16ba01a4035830b02b101ae06484bd00d2165c01980b31c5a2d740ac8125019200cc2cb80b31c5a2d740348159007e12740649047000601442cb8033023603740598e2d16ba4a5c03485eb22960304035807b2436036411b825f065a028c6c883b71b09028e0ab84311ace028a03dc00d147e40cc03d411b819201a408d85970aa202fc716857316ba048409e8ff51d06463c204413d8ae638b42a88f7d081204e6741803f02b104860648551017e15cc81d411b8166032208cc7bf0aa2003c06e81890c3a264c4cf893701f2195455980390faa2642080c2ed050903260bc80628127175482b406380c600bc4cc406380d200340bc899901260c1c50388e70192120c27e903300c626b2064c30702f2281c73687bf0ec20034171869b157a00e40bc8521124627745e989e88127003434d8307140e39b43de8dbb0f7e1d8438b88330312024c171826b124e00e4353866d13d213e44ee836321c605043dc81871359024e1838a0711ce39b43df8761031212bc3b9848300c626b4045919d00721ecc4f44063a602018c501408f8ca21efc3b98189140e05047af4087896201a2037c00d030e40ca031ce6d0f7e1c5c2c1808725d900e6047800f13e6023c34c809300de018c064861f13ee18ec01c89950b3627e44fa865505da18cc50789d912f217ec2f284fb13c903f62ce8068817711e4034406f817601bc2df89f280df01bc4a140bb80de1684064808f12fa16fc05d406f801a0324047810100de2c7c2de80fd15e904062d0800d011e27cc2de89d901fb062c1d240e986ce01a2064c0c901d20a7c0ca897913b216f4481406380c600da074ca0f011d0326047800f13e502ee0078b1e80df003c04740159806401c036806f0a92320c00a80a725e9018e03181691375024e03189ba811f018c18189ba80c702ec0478063003227dc0df830713f219543e08c430312250c0498a0f13b1031e00682d28177003405d869d05c6007c4f98dc1003227dc183806312f227642de83008177023c0c4409b9116026a047c063005214c400c89f7037e1efc3b0830713f219548cf89a9017627cc4b4809f13b2250c171801304d6279425280c9011e08940ef80e90c06031a074c01913ee018c0df87bf0e2e0b6c16040c980c600644fb8827019209e413d897b04ba1d7c8d940c9801a27cc04f894304d61a6c6f282e3104e03240888ed08193003473c8e7103da0dd420987d28177003400c89f70a62467c41380630052191c0df87bf0ec20c1c4fc86550f82310c2a88aeb003e04f44a1809313b2168c2c48069095e026c4f282a3017625ec7048457018f120408581bc817700a42cb801f14be01a40df87c1060e27e462186551286024c4ec8551061a)) (q (ReplayFast.packedGroup 6 0x2c01c8033208e01c406e80010c9200d44cf8a0b0376000c00f82b0806b00e400580a500c200240008993134e4c044f54033803a018c4cc8713005e03744f488f7140e0046030818880170024000801d006606a4501829f006a00444cc8713005e03744f48a07260226b4005808b0076043201ac033001219242d4801d006606a414f871301ba27a45038035007201840bc403587de13e40458110806700d409d8069006649bc2a8800906c202fc12591b90f7e1d8402189ef11a20102021c03502760044445803324de0de42a8830d12f6003c004824b237204342a887d50c8e00e40608457154900d61258009001e46e43e3878d0f7a36ec086888b1c5a00f42d1806916ba12bc01a894d02e224ec579804b127e02dc3e1850319f900d6007810d007a1544004818104961924021808f005209dc29282b70069023e2d1803d1c5a092c004800f23721ef46dd87bf0ee604348f883db07de00e402589b3025a026c7a289ee809747c41f780390012154432492f70b8a4a5c7428fb71ad6086c9264043807a38b400485a316ba01a4125800f23721efc08685512312010c0258eeb011e00e4323846b031a0562047c4af0f8e1e3407c85050f86275a025c03d0aa2222c0259195016d012e01e8e2d0aa2222c8c2814e8087278c2e0867f02e20c0411d89ef02aa2712020c7d5007100ee0308038801713f40cb40098012165c06440098b2e002c06f800b001231dc2e986990371002e004815304f209dc1098c770ba61a6492585ee8013059c0058557267e174c00481d70b2e06fc0a9827702ce174c6d18039001206243de8dbb003a00ec1358a07137e26b428290268077174c2cb85ef0d36055a004c1670ba6368c01c815304f609e4638825d07b631dc13b8619037e1ef46dd86450b2e06a40c4818f1b8e492c2ce91f900d212bc00489270cc6000400e803b0082012c047403b803a107c021803b011f023c1f041678b2e037c425859702af0074746415382ae155c65e81530c8a030422b816702f3283c14341678aae00e406e81bf0b2e00745528a0682af055c2ab8153007232f406e86450182115c0df87bd1b761efc3b98597003a08820abc55702a6055c32280c102ce2404457829f1f7231c434c9133246d059e2ab81530c8a03042cb8557090631c434c8263246d02be6b18cea80e31c4c0084009803a281a000c071015e1544004800101ba4654008400191da01c40598000814b00e42828c571d6901862528f5b0f7e1dcc3b0881e80031954030861d0002002400881bf0f7e149c46740098b4601c2000c071014a01c473687bd1b761f143a287bf0ee61d841fc806109da02bc15d801d095e1dfc0b3803d01160a0c01c8a3521d64bdc0b8844b047e0bdc38f87210e6e08243d9804f00020024029836f0799055627b8146815f01840b888db02aa02bc389801100e2007c2c4809a815f0184276807111be05e447680b3015e233a0bcc24b00e1055646c801d11ce037447680610a62177c06e81a111c212945b78f5b0f7e1dcc1f381710072236c00f88cf0b821f5446f413f91ea00e2038c01d11cd01860c4801d001e239a01ec5a3002100760bc813f02f200740da819500e2275c12481bf0f7e01c430e85bd046900760df87bf0f2606d40ca80dd00e208bc4f181bf0f7e05540da81950f26071c11781f30d3201c400e803d1349007600e856105c209dc2b58f6703a201820f9c071136d071e0df87bf0f2606d40ca815500e2071c11789b700e206d40ca81bf0f7e1e4c0e3822f0add071e0df87bf036a065410c41b580e20a7a0aac071036a1a6c00e82e300e205540f985bd043e071c114421f837e1efc0ca8155043307cc124896913cd07ce03889d682ab065400e82d5003a01c40df87bf02aa01a40f9836905c6074c2ce80dd160e02f4873803909ea05ac14341f38f2615a42b6854d0b7a16744ef4155803a0b8c0df87bf0ec21e4c03881b5032a074c26f839f0ad205542ff85c282ab1e4c2b685bd13ad04fe009801c81474d0414881ef02fa028c535900507d2175c22140c585c207bc02e8a6e807b06fc3e4872f1cf644ec01e4071803a01c4488810280e3055409f8179037e007401c801303e616740bc81bf027e055401c801d002607cc1da80dd018a086429281bf0f7a36ec1fc803525ee0b9c11f856b043e01c47a88a34843f0bbc17989a080e30334038421980a2014c45f883483e703143df876100d21e047a34155827e007427e819b03860df209fc179003a23dc14382e3037e1ef46dd826b0d360ccc77b8039124e0a1c18381bf0f7e1d844f78f5702163b3a04fc269043100d60df87bd1b760c7c70e90eb0b8a087a00ec23102f20c1c2b0801d0b7e027c24181551ed208da00ec179006a250400e810b02aa247407ec16b031100d611882cb12721584118817909060b2c01a81bf0f7e1dcc07e803909f20fbc088c46b02221cfa07ec48307ce093200ec231059615840bc8483006a06fc3df87730f26192449c801d0a96155c2b385690cba0d8489089411bea00e422c812d07ce131c78c8188803b08c41658939119e158424181a9006a192407e871309fe23bc12180391cd204b467b813f03e616a42c5801c81fb08c42b08179090600d40df894101fa0d846fa803901f20936507818881fb05e40df87bf0ec21e4c2b685690cba) (ReplayFast.packedGroup 6 0x17d43198631006603742ce8c710316040c009806907b60744021801d080e062203cc0b112d9018603c801f001616fc2e0800100861f5403c801f001617040218045002216fc000800f031200bc32e85a3025e029c29e859701ba18c4034869b007201848ce814705be00a400e805d0066073406180b50b8a17ac33a833f0fc60b9c3d089810e4502d62cb85a300d215447b28ad30732103c60f40a7808a004403c801f001616fc000859701ba18c42e08043001e062401787890f0e1dcc6dd86750b8a06ac7b2803900c20f6c8ce90f5003901e601d8079001616fc04dc001001e0c0a03cc079008616f40534079808a004403c86990262031c0304079860600ea030c039006a018c07c8061003e002c2df85c10002010c0078589031200bc161803300f20f9c04d801c80f3165c06e8631003e1ddc3f28e0d0cea05ac17385c5006e4a5c7b2877500f20fa40838eae80c300d4030803b05d602d43bc87770e5e1c743f28f7b24b228642fb817f0a12142c33b823915c639ea05ac65d006a00ec175837d00c202dc0ef8c7701ba18c405f85c50cee1f843f387170e5e39ec92c816d02ca07ec116860302fe02d42848a8a817f4a5c2db800107b616fc7a28f5f001600743688188816f00d4175865d0caa0b1438e87e7016e02fc70685050312003c0cd80010636010a05fc65d0bea19c405a40b785d619745548fbb0bea037420284c6816b130c3bc87770e3a1f9450c402f8a0600ba058c7e105ce0bac88580350ad600ca04fc0bf0127299c2738038811726dc4ef899112c224fa037c0e5001101162ea80450b42022c183880f03f21a3402286370d06126c02285a700d2022c2d081a901a601a43468ad7087501162e78045060e024c62f806e813b0d94034409381160afc18b8641008a175443a85a50dd6369c049819105ca058c21c81cb0172137c9a584c90072473406a809d0b4e297c0ac409d8cae037400080c90a9a449c2df800a811721d4154408982320a02037c045009303741588002808b47342ce85db0d1a44c464b88750b2e166c88a8001008a203c0378cb10072195c034825505ce05247558dfb00f603246ef8365011501166588045048a0524024826d0316165c42f80b1017101266588045048a18f485c804918ee0b240b784930b29012665885db00921dd418440498b3a166c0e58cb1008a0914034863d217209c4922859701aa06a40648c7118ee04d49a5804909260764167816e808b176c7cf4027804e004c0f78c7701ba007c1588c5f0005009e00f8045004e094400080b5013e0104044801f03de31dc06e802704a20b84111825521b601142ef82e7011600042ef83510139009e022801f004e02d6188837a815b11240344027808a07bc04480b300820004013809f8b7a010a020c6550021009e63b80dd000215340ca85df003e027c02080271371027e63b80dd0a9a06542ef8e2f02e202da045cdc90081011602281ef05c2007c2d1885f0116095c1898205061e027c0be408b85c201142d1885f03de007c045861704ee25442da8ffd2436094c787408b85c2168c0458fd705ae0b72022c045014f02cc000404580d2022c01c81ef0112007c63b80dd0a9a011400e80a3032a15a43cc876723d60622051c2e104ae0c4c0518204807b01040b8803c813b3d1c4f340038186000a044c1ef0112027417081c3001e088c0538fb118cd029e17082e8813b022434c80c703de2932044c08902c61502046c2e103a21a64063800f07ee138c0ad4089811a1a641a4801f0111023600782e1062a3f3c31f927881130b840e88699018e003c5738fb102b501161b3801c803f011400f884b0b5101169058045011207a404680b510263c3a046c8131185011604482e303a6204c135801f044a088c6db804508263ec43e9408982ee0234053826b05c608940448fd92416088c0e98813003e061c53784e3013a3ec4719855f034613343e940a78152029c0bb81ef015a0c942ee40ad803e09ac17181d310261a6c2ce8fcb0bde16b40f6808d015a035c6328b630f96007c13582e303a6204c34d859d011a07b42f785ad1f9602b406b8c650fae01345b185af02221a9c0388b5500850446068850081af0b8c044916d067e0a6414780c1037a470428040ad84d60b8c0e9801f09f60c1403880fb015a3cc420140ad81ae085c086408d84d61a6c2f7801f0d82023405683810fad00060008a04818700040614073800201ca086c00106d903e6000826481bf000419a40dd80022822064c00125c502fe000918a817b00045c340b780022c32052c0011595023e0008a8e80f700044ba407180022ba2037c0011635018e000883e80c3000441d404b800212e2021c00113c101060008aa2807b000457e403b8002270a01ac001136100ce000899c803b00044f6401180022832005c0011295002647580018016000401a80330022062c00481d10312042c0b580bc8013002c000803500660074008801313d20024501862d0072439c08580bc8023007450380130316040c4f4819b002200e2017c505027d000600e8001006626645038307005d00d60d8800a80030004019c0b300150006019829f00f6002c0048001003a280c4cc802f260201bc4d6403380160024000801d00e20374019803d140620cc4cc8a0711024c044d64033807200cc00781890012))) (q (q (ReplayFast.packedGroup 6 0x4a4531812b0185006e2a880b100d5004e02280110caa000c00e806121b6027c3db8797003616742cb80010192004a00dc0dd008a004432a8003003a018486d80270002026c007855102860622009c0e90ad9000e0338041003e019c01e80670082062c010800301a2118c009801b040640ec1bb80f310be3a440d24041800606a4010c06700060004068846300420d8404e8a8d00850086022808700f6019c0018001013e012401080411bbd012603380630026000c000808700f6118c27f903b06ee216c0c9804906fa015c38185c50ba606cc09c80dd0c52153452a8f950ad10126033804500ba0122043c06700c6004c001801b03162ca4101903b01121242031c01300ce00f606f8a0f0079004e009806720760d84022801f233a012603080868027004c033800301d6008400080d10092027c34d80450002030432b808f016e04f2009c0670006011401080010c3e004c01980110c66018a044cb2903da3f2411384110b71021e033808f013e000c060800080f7019c00180c880930274021403d8006034451940218006019c075807a8007000c7bc8597007a01240598067004233742b980450012004c0338f6d016e21440828109024a062496980330562004442482c3012200d2024c0031eda02dc32b80b301a2019c7bc802119ba0d84428800b0312010c03980ad16b6340201ec02101a2019c0018851002600dc93a82b50012016c61b8087031100867bb8003800600842b98f16800700f42cb80db01ee019c00980dd0246411c001402181a2004c3358487004215d409986170c1e15542a78049035e37dc08740498026399c68a82b2804302dc3358049004202cc3d84049816615c40448f05002619ac33180670f62426402281b70092042419e40898026118c32190d101c20222010c02104fa06140c18fd725a503462d1859d00ce0374068809f019200042a6871300f601142fc801080c7027c008803b00c647dc09d40c18192377a033c5a70182019c7b680b71eee21442cd80450212039c75180cf21ed039e2d080c1070e019c0848f6d016e40c47bb922925a60494055832f0051019e03380c1802618e407f81230d75019e00c8013055e0e1a014cc8317de0354538401380ce00a4323801308c6163c08c81a680cf00a401e8029071a004c00b87b11eed00f61c6926e8053004c23180670cc6137c27d80b709fe00a400c87e91c4e039c01b803d02e6062201ec963158a195c32391270a9600f406040e780ce198c01487e9003213ec4ac403d8c2e01d2014c0130c8e118c152806709f600f4014810b01bd00a60148546807b019c27f8013007a33749838f76807b004c064806709fe004c05b84fb0cd6002c88a865701e200d413b914305ba077c073803c81e304b40398c6e80cf3db41508f8d0216019a076c0fd006d02e600080610f6e1e5c33c85f30ac901962f58db6804f009c00481cf0015018e01982ed0075012e00c905f003a03c400c905f00e2053c031854102c2012c7b9851b00ca02e416f869d05fa47440f3404b81e20064098905f00e2054c7b98161022e03b4298849b020a4bd46418bef14e240b4025876f2021054e34e8c630d5233742a0849b02b1053e82f801900e204c434e8c63029e011400c905f00e20a9c01980350d3a004417885410a06380c05a8548829f03b44b5854710c104c600c801e81e3417c0a78019022e14c4007801f0002032400581a90b7e283c1c780a51a5615b43cc879b0ea21c0400e8073008603c41a3820f191a08340988f091fee077c0fb414fa0be0064038414780e60012075c01f003502fe01380c880d702f403591b7017e08f401092c68137168400780450166168c04d8147016e01ac2a890db029e49bc0ca80110016010c00e8655043a03aa0a7d0db06c2010c0058149813e1704008818900e619540568cfe8137168404d41438caa1f3c3b8867d21ea18c41ed8c7101b9026e004803b01360114013800b00760964008865500c2187c0ce81432146037463b81df013e370a0a1c61f002219540308797013e1eda09fc6550cae07ac008413b805e04ec02183030016027c022800f0022000432a831b0e021514004413ba2c60c0a061c06b017a030a09ac3b508a9012e1da804a80d30edc0344131888a01a2097c3bd00d104461dd8068820f0efc0344103878201a202cc05900d103e61e3806880b7016c03440e5895601a206bc3b900d103561e4806881a7128c03440cf897a14ba01cc4d70071030e26c8038817f136c01c40bd87de00e205bc4f7007102d627a8038816311ac01c4079819e01e2053c61f19ad01e6214829c805f0114013c02f0b8a01e4013895280f3007c01d8303003e00ec008803505d600bc2e280b3222a1954030809f0f9e1dc472a818b0da2074400e803901f211641628933098d00be00f803b01664454008802f00f20624053803505d61954030809f0f9e25b407c8a80814f1a6405980010022195403082e10522050c063833b01ba137c0ad80bd0a9a0dfa03cc02f0072138400f803b01664454008865500c20e8c3e782e705da0bac8f9803312be00d2017c0b3222a004403080a70162062403c8043005e027c8d840b1814e007c01d80b3222a004403081d105c2027c01a82eb12d901e627580a7003e00ec05991150002004432a806112d201e2053c01100c2) (ReplayFast.packedGroup 6 0x1abc38787e70e5a3834015832a809b0134867400780ea001a04fd09b000d027614d80068137048c00340018002001a04cc295000d025e14b8006807f00dc0b4803700ae00fc07d804301da018c005805b01ca005201fc03f00221bec009803703e209640fa8fef028a428c3cd86f721a900fe07a8056804b3aec01f8025035901b604b806d01aa04bc61d4097987a366c0818d9e812b0084459803c80db30fc0838d9c804b005c012806d00d30494003402d805a36746cf80691b3100b60168d9b01ae365a016c02d025e3652012c0030026448c055802500220ecc0ac40939a62040c696407b808a23b2039c07301d201ea007c00f014502460078200811f003c12f408d801e0e42045c00f242d02260079066810f003c0f24083801e2a2203dc00f12ad01de0078ac480e7003c5094071801e4912035c00f1f5d019e0078f5880cb003c40b400185560002031c6950001018631c800080bb1a4c0004057801e26e2025c00f136d0126007831c808f003c4e04043801e236a020c00f137d00f600789c48073003c4c64033801e24ea018c00f134100be2918998804700640008023000e00bc1558037094e00cc0778cea800b008c002803d1b3d00be0028033004614c42ef8007003200d4092802f02e200c401d8dac8063003c4c68633102e00ec29e80af19d61e1c0a08dbb1a1619d4071929d093617140ac8047156100be2818da1005e00c433985370bd636ba017c6730a6e000428285031b5e18e40588593094100160078033004614c42ef866f000e0b9c14b815f20ee485c12780190072490c0928005005e00c6007853702e210fc46d402f801e045401840058002001c92181250a06126c0ac8361005e001201cc00f000e19bc14b921b063a41dc1298a8902be3eac90b82e7008200e4281804304e6211c0b8898c8087003c7478f8a807302c401c866b1f5a0b72020c5310cde14140678d0d028233b201ac00f006900f600c803b8016034a019d367006500d615780068067001c0918036806305c446d402f8b4e034a011c1890002169c00c8001000e008c155803701ca03bc07d8cea804700042cd80190046009c01788e9141e13c44ef800f0002270431986550b42280c1b4807c805f000400c8023004e1954507802f006216842fd88e68063000400c8023004e283c01786950376004c00090a90b4e0e3c10e8d4e805f00040078e3d0d2a19bc46f81bb0b42277404590a91a920c7490d8a8903de023403285b6804f000432a899b0b4226642fd8a0f1321008e00c82e70042008c46b84f10022266c0178027126d00be0008655039e16844cc402380020084176859b0045009e6f385408047000400789c104be002c46d8023127616844df81a9158a427c53681031a61008e0078001000e1a5412f800b0032031c01189b7043a2e146a74021801e2a9c911401f820e34ba00cc0190037024c2ef40198032004c4f440198032279c00d80010c76003c4dc801d82d200da00dc00f0032279c00e86570c3e26e400d899305da18cc00f85030a16142476684fd13ae16f418d863512da1abc0658233020200c447081bb0b95007e00789930c6626e4176861f0cf216f450789d6803b07fc000401b808a27ba00cc00f1e8d004e2d080008023166c000400f80320002005c5a700010026004800b187603e46ce400b81ae044461f40099b3230e40818d94800f1fec000c0030001001629e8a7d1f250006005802f000a03ec153801f0002177c86d804500c2004400e803300121954972865f0e1a1c74009803525da0bfc0134005800a00bc00f80010bbe002c86d804500c2004c01e8035002206243c787e1000e00cc15383ca800f385c2818020800b00bc00f80010bbe002c86d804500c2004c01e800500e2004415380350066002466d865f05e209d4386871d18b2009c1604005805e007c000800b00e60624002816b012a2a4c04c8097229600dc00b80a9054e071408640018092003c017801f00160324000804500c2006c507803b1d8e03ec46382a7024e15040ac81fd0b3a0e6c06e80071ab6473c2bd403b805e007c00780c90352006c507804b0a620c9c6678cd10076045c2a08f73016a224c0668cad029a05d4371875d026a3ae443e83dd1996206c666403b805e012c007801f019206a45078037028e334404a811f17f9006e507800f005e007c0d480c9009602941c78cc9260e01cc646400b813e00bc00f8013003600bc00f80770036002c02081950076165c000400b8082006c00580dd008a004432a801b032a0184465800080170074017801f0016011400890db00c2003c8f8855103120f6c0a190b1017a1d3c021821d06e50106017801f0036168c0d4401b808a01042ef80110caa00bc00f80570012002c00081cf01ba006c2ce803a80af006c0208189003a168c0698d22803700bc00f80c9008a004432a8041031200742ef90db00c21f443bb8049006a0f9c2d1801b0192002c02280430292168c10e4049805e007c0094041808a003c05f802f0096331400f80fb141e25ac0398c8a807700740308a91017500be01d83030076010486d802f013e0114008803505d604fc00780b90a0604ea017c02f0025010601d8303003a00bc04f836121b60184007800106d2010c0058009027e374c32f80830e0233ca01ec013011d009e75680dc8043)) (q (ReplayFast.packedGroup 6 0xbc007d10b18b61f8c30088c0801b000c009803b13d1002600c800900020072004c00d008a005c0088a0b00ba267c0dd80090f221e6c3ce86f7171244ec0ed40098006005c022899f003e0044505854d001627bc0748019142a15a44f18195001e02544d9819f001209542e2801a801b000c00f80450022005c505854d001627bc074801900b600dc000899f001a28542b489e3032a0754007819f136500360228011002e282c005805b006e00044cf801f1086158400c87910e161e749738b8913661714006401f8006002c022801713de03a40088019129a024400f800100b600da00fcc990de6021200bc017000200dc0b48018802f005c0018561000e006432a800b00220084176910b0c661f8c3d08b8913d603a400f8189141e01f44ef40218006264c00f80270311007e0b88019801600640098040803300440238019008a00f200cc0030a9a010c02b80e9003200cc2df80890ada1e443ce800523ce00e4000803e803301140098003004200f402180410022011c002800b003200e40478b8900561e942f5874b0dee008c69b80d503b50066001804300ae000400f80370bd64d3400c4021807a004c0108011008d0086001804104aa010c02b8005003e00e45c4879f0f4a1e4c3578a1505fe012c0628030803f0004001803700ba01040218057001603a402d80e50316017c62280d91dc20e3c20a88d48033016c0728c5080131534361400780220014501800511d2001402380070b8a001400481f50cde0bb441c800d001626bc001801901d2007c010832b02e20954856818880431cac39487930e2e36ec18c8568803f00142e281990036095480d8eb30e29006e02e85ee802f000c00d4009800a001c4748047000a0bb44a485bf01420674542872b0e52077c3c98dbb109e159a003c0050022266a002c00b0026000c004801700aa05641c78005000e002400b802100aa0564770800f048e024c06a801e8043001c004801700aa19bc024802100d9005e2bb800b0b8a001c00480550cde0e6402e85b30b6e17bc30b824100b2021c10a80350136151c0144009801617142bb8005000e002401a839900ba19bc2d985b70bde42a430b824100b2041404d80690212021c1088215026e212446b4009801600240ca800700ba001433785c5002e004c12385ef1e5601d43378049004200b200bc0130012065400380050cde091c2bb85c51ff201d40e48049012a014a004c0170016001c012866f00263c2c0d48577213217147fc800d1f4e01240048c41000601ca012c0130049005e00380350016018403480130aee305c0288c130392027c06b80171822000c0ae4007800200dc2e28577000e002c0268065002606a400080e5009e019c08e80f90206332c69380030e71019e003804d0016004c072804f0b8a15dc03281a900ce017402890ef0bdd013e03c8003057901360058007000215dc2e2804d002608ac0d4804f1a5e019652f827700b1013e2bc809d1a25013600385c50026019c0d4804d009e016c60b8065127206744d640658b8a019c02d857704ee016403f404f8b8a019c003857700ca09dc02c804f00fd016602e8061024217bc03883b2809f01642e28067009e025c036404f809e001c00981a9000a171c2e4806b1a5e01dc17782070dda413404e8d5480d71714083809d07c5019646c804d800e004c0d485c500ce19bc15d804d05d601dc60b805b008501362bb8a5f0b8a019c02e806d00d617ba003c5770b8a002c1458067000e013400183990b66185430b855d023648cc04b86cd16da05ec02d804305d636840c4404d8b8a019c145800b009a016c032807f989215e404e8c22809b0a2c005804d01ca01e600188e0809b171404e804d0af2019c0058c23020e0f8a026c007057617142e485c7000a019c145800b03ea15dc3378c49009e016403c8d55009a02346ce82eb008501e604c90ef1b3a35bc17981dc809b019c0fa805d03c6357403f801302b217bc0268eab1a5e052c0e0904c80cf002c000805d269a17ba003c079001617147a585b50516000433780030316001c089805f00ce125446c89a700b603940bd40798b8a0a2c00580010aee01e42db8fcb03de000c0c5805f012e23644d3805b01ca308c0bd85790936312203ccff90b62002c30b861503c20204009806103161284537811308723aaa032c00301ca0062029cc3b0af2306a028cc0d0af2304a002c00b000a1714015c0130082019414186310aee19bc021808f005600cc7fc800d03920124010803118b21c446a587a316f604bc6a4402b80260a0c2bb81f5213e29b40ce81a90222040c0018d131a56448c0e4400580160014176802b014206ec396870f050900ae00180130caa239c47085bf01d217ec8e588df141e177a002c5c70b921714002806f03760bb414185770cde004c4198947105e3fe400681c9009226b46a58769033e09d40a6825b0f5a082c29b8785025a1432002c5c70b921714002854d0ac20bb414186310cde0144015828904ea1fe446c800d119d01460288052800b1534176863103760014029c05320c900160dd82ed050a06ec03082ed0c621c44357870f0f461f9c3968b7b217a0cac1cd850302a2000c25080b1014e33ec03c8004801b254c7a582e103de01d404186150c2e183c4b2800c80eb41d44a98f4b03de022c30b8b788057) (q (ReplayFast.packedGroup 2 0x6244078063000e00240098a07000a2664000803700b63fbc07d8014801b004c0064005800a06ec007400d803215dc0048045140e00140068001133200bc007c2ed001d0036004891a800f0024003880f001a0622003c0030012004c50389e9000e000401b800b01c9001e00c800913320bb400880071406) (ReplayFast.packedGroup 1 0x30032001432a800111c2004403788e90bf6237c5078302800b01ec000c0010012004c0088a028003002c0018019001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31613 : (runProg 6 (evenMask 217) (s31613,get4 s31613 0) p31613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h80 h84 h90 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u11 := (R u75 Z493 75)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4191 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1089,(R (R Z5402 u26 26) u90 90),Z1089,Z1089⟩,⟨Z1934,Z6737,Z1934,Z1934⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1282 u90 90),Z5544,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2159,(R Z6927 u104 104),Z2159,Z2159⟩,Z3257⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5107 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1583,Z5738,Z1583,Z1583⟩,⟨(R Z2396 u78 78),(R Z7353 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3534⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R Z6154 u108 108),Z1751,Z1751⟩,⟨(R Z2638 u52 52),(R Z7742 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3755⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4275 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5432,Z1119,Z1119⟩,⟨Z1977,(R Z6813 u104 104),Z1977,Z1977⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z316 7),(R (R Z4789 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u75 Z1384 75),Z5600,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6995 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3319⟩,⟨⟨(R u75 Z574 75),(R Z5147 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1603,Z5837,Z1603,Z1603⟩,⟨Z2435,(R (R Z7526 u28 28) u104 104),Z2435,Z2435⟩,Z3610⟩,⟨⟨Z887,(R (R Z5327 u26 26) u90 90),Z887,Z887⟩,⟨Z1788,Z6406,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7788 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4311 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5462,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6856,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z337 7),Z4857,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),Z5661,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,Z7082,Z2316,Z2316⟩,Z3373⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5198 u26 26) u90 90),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R Z1657 u80 80),Z6002,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R Z7592 u28 28) u104 104),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3649⟩,⟨⟨Z940,(R (R Z5347 u26 26) u90 90),Z940,Z940⟩,⟨Z1827,(R Z6518 u108 108),Z1827,Z1827⟩,(R u62 Z2792 62),Z3860⟩⟩,⟨⟨⟨Z164,Z4464,Z164,Z164⟩,⟨(R Z1207 u56 56),Z5511,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2102 57),Z6893,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1535 126),Z5696,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2351 62),Z7146,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3472⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5235,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨Z2560,(R Z7690 u28 28),Z2560,Z2560⟩,Z3708⟩,⟨⟨Z1044,(R (R Z5371 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z1894 u53 53),(R Z6654 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2862 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4231,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1098 u30 30),(R (R Z5410 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1946,Z6768,Z1946,Z1946⟩,(R u121 Z2951 121)⟩,⟨⟨Z285,Z4691,Z285,Z285⟩,⟨(R (R Z1364 u11 11) u28 28),Z5571,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R Z2183 u108 108),Z6947,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5125 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨Z1588,Z5761,Z1588,Z1588⟩,⟨Z2415,(R Z7383 u104 104),Z2415,Z2415⟩,Z3550⟩,⟨⟨(R u65 Z849 65),Z5306,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z6274 u104 104),Z1756,Z1756⟩,⟨(R u116 Z2645 116),(R (R Z7750 u28 28) u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R (R Z4285 u26 26) u90 90),Z35,Z35⟩,⟨(R Z1128 u118 118),Z5438,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z6831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3018⟩,⟨⟨(R u71 Z321 71),(R (R Z4794 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨Z2256,(R Z7022 u104 104),Z2256,Z2256⟩,Z3328⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5166 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u16 Z1614 16),Z5846,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2440 107),(R Z7541 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3614⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5332 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1793 107),Z6422,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7808 u104 104) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4340,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1167 71),Z5472,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,(R Z6865 u108 108),Z2041,Z2041⟩,Z3071⟩,⟨⟨(R u7 Z341 7),Z4877,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1475,Z5666,Z1475,Z1475⟩,⟨Z2323,Z7087,Z2323,Z2323⟩,Z3385⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5203 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1666 1),Z6018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z7600 u104 104),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,Z3663⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5353 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1836,(R Z6542 u28 28),Z1836,Z1836⟩,Z2843,Z3864⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4487,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1222,Z5516,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z6897 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z5710,Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z7158 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5248,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1729,(R Z6086 u108 108),Z1729,Z1729⟩,⟨(R Z2584 u52 52),(R Z7707 u104 104),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3715⟩,⟨⟨(R u117 Z1053 117),(R (R Z5376 u26 26) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1900 117),(R Z6690 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u116 Z2909 116) 120),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4259 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z5420,Z1103,Z1103⟩,⟨Z1957,Z6798,Z1957,Z1957⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z294 u78 78),(R Z4755 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1369,Z5588,Z1369,Z1369⟩,⟨(R Z2188 u108 108),(R Z6961 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5131 u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨Z1592,Z5777,Z1592,Z1592⟩,⟨(R Z2427 u43 43),(R Z7496 u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3577⟩,⟨⟨(R u65 Z856 65),(R (R Z5316 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z6366,Z1760,Z1760⟩,⟨(R u116 Z2649 116),(R (R Z7760 u28 28) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4291 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5446,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R Z6840 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z326 71),Z4836,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5637,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2260,Z7056,Z2260,Z2260⟩,Z3341⟩,⟨⟨Z638,(R Z5176 u84 84),Z638,Z638⟩,⟨Z1637,Z5955,Z1637,Z1637⟩,⟨Z2454,(R (R Z7557 u104 104) u108 108),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5338 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z6438,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u117 Z2764 117),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4368,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5489,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2054 u56 56),(R Z6880 u108 108),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z5062 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5681,Z1485,Z1485⟩,⟨Z2336,(R Z7091 u108 108),Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5209,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1694 65),Z6046,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7608 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3677⟩,⟨⟨Z973,(R (R Z5358 u26 26) u90 90),Z973,Z973⟩,⟨(R u116 Z1847 116),(R Z6558 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2851 u53 53),Z3874⟩⟩,⟨⟨⟨Z194,Z4531,Z194,Z194⟩,⟨(R Z1229 u84 84),Z5522,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),Z6919,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3228⟩,⟨⟨(R u14 Z458 14),(R Z5089 u84 84),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1566,Z5716,Z1566,Z1566⟩,⟨(R u62 (R u14 Z2367 14) 62),Z7307,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3506⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5256,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1738,Z6114,Z1738,Z1738⟩,⟨(R u116 Z2590 116),(R (R Z7723 u104 104) u108 108),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3733⟩,⟨⟨(R u117 Z1067 117),(R (R Z5390 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z6717,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2938 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4268 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z5426,Z1110,Z1110⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6808 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z298 u78 78),(R (R Z4785 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1374,Z5593,Z1374,Z1374⟩,⟨(R u107 Z2232 107),(R Z6978 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u16 Z557 16),(R Z5140 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1598,Z5818,Z1598,Z1598⟩,⟨Z2431,(R Z7517 u104 104),Z2431,Z2431⟩,Z3593⟩,⟨⟨Z868,(R (R Z5321 u26 26) u90 90),Z868,Z868⟩,⟨Z1764,(R Z6382 u104 104),Z1764,Z1764⟩,⟨(R u116 Z2695 116),(R Z7772 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4296 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),Z5452,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4847,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5653,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2267 u43 43),Z7061,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3355⟩,⟨⟨(R Z647 u78 78),(R (R Z5194 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1653 u80 80),Z5986,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2463 16),(R Z7588 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3642⟩,⟨⟨Z924,(R (R Z5342 u26 26) u90 90),Z924,Z924⟩,⟨Z1820,Z6498,Z1820,Z1820⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3841⟩⟩,⟨⟨⟨Z159,Z4421,Z159,Z159⟩,⟨Z1193,Z5502,Z1193,Z1193⟩,⟨(R u57 Z2089 57),Z6889,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z387,(R (R (R Z5074 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R Z1496 u125 125),Z5687,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z7097 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3452⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5222,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u65 Z1701 65),Z6059,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z7624 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5365 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6610 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u120 (R u117 Z2855 117) 120),Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4587,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z6923,Z2145,Z2145⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z488 u78 78),(R Z5101 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1579,Z5732,Z1579,Z1579⟩,⟨(R u126 Z2382 126),(R Z7322 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3519⟩,⟨⟨(R u1 Z814 1),Z5270,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z6138,Z1744,Z1744⟩,⟨Z2632,(R (R Z7736 u28 28) u104 104),Z2632,Z2632⟩,Z3741⟩,⟨⟨Z1079,(R (R Z5396 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1924,(R Z6726 u104 104),Z1924,Z1924⟩,(R u57 Z2942 57),(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4192 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1092,(R (R Z5403 u26 26) u90 90),Z1092,Z1092⟩,⟨Z1937,(R Z6744 u108 108),Z1937,Z1937⟩,(R u57 Z2947 57)⟩,⟨⟨Z247,Z4647,Z247,Z247⟩,⟨Z1341,Z5550,Z1341,Z1341⟩,⟨Z2161,(R Z6928 u108 108),Z2161,Z2161⟩,(R Z3258 u125 125)⟩,⟨⟨(R u75 Z522 75),(R Z5114 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1584,Z5741,Z1584,Z1584⟩,⟨Z2401,(R (R Z7358 u28 28) u108 108),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u65 Z843 65),Z5297,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z6158,Z1752,Z1752⟩,⟨(R u116 Z2640 116),(R (R Z7743 u28 28) u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4276 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),Z5433,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6814 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z317 7),(R (R Z4791 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u75 Z1386 75),Z5606,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2253,(R (R Z6996 u28 28) u104 104),Z2253,Z2253⟩,Z3321⟩,⟨⟨(R u75 Z575 75),(R Z5149 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1604,Z5838,Z1604,Z1604⟩,⟨Z2437,(R (R Z7527 u28 28) u108 108),Z2437,Z2437⟩,Z3611⟩,⟨⟨Z897,(R (R Z5328 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1790 u43 43),(R Z6410 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7791 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4312 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z5466,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2024 u104 104),(R Z6858 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z338 7),Z4861,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),Z5662,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z7084,Z2318,Z2318⟩,Z3375⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5200 u26 26) u90 90),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R Z1658 u80 80),Z6006,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2503 u80 80) u108 108),(R (R Z7593 u28 28) u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3651⟩,⟨⟨Z943,(R (R Z5350 u26 26) u90 90),Z943,Z943⟩,⟨Z1829,Z6522,Z1829,Z1829⟩,(R (R Z2795 u53 53) u56 56),Z3861⟩⟩,⟨⟨⟨Z166,Z4468,Z166,Z166⟩,⟨Z1210,Z5513,Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6894,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u126 Z1541 126),Z5697,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),(R Z7147 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3475⟩,⟨⟨(R u71 Z751 71),Z5236,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z6074,Z1723,Z1723⟩,⟨Z2566,(R (R Z7692 u28 28) u104 104),Z2566,Z2566⟩,Z3710⟩,⟨⟨(R Z1046 u53 53),(R (R Z5372 u26 26) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1895 u53 53),(R (R Z6674 u104 104) u108 108),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2863 117),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4251,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1100 u30 30),(R (R Z5411 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1949,(R Z6769 u28 28),Z1949,Z1949⟩,(R u121 Z2952 121)⟩,⟨⟨Z286,Z4704,Z286,Z286⟩,⟨(R (R Z1365 u11 11) u28 28),Z5576,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R Z2185 u108 108),(R Z6949 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5126 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨Z1589,Z5767,Z1589,Z1589⟩,⟨Z2417,(R (R Z7388 u104 104) u108 108),Z2417,Z2417⟩,Z3572⟩,⟨⟨(R u65 Z851 65),(R (R Z5313 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z6350,Z1757,Z1757⟩,⟨(R u116 Z2646 116),(R (R Z7754 u28 28) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4287 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R Z6834 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4797 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1430,Z5616,Z1430,Z1430⟩,⟨Z2257,(R (R Z7027 u104 104) u108 108),Z2257,Z2257⟩,Z3333⟩,⟨⟨Z599,(R Z5171 u84 84),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5852,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),(R Z7542 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3615⟩,⟨⟨(R Z913 u84 84),(R (R Z5333 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1796 107),Z6426,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2757 117),(R (R Z7823 u104 104) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4344,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),Z5482,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,(R (R Z6874 u104 104) u108 108),Z2048,Z2048⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4887,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1478,Z5670,Z1478,Z1478⟩,⟨Z2325,Z7088,Z2325,Z2325⟩,Z3386⟩,⟨⟨Z705,(R (R Z5206 u26 26) u90 90),Z705,Z705⟩,⟨(R u1 Z1672 1),Z6026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,(R Z7601 u108 108),Z2507,Z2507⟩,Z3670⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5355 u26 26) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1839 u52 52),(R Z6546 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z2848 u53 53) u56 56),Z3866⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4488,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1223 120),Z5519,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6898,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,Z5711,Z1557,Z1557⟩,⟨(R u62 Z2362 62),(R (R Z7163 u104 104) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5250,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1734,Z6090,Z1734,Z1734⟩,⟨Z2585,(R Z7708 u108 108),Z2585,Z2585⟩,Z3725⟩,⟨⟨Z1054,(R (R Z5377 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1902,(R Z6698 u108 108),Z1902,Z1902⟩,(R u120 (R u116 Z2911 116) 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4260 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,Z5421,Z1104,Z1104⟩,⟨Z1959,Z6799,Z1959,Z1959⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z295 u78 78),(R Z4761 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u75 Z1370 75),Z5590,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u107 Z2226 107),Z6963,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5136 u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨Z1594,Z5782,Z1594,Z1594⟩,⟨(R u107 Z2428 107),(R Z7497 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3579⟩,⟨⟨Z859,(R (R Z5317 u26 26) u90 90),Z859,Z859⟩,⟨Z1761,Z6370,Z1761,Z1761⟩,⟨Z2658,(R (R Z7762 u28 28) u104 104),Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4292 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1139 7),Z5447,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R Z6841 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z330 71),Z4838,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1443 u90 90),Z5642,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2261,(R Z7058 u28 28),Z2261,Z2261⟩,Z3351⟩,⟨⟨Z641,(R Z5177 u84 84),Z641,Z641⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R u16 Z2458 16),(R Z7568 u28 28),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3632⟩,⟨⟨Z917,(R (R Z5339 u26 26) u90 90),Z917,Z917⟩,⟨(R Z1814 u67 67),Z6446,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4396,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5492,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6885,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u71 Z363 71),(R Z5067 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,Z5682,Z1487,Z1487⟩,⟨Z2339,Z7092,Z2339,Z2339⟩,Z3446⟩,⟨⟨(R u7 Z719 7),Z5210,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z6047,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),(R Z7613 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨Z976,(R (R Z5361 u26 26) u90 90),Z976,Z976⟩,⟨Z1848,(R Z6582 u104 104),Z1848,Z1848⟩,(R u120 (R u117 Z2852 117) 120),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4551,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5524,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6920,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231⟩,⟨⟨Z470,(R Z5092 u84 84),Z470,Z470⟩,⟨Z1569,Z5727,Z1569,Z1569⟩,⟨(R u62 (R u14 Z2368 14) 62),Z7308,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3509⟩,⟨⟨(R u16 Z777 16),Z5257,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1739,Z6118,Z1739,Z1739⟩,⟨(R u116 Z2602 116),(R Z7724 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3735⟩,⟨⟨Z1070,(R (R Z5391 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z6718,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2939 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4269 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z5429,Z1113,Z1113⟩,⟨(R (R Z1974 u104 104) u118 118),Z6809,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R Z4786 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u75 Z1375 75),Z5596,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6982 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u16 Z559 16),(R Z5141 u84 84),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1600,Z5821,Z1600,Z1600⟩,⟨(R u107 Z2432 107),(R Z7518 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3595⟩,⟨⟨Z876,(R (R Z5322 u26 26) u90 90),Z876,Z876⟩,⟨Z1765,(R Z6386 u108 108),Z1765,Z1765⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7777 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4305 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5453,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6849,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z334,Z4848,Z334,Z334⟩,⟨Z1447,Z5655,Z1447,Z1447⟩,⟨Z2268,(R Z7063 u104 104),Z2268,Z2268⟩,Z3357⟩,⟨⟨(R Z649 u78 78),(R (R Z5195 u26 26) u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1654,(R Z5990 u28 28),Z1654,Z1654⟩,⟨(R u16 Z2472 16),(R Z7589 u28 28),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3644⟩,⟨⟨Z926,(R (R Z5344 u26 26) u90 90),Z926,Z926⟩,⟨Z1822,Z6506,Z1822,Z1822⟩,(R (R u117 Z2771 117) u125 125),Z3854⟩⟩,⟨⟨⟨Z161,Z4440,Z161,Z161⟩,⟨Z1199,Z5508,Z1199,Z1199⟩,⟨(R u57 Z2091 57),Z6890,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1497 u125 125),Z5688,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),(R Z7114 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3458⟩,⟨⟨(R u71 Z745 71),Z5223,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z6061 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),(R Z7633 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z5366 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1871,(R Z6614 u108 108),Z1871,Z1871⟩,(R u120 Z2856 120),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4623,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z5531,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2149,Z6924,Z2149,Z2149⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5102 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1580,Z5733,Z1580,Z1580⟩,⟨(R u126 Z2386 126),(R Z7328 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3525⟩,⟨⟨(R u1 Z817 1),Z5275,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z6142,Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R (R Z7737 u28 28) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3750⟩,⟨⟨Z1080,(R (R Z5397 u26 26) u90 90),Z1080,Z1080⟩,⟨Z1925,Z6732,Z1925,Z1925⟩,(R u57 Z2943 57),(R Z4140 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4207,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,(R (R Z5406 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1943,Z6765,Z1943,Z1943⟩,(R u57 Z2948 57)⟩,⟨⟨(R u14 Z267 14),Z4648,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1362 u11 11) u28 28),Z5559,(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2162,Z6931,Z2162,Z2162⟩,(R Z3259 u125 125)⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5117 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨Z1585,Z5742,Z1585,Z1585⟩,⟨Z2404,Z7367,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z6166,Z1753,Z1753⟩,⟨(R u116 Z2642 116),(R Z7745 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4283 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u118 118),Z5436,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z6821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4792 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,Z5607,Z1389,Z1389⟩,⟨Z2254,(R (R Z6997 u28 28) u108 108),Z2254,Z2254⟩,Z3322⟩,⟨⟨(R u75 Z580 75),(R Z5150 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1605,Z5842,Z1605,Z1605⟩,⟨(R u107 Z2438 107),(R Z7530 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3612⟩,⟨⟨Z909,(R (R Z5329 u26 26) u90 90),Z909,Z909⟩,⟨(R Z1791 u43 43),(R Z6411 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2706 116),(R Z7798 u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),Z5468,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2031,(R Z6859 u108 108),Z2031,Z2031⟩,(R u121 Z3059 121)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4866,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1471 u30 30),Z5664,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,(R Z7085 u28 28),Z2319,Z2319⟩,Z3382⟩,⟨⟨(R u14 Z657 14),(R (R Z5201 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1659,(R Z6010 u104 104),Z1659,Z1659⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7594 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3656⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5351 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1831,(R Z6534 u28 28),Z1831,Z1831⟩,Z2825,Z3862⟩⟩,⟨⟨⟨Z185,Z4475,Z185,Z185⟩,⟨(R u120 Z1212 120),Z5514,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5701,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u62 Z2356 62),(R Z7148 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3489⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5246,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1724,Z6078,Z1724,Z1724⟩,⟨(R Z2581 u52 52),(R (R Z7693 u28 28) u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3712⟩,⟨⟨(R Z1049 u53 53),(R (R Z5374 u26 26) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),(R Z6678 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2864 117),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4255 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1950,Z6793,Z1950,Z1950⟩,(R u121 Z2953 121)⟩,⟨⟨Z289,Z4732,Z289,Z289⟩,⟨(R (R Z1366 u11 11) u28 28),Z5580,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R Z2186 u108 108),Z6951,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u75 Z531 75),(R Z5127 u84 84),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1590,Z5772,Z1590,Z1590⟩,⟨(R Z2423 u43 43),(R Z7389 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨(R u65 Z853 65),(R (R Z5314 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R u116 Z2647 116),(R (R Z7755 u28 28) u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4288 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z5443,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z6835 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4798 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1439,Z5631,Z1439,Z1439⟩,⟨Z2258,Z7054,Z2258,Z2258⟩,Z3337⟩,⟨⟨(R u14 Z609 14),(R Z5172 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1633,Z5856,Z1633,Z1633⟩,⟨(R u107 Z2446 107),(R Z7547 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3616⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5334 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R Z6430 u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),(R (R Z7843 u104 104) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1171 71),Z5487,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R Z6875 u104 104),Z2052,Z2052⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4888,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1481,Z5671,Z1481,Z1481⟩,⟨Z2326,Z7089,Z2326,Z2326⟩,Z3388⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5207 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),Z7605,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R Z969 u67 67),(R (R Z5356 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1842 u52 52),(R (R Z6550 u28 28) u104 104),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R (R Z2849 u53 53) u56 56),Z3868⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4508,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u120 Z1224 120),Z5520,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6900,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z440,(R (R (R Z5087 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨Z1560,Z5712,Z1560,Z1560⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7164 u104 104),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3501⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5251,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1735,Z6098,Z1735,Z1735⟩,⟨(R Z2586 u52 52),(R Z7713 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3727⟩,⟨⟨(R u117 Z1056 117),(R (R Z5380 u26 26) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6713,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u116 Z2922 116) 120),(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4263 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,Z5424,Z1105,Z1105⟩,⟨Z1968,(R Z6801 u104 104),Z1968,Z1968⟩,(R u121 Z2961 121)⟩,⟨⟨Z296,(R (R Z4768 u26 26) u90 90),Z296,Z296⟩,⟨Z1372,Z5591,Z1372,Z1372⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6967 u108 108),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5137 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1595,Z5788,Z1595,Z1595⟩,⟨Z2429,(R Z7502 u28 28),Z2429,Z2429⟩,Z3589⟩,⟨⟨Z864,(R (R Z5319 u26 26) u90 90),Z864,Z864⟩,⟨Z1762,Z6374,Z1762,Z1762⟩,⟨Z2665,Z7769,Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4293 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5448,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),Z4839,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5646,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2262,Z7059,Z2262,Z2262⟩,Z3352⟩,⟨⟨Z644,(R Z5185 u84 84),Z644,Z644⟩,⟨Z1643,Z5974,Z1643,Z1643⟩,⟨Z2459,(R Z7578 u28 28),Z2459,Z2459⟩,Z3633⟩,⟨⟨Z919,(R (R Z5340 u26 26) u90 90),Z919,Z919⟩,⟨Z1818,(R Z6454 u28 28),Z1818,Z1818⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3837⟩⟩,⟨⟨⟨Z141,Z4399,Z141,Z141⟩,⟨Z1182,Z5493,Z1182,Z1182⟩,⟨(R Z2056 u56 56),Z6887,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z366 71),(R Z5072 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1490,Z5685,Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z7094,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z720 7),Z5220,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z6050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7614 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨Z982,(R (R Z5362 u26 26) u90 90),Z982,Z982⟩,⟨(R u116 Z1854 116),(R Z6586 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 (R u117 Z2853 117) 120),Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4560,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5525,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6921,Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨Z481,(R Z5095 u84 84),Z481,Z481⟩,⟨Z1572,Z5730,Z1572,Z1572⟩,⟨(R u126 Z2377 126),Z7309,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3512⟩,⟨⟨(R u16 Z783 16),Z5266,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1740,(R Z6130 u28 28),Z1740,Z1740⟩,⟨(R Z2611 u118 118),(R Z7733 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3737⟩,⟨⟨Z1076,(R (R Z5392 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z6720,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2940 57),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4271 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5430,Z1114,Z1114⟩,⟨(R Z1975 u118 118),Z6810,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z314 7),(R (R Z4787 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u75 Z1379 75),Z5597,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6992 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z561,(R Z5142 u84 84),Z561,Z561⟩,⟨Z1601,Z5823,Z1601,Z1601⟩,⟨(R u107 Z2433 107),(R Z7522 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3596⟩,⟨⟨Z877,(R (R Z5325 u26 26) u90 90),Z877,Z877⟩,⟨Z1768,Z6390,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7778 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4307 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1148 7),Z5454,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z6851 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z335 7),Z4849,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1459,Z5656,Z1459,Z1459⟩,⟨Z2295,(R Z7064 u108 108),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R Z650 u78 78),(R (R Z5196 u26 26) u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1655 u80 80),Z5994,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2475 u64 64),(R Z7590 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3645⟩,⟨⟨Z935,(R (R Z5345 u26 26) u90 90),Z935,Z935⟩,⟨Z1823,Z6510,Z1823,Z1823⟩,(R u62 Z2789 62),Z3858⟩⟩,⟨⟨⟨Z162,Z4444,Z162,Z162⟩,⟨(R Z1205 u56 56),Z5509,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2093 57),(R Z6891 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),Z5691,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),(R Z7128 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3469⟩,⟨⟨(R u71 Z746 71),Z5233,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z6062 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7669 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5367 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1873,(R Z6634 u104 104),Z1873,Z1873⟩,(R u120 Z2859 120),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4624,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),Z5534,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6925,Z2151,Z2151⟩,Z3254⟩,⟨⟨(R Z490 u90 90),(R Z5103 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1581,Z5736,Z1581,Z1581⟩,⟨(R u126 Z2388 126),Z7332,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3528⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z6146,Z1749,Z1749⟩,⟨(R Z2635 u52 52),(R Z7740 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3753⟩,⟨⟨Z1082,(R (R Z5398 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1928,Z6734,Z1928,Z1928⟩,(R u57 Z2944 57),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4227,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1097 u30 30),(R (R Z5407 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1945,Z6766,Z1945,Z1945⟩,(R u121 Z2949 121)⟩,⟨⟨Z270,Z4651,Z270,Z270⟩,⟨(R Z1363 u28 28),Z5565,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2180,Z6946,Z2180,Z2180⟩,(R Z3260 u125 125)⟩,⟨⟨(R u75 Z525 75),(R Z5120 u84 84),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1586,Z5746,Z1586,Z1586⟩,⟨Z2409,(R Z7372 u104 104),Z2409,Z2409⟩,Z3547⟩,⟨⟨(R u65 Z847 65),Z5302,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z6238,Z1755,Z1755⟩,⟨(R u116 Z2643 116),(R (R Z7749 u28 28) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4284 u26 26) u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1127 u118 118),Z5437,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),(R Z6829 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4793 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1426,Z5610,Z1426,Z1426⟩,⟨Z2255,(R Z7011 u104 104),Z2255,Z2255⟩,Z3326⟩,⟨⟨Z586,(R Z5156 u84 84),Z586,Z586⟩,⟨Z1606,Z5845,Z1606,Z1606⟩,⟨(R u107 Z2439 107),Z7539,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3613⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5330 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1792,Z6414,Z1792,Z1792⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7799 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4332,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),Z5471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,(R Z6864 u104 104),Z2035,Z2035⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z340 7),Z4867,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),Z5665,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z7086,Z2320,Z2320⟩,Z3384⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5202 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u1 Z1663 1),(R Z6014 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z7596 u28 28),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3661⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5352 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1833,(R Z6538 u28 28),Z1833,Z1833⟩,Z2842,Z3863⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4485,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u120 Z1217 120),Z5515,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2117 121),(R Z6896 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7154 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3495⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5247,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1726,(R Z6082 u104 104),Z1726,Z1726⟩,⟨(R Z2582 u52 52),(R Z7694 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3713⟩,⟨⟨Z1051,(R (R Z5375 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1899,(R Z6686 u104 104),Z1899,Z1899⟩,(R u117 Z2865 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4256 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),Z5419,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1955,(R Z6796 u28 28),Z1955,Z1955⟩,(R u121 Z2955 121)⟩,⟨⟨Z292,(R (R (R Z4752 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨Z1368,Z5586,Z1368,Z1368⟩,⟨Z2187,Z6958,Z2187,Z2187⟩,(R u126 Z3293 126)⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z5130 u84 84),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨Z1591,Z5773,Z1591,Z1591⟩,⟨(R Z2426 u43 43),(R Z7491 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3575⟩,⟨⟨(R u65 Z854 65),(R (R Z5315 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,(R Z6362 u28 28),Z1759,Z1759⟩,⟨(R u116 Z2648 116),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4289 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5444,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R Z6839 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z325 71),Z4801,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5636,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2259,Z7055,Z2259,Z2259⟩,Z3339⟩,⟨⟨Z625,(R Z5173 u84 84),Z625,Z625⟩,⟨Z1634,Z5954,Z1634,Z1634⟩,⟨Z2451,(R Z7548 u108 108),Z2451,Z2451⟩,Z3619⟩,⟨⟨(R Z915 u90 90),(R (R Z5335 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1805 107),(R Z6434 u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2761 117),(R (R Z7845 u104 104) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),Z5488,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),(R Z6878 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,Z5680,Z1484,Z1484⟩,⟨Z2330,(R Z7090 u104 104),Z2330,Z2330⟩,Z3390⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5208,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1692 65),Z6038,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),(R Z7607 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨Z971,(R (R Z5357 u26 26) u90 90),Z971,Z971⟩,⟨(R Z1844 u52 52),(R (R Z6554 u28 28) u108 108),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R Z2850 u56 56),Z3873⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4511,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R u120 Z1228 120),Z5521,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6918,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3211⟩,⟨⟨(R u14 Z453 14),(R Z5088 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1563,Z5715,Z1563,Z1563⟩,⟨(R u62 Z2365 62),(R Z7167 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3505⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5252,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1737,Z6106,Z1737,Z1737⟩,⟨(R u116 Z2589 116),(R Z7714 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3729⟩,⟨⟨(R u117 Z1058 117),(R (R Z5381 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6715,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4264 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,Z5425,Z1108,Z1108⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6802 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z297 u78 78),(R (R Z4784 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u75 Z1373 75),Z5592,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6972 u28 28),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z546,(R Z5138 u84 84),Z546,Z546⟩,⟨Z1597,Z5817,Z1597,Z1597⟩,⟨Z2430,(R Z7512 u28 28),Z2430,Z2430⟩,Z3591⟩,⟨⟨Z865,(R (R Z5320 u26 26) u90 90),Z865,Z865⟩,⟨Z1763,Z6378,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7771 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4295 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z5449,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z332 71),Z4842,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1445 u84 84),Z5652,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2264 u43 43),Z7060,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3353⟩,⟨⟨(R Z646 u78 78),(R (R Z5193 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1650,Z5978,Z1650,Z1650⟩,⟨(R u16 Z2461 16),(R Z7584 u108 108),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3635⟩,⟨⟨Z922,(R (R Z5341 u26 26) u90 90),Z922,Z922⟩,⟨Z1819,(R Z6494 u28 28),Z1819,Z1819⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3839⟩⟩,⟨⟨⟨Z158,Z4420,Z158,Z158⟩,⟨Z1187,Z5498,Z1187,Z1187⟩,⟨Z2083,Z6888,Z2083,Z2083⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1495 u125 125),Z5686,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z7096,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z725 7),Z5221,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z6051,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7623 u104 104) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5363 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),Z6590,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u117 Z2854 117) 120),Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z5526,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,(R Z6922 u28 28),Z2140,Z2140⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5097 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1574,Z5731,Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z7310 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3515⟩,⟨⟨Z811,Z5267,Z811,Z811⟩,⟨Z1743,Z6134,Z1743,Z1743⟩,⟨Z2613,(R Z7734 u28 28),Z2613,Z2613⟩,Z3739⟩,⟨⟨Z1077,(R (R Z5395 u26 26) u90 90),Z1077,Z1077⟩,⟨Z1919,Z6724,Z1919,Z1919⟩,(R u57 Z2941 57),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4272 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5431,Z1116,Z1116⟩,⟨(R (R Z1976 u104 104) u118 118),Z6811,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z4788 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u75 Z1381 75),Z5598,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z6993 u28 28),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,Z3318⟩,⟨⟨(R u16 Z564 16),(R Z5146 u84 84),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1602,Z5826,Z1602,Z1602⟩,⟨(R u107 Z2434 107),(R Z7524 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3609⟩,⟨⟨(R Z885 u26 26),(R (R Z5326 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1787 u43 43),Z6398,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2700 116),(R (R Z7787 u104 104) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4308 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1149 7),Z5456,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R Z6852 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4852,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1461,Z5657,Z1461,Z1461⟩,⟨Z2310,Z7067,Z2310,Z2310⟩,Z3372⟩,⟨⟨Z651,(R (R Z5197 u26 26) u90 90),Z651,Z651⟩,⟨(R Z1656 u80 80),Z5998,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7591 u28 28),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3647⟩,⟨⟨Z938,(R (R Z5346 u26 26) u90 90),Z938,Z938⟩,⟨Z1825,(R Z6514 u104 104),Z1825,Z1825⟩,(R u62 Z2790 62),Z3859⟩⟩,⟨⟨⟨Z163,Z4452,Z163,Z163⟩,⟨(R Z1206 u56 56),Z5510,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2100 57),Z6892,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1530 126),Z5692,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2348,(R (R Z7133 u28 28) u108 108),Z2348,Z2348⟩,Z3471⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5234,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1706,(R Z6063 u28 28),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7688 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨Z1023,(R (R Z5368 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1893,(R Z6638 u108 108),Z1893,Z1893⟩,(R u120 Z2860 120),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4627,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1280 121),Z5541,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2157,Z6926,Z2157,Z2157⟩,Z3255⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5105 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1582,Z5737,Z1582,Z1582⟩,⟨(R u126 Z2391 126),(R Z7333 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R u1 Z828 1),Z5291,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1750,(R Z6150 u104 104),Z1750,Z1750⟩,⟨(R Z2637 u52 52),(R Z7741 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3754⟩,⟨⟨Z1088,(R (R Z5401 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,(R u57 Z2945 57),(R Z4187 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31613 ok31613)
