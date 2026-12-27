import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s39016 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123154362793995) (lf 909835988191723568) (lf 90117)) (node (lf 819750800901554310) (lf 8265006130714777223212) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 1103463281693196296) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651))) (node (node (lf 684626317392527492) (lf 15301959780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (node (lf 1843401) (lf 1103473178103300116) (lf 1843401) (lf 1843401)) (node (lf 1810621) (lf 891787497708175368) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1144014369366818870) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 134701180764196) (lf 17114603743) (lf 17114603743)) (node (lf 3326241) (lf 7305586274501646270484) (lf 3326241) (lf 3326241))) (node (node (lf 761877) (lf 9150620972045170425880) (lf 761877) (lf 761877)) (node (lf 112713432342661) (lf 8412634141893413404744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 16443326648) (lf 1892581) (lf 1892581)) (node (lf 3162463) (lf 7305793441184017317910) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 111063962533950) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 981879283881033772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 138001058430984) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 7305586267904576503816) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 1008906381418037302) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 139652204838996) (lf 11879686289) (lf 11879686289)) (node (lf 12765696389844770185298) (lf 1103503964429336596) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 17249067201) (lf 5534689831825006821388) (lf 17249067201) (lf 17249067201))) (node (node (lf 116558434312324) (lf 10200875032) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956087) (lf 8265060181606887161914) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 134702523793446) (lf 15101321437) (lf 15101321437)) (node (lf 3522861) (lf 6493992585651732906004) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355992207901063921706) (lf 134706147213374) (lf 13355992207901063921706) (lf 13355992207901063921706)) (node (lf 3408231) (lf 891813891624452122) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 126456051843126) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 666609718919331852) (lf 14698569875) (lf 14698569875)) (node (lf 2023607) (lf 738665109840494600) (lf 2023607) (lf 2023607))) (node (node (lf 1695889) (lf 981890281211904064) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 15435907174) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 1103489670912180246) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 675616915288408076) (lf 3383707) (lf 3383707))) (node (node (lf 1677910037) (lf 119856968712216) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620096901296) (lf 9371981919621785370682) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13134568224772871192612) (lf 1130500274902138922) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309887) (lf 891813891221798932) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 1117004865827602472) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 9371927886321861476428) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 138001997496390) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 891802890870964260) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1105927) (lf 12214951990) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023647) (lf 1130511268005314572) (lf 2023647) (lf 2023647)) (node (lf 1007725) (lf 909820592344350728) (lf 1007725) (lf 1007725))) (node (node (lf 3288473609) (lf 1026932871938015243) (lf 3288473609) (lf 3288473609)) (node (lf 1107986125593821334) (lf 8486367065097252634678) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 138001058578458) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 3959644179) (lf 8412580072309605793816) (lf 3959644179) (lf 3959644179)) (node (lf 55530505150531) (lf 954868681233039424) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400238163494748198) (lf 138000520953904) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490125) (lf 828752501456273430) (lf 3490125) (lf 3490125))) (node (node (lf 1026915284114751620) (lf 119858310889516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285601103884) (lf 9150593986731289870426) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105521) (lf 5460866824533992112136) (lf 2105521) (lf 2105521)) (node (lf 3473789) (lf 7305793449980110340134) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 155659) (lf 10200743943) (lf 13557497918) (lf 155659)) (node (lf 8486322024707295297670) (lf 900814490588217388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1130485978969063432) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403))) (node (node (lf 900803498022609030) (lf 1106026) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 123158993305676) (lf 16040452267) (lf 16040452267)) (node (lf 1646745) (lf 134702523645972) (lf 1646745) (lf 1646745)) (node (lf 14093884496544902529118) (lf 882780299124572168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013723795) (lf 1144037459715145824) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070927) (lf 1130512369127571492) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943))) (node (node (lf 253979) (lf 918828887084204072) (lf 253979) (lf 253979)) (node (lf 125907840311429) (lf 9371864833728054919240) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999689) (lf 134705074077790) (lf 16711999689) (lf 16711999689)) (node (lf 3342687) (lf 891795194960723990) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335435) (lf 1138728) (lf 999906875724660804) (lf 1335435)) (node (lf 102815948431523) (lf 1026915280154820652) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632368042000) (lf 1103490769484300296) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 8781325793804024987656) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 1144014370239397942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 14630600794) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350219) (lf 1130488178931875862) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105537) (lf 6272559594774731063308) (lf 2105537) (lf 2105537))) (node (node (lf 10256632915856673923078) (lf 94568200896536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608588390430) (lf 8412670162993851039802) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 738671708118220820) (lf 3309873) (lf 3309873))) (node (node (lf 532497) (lf 16643981352) (lf 532497) (lf 532497)) (node (lf 15503843527) (lf 9371981927318366765128) (lf 15503843527) (lf 15503843527)) (node (lf 7315742797) (lf 134703731998788) (lf 7315742797) (lf 7315742797)) (node (lf 3441003) (lf 909835986715328538) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 819749699509993516) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 105565599039546) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 1103466580496564236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 206716307161204) (lf 8191093033839028895752) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302663) (lf 105562445267008) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 17046683754) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761947) (lf 134700241387542) (lf 761947) (lf 761947)) (node (lf 3260681) (lf 6493947545257412608012) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 10201415704) (lf 84122774184073) (lf 84122774184073)) (node (lf 6644359235) (lf 8043681241621995257920) (lf 6644359235) (lf 6644359235)) (node (lf 15369789637) (lf 1130511270018580522) (lf 15369789637) (lf 15369789637)) (node (lf 3547567) (lf 909834886801031188) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1144034160575987752) (lf 12013887651) (lf 12013887651)) (node (lf 1646729) (lf 9371954907919625748556) (lf 1646729) (lf 1646729)) (node (lf 13503516619794991923246) (lf 1130534361642156102) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 891802891542118436) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 125357211287616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023575) (lf 138002266423308) (lf 2023575) (lf 2023575)) (node (lf 2056429) (lf 7305703361494888349704) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 1008922874092453972) (lf 5436219409) (lf 5436219409)) (node (lf 105565532897432) (lf 7822320307239519846454) (lf 105565532897432) (lf 105565532897432)) (node (lf 69825498701903) (lf 138002266538010) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 828755799320117260) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 8265042148516679974936) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042054213) (lf 1008911876761583680) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 134703731834928) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 7305658333195195957270) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 11543593004) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 9371981940512506298464) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 6124949611188743929864) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 891803991053746214) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 900803497418096664) (lf 107764488208452) (lf 548883)) (node (lf 26940786647049) (lf 8265060173910305767468) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1130493675550572552) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 8781316786604770230280) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 16643981323) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 136353133035596) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 1103489670777962516) (lf 15101239449) (lf 15101239449)) (node (lf 9445881521099734106334) (lf 8191246156226359771144) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7748434236364146507923) (lf 1144039658134208523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224218816401005428890) (lf 9150449853951027707962) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612319) (lf 137999715794980) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 693635710636474388) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 1116987273641295912) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 8486457146985404858440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040009) (lf 134703328297022) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 6493992588950267789338) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 109955994943499) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 1144008871808679980) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1745107) (lf 134699301863432) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 828747002958528520) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 981886982677020730) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 1130494776001740822) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 10268893331) (lf 8412490000317058220056) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028272) (lf 981886980462428218) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 134703731752998) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 747678907372978196) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207314849808) (lf 981886979388424232) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 138001863278660) (lf 7315497005) (lf 7315497005)) (node (lf 3244399) (lf 747687703466000420) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221568645) (lf 918828891312324652) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 119859250413626) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916693) (lf 1103473177566429196) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 7231871349203642138632) (lf 2056315) (lf 2056315))) (node (node (lf 1695903) (lf 954873081225707592) (lf 1695903) (lf 1695903)) (node (lf 135802102669479) (lf 8043618185729653817398) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1130534358420930582) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 10268893321) (lf 7084369463003828371480) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 8265060184905422045248) (lf 15235326147) (lf 15235326147)) (node (lf 15369543845) (lf 134701583564842) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 8191246162823429537812) (lf 3211591) (lf 3211591))) (node (node (lf 55528088969251) (lf 136347495776296) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043708269824413548682) (lf 9371981929517390020684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 134706147967086) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 792724799251415078) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 139650862661696) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 1103512759985618956) (lf 16577716423) (lf 16577716423)) (node (lf 2105581) (lf 101164197068808) (lf 2105581) (lf 2105581))) (node (node (lf 96766755176584) (lf 1144030862913814612) (lf 96766755176584) (lf 96766755176584)) (node (lf 1116998273120780440) (lf 9371846809433940754486) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 1103473179177041956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 111063023583244) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 8486421091800106762264) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115943860034904068) (lf 9371972915721065496640) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16577781927) (lf 1103503966308384816) (lf 16577781927) (lf 16577781927)) (node (lf 3473749) (lf 792716003158392854) (lf 3473749) (lf 3473749))) (node (node (lf 56628003266595) (lf 8412535047308448284716) (lf 56628003266595) (lf 56628003266595)) (node (lf 1062970472097464516) (lf 1144050653250650218) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059)) (node (lf 3539327) (lf 891806190077001770) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 1008889888475185176) (lf 13557497936) (lf 1138821)) (node (lf 1333091880732491784) (lf 9371864818334892130348) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535523156041) (lf 1130496974085505032) (lf 44535523156041) (lf 44535523156041)) (node (lf 958565) (lf 6493929528659879837704) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 864791188308672523) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 125358553464916) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117015867118911640) (lf 134703731605524) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1148555360443678942) (lf 1071967771116290056) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 954846693886673028) (lf 1144040757645852683) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 8043681238323460374586) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130534359360454692) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 693635711844433940) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 13422362664) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 981894677043822664) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 16845979710) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 6494019610548032061466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 116553870016523) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794259) (lf 1103512759717183496) (lf 1794259) (lf 1794259)) (node (lf 2089207) (lf 693629114774667272) (lf 2089207) (lf 2089207))) (node (node (lf 1187979) (lf 1116994971498381370) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 134702523662358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 105563317338136) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620096901296) (lf 1008908578226700346) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1035953273856082082) (lf 1103503965637296166) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522875) (lf 7305703368091958116372) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 1130534361507938372) (lf 15906676941) (lf 15906676941)) (node (lf 3342703) (lf 101166076117028) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 12483117114) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827027) (lf 1130500272888872972) (lf 1827027) (lf 1827027)) (node (lf 1007675) (lf 8191102041038283653128) (lf 1007675) (lf 1007675))) (node (node (lf 1140957193) (lf 1144024265575612488) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685277862) (lf 9150422830154240180278) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14832853205) (lf 765696606900404250) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 7231862344203410636812) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 7379535382582227583000) (lf 12416393365) (lf 12416393365)) (node (lf 14161633475) (lf 8043735284817523802176) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 1130534359763107882) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 999880487445594132) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565667) (lf 105564659515436) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982089117834) (lf 9150611997831264501844) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958125) (lf 134706147213392) (lf 1958125) (lf 1958125)) (node (lf 3375485) (lf 111063023796262) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 123158724870216) (lf 7449468971) (lf 7449468971)) (node (lf 1843413) (lf 1103466581033435156) (lf 1843413) (lf 1843413)) (node (lf 2007261) (lf 101164197216264) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 119856096428122) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 9371954895824997842998) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 1103478676735262756) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 891789697402585100) (lf 3522845) (lf 3522845))) (node (node (lf 221205) (lf 8412724187497681911832) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 9372062987713613070400) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 16845832254) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 101165136740374) (lf 3440987) (lf 3440987))) (node (node (lf 88859811120682653817520134) (lf 8264979109117012951084) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 16845979765) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 5534689829625983565832) (lf 2007267) (lf 2007267)) (node (lf 105562176487435) (lf 891809487940730928) (lf 105562176487435) (lf 105562176487435)))))) (node (node (node (node (node (lf 155653) (lf 126452897726475) (lf 891809488611885104) (lf 155653)) (node (lf 1035923583015338118) (lf 864785693569187884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 666607519896076296) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635))) (node (node (lf 7379382255801213173892) (lf 15435874315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 139651399532616) (lf 11879702695) (lf 11879702695)) (node (lf 2040033) (lf 1130494775867523092) (lf 2040033) (lf 2040033)) (node (lf 9445858999802391134396) (lf 74772159905800) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013707411) (lf 123152416636939) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 9372062982216054931510) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321375) (lf 137999715647524) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 909809598033215508) (lf 3195173) (lf 3195173))) (node (node (lf 761869) (lf 1143997876692402200) (lf 761869) (lf 761869)) (node (lf 125908377215173) (lf 8486421118188385828936) (lf 125908377215173) (lf 125908377215173)) (node (lf 16711999717) (lf 16845979832) (lf 16711999717) (lf 16711999717)) (node (lf 3244383) (lf 909834886935248918) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335431) (lf 1143997877296545816) (lf 108857020432446) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8412724198492798189612) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 134699301715976) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 909809597227909128) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 1026920777309929483) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 123159932829786) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825608357357961242) (lf 1130525562193559572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 5682263784414951669772) (lf 2105593) (lf 2105593))) (node (node (lf 1237015) (lf 819738698689347608) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 918836585679126586) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821471) (lf 138001058676774) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 828752501322055700) (lf 3178801) (lf 3178801))) (node (node (lf 122056462254230) (lf 15301640232) (lf 122056462254230) (lf 122056462254230)) (node (lf 12027736546106405347334) (lf 1026930673317609544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13355992209000575549482) (lf 138004682096702) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457383) (lf 111063023697946) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630618117) (lf 9329000488) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 1130484879725854732) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 1008911878976176192) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 136354877866086) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321755) (lf 1103490770423824406) (lf 6510321755) (lf 6510321755)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1144016568390074426) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 134702523826218) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 101165002522644) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 1117009263874179112) (lf 11476983971) (lf 11476983971)) (node (lf 1646789) (lf 8412724216084984234060) (lf 1646789) (lf 1646789)) (node (lf 61030076833871) (lf 1103503967784779846) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473779) (lf 7305793448880598712356) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 12482723851) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1826967) (lf 1103490769752735756) (lf 1826967) (lf 1826967)) (node (lf 893021) (lf 765686708812726280) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 112159515033676) (lf 5435957257) (lf 5435957257)) (node (lf 106115288719513) (lf 864791191127326774) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008927827197329612) (lf 137999044558874) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3162391) (lf 7305658327697637818380) (lf 3162391) (lf 3162391))) (node (node (lf 6107127827) (lf 864774698452910104) (lf 6107127827) (lf 6107127827)) (node (lf 55531042021443) (lf 9371900858127027437632) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911075) (lf 1103489672657010736) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 7305649325995941199894) (lf 3178833) (lf 3178833))) (node (node (lf 125355399856260) (lf 123156845821996) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939109294114897932) (lf 9371954915616207143002) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140753462198448) (lf 5534653800828964536328) (lf 140753462198448) (lf 140753462198448)) (node (lf 3506557) (lf 909834888008990758) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286731) (lf 10201653272) (lf 12348686398) (lf 286731)) (node (lf 26940786663461) (lf 9150485875051465343020) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 1103466580228128776) (lf 13893198023) (lf 13893198023)) (node (lf 2056371) (lf 909808497716264968) (lf 2056371) (lf 2056371))) (node (node (lf 106507) (lf 868363) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 125358016593996) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 138001058529300) (lf 2039961) (lf 2039961)) (node (lf 14093884496544902529086) (lf 8191237149027105013768) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 1144037459110920203) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450858) (lf 8412580091001303466042) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17114587355) (lf 134703731736612) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 6125012668180596998164) (lf 3260711) (lf 3260711))) (node (node (lf 253975) (lf 981879282806915112) (lf 253975) (lf 253975)) (node (lf 125908377182341) (lf 8043735289215570313288) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 138003608961118) (lf 2040037) (lf 2040037)) (node (lf 3408225) (lf 111060741390358) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 100059182333963) (lf 8781650085962545086532) (lf 1597579)) (node (lf 6862972516324592599178) (lf 9150611975841031946284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 6051225685288554807304) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891648401546) (lf 864793387331960843) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840803) (lf 136354072559706) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 1103472078725873686) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248821441) (lf 6493920523659648335884) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256632915856606773254) (lf 7084324427007554584600) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251522628260181950494) (lf 8265123232001670463546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 1130511269750145062) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 6494001592850987663380) (lf 3359031) (lf 3359031))) (node (node (lf 794641) (lf 17046683688) (lf 794641) (lf 794641)) (node (lf 8486430125394151096454) (lf 1117002666804592712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 107759991914564) (lf 7315742765) (lf 7315742765)) (node (lf 3457387) (lf 891797393983979546) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 837764098019508268) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 109963645616186) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726246480931749908) (lf 1130488178260787212) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 25233924212) (lf 6272640657369000624136) (lf 25233924212) (lf 25233924212))) (node (node (lf 1433735) (lf 1144019866924613643) (lf 1433735) (lf 1433735)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 137998776270870) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 828747003226963980) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 136349643374616) (lf 101715094462613) (lf 101715094462613)) (node (lf 13356277955) (lf 8412616123096857378880) (lf 13356277955) (lf 13356277955)) (node (lf 15369789605) (lf 1103490771766001706) (lf 15369789605) (lf 15369789605)) (node (lf 3178821) (lf 882786896194338836) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 1117015860944044072) (lf 15235113123) (lf 15235113123)) (node (lf 113813212455107) (lf 1026932872340865100) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538181550126) (lf 16443326544) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424633) (lf 828755801064947750) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 12885426187) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (node (lf 14967005383) (lf 134699570298892) (lf 14967005383) (lf 14967005383)) (node (lf 2056413) (lf 792708306576998408) (lf 2056413) (lf 2056413))) (node (node (lf 9731940489) (lf 1026937269984591883) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 8265042165009354391606) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 137999044706330) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 909820592612786188) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 9371846792941266337816) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042086981) (lf 9150593972437638709312) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 138002266718256) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 747680006884605974) (lf 3375445) (lf 3375445))) (node (node (lf 30239321546787) (lf 136350985551916) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849485) (lf 9372063005305799114848) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007715) (lf 6272523563778688778248) (lf 1007715) (lf 1007715)) (node (lf 3408255) (lf 8191246172719034187814) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548899) (lf 918817895927611416) (lf 111063963467846) (lf 548899)) (node (lf 1333091880732508196) (lf 8412634126500250615852) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 1103473177297993736) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056518695862450) (lf 5682272789415183171592) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 16644137080) (lf 1269899) (lf 1269899)) (node (lf 91880723694654925561987088) (lf 139651667968076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295834777) (lf 1130511268542185492) (lf 14295834777) (lf 14295834777)) (node (lf 1153061709118619886) (lf 8781541966586139164680) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1220629) (lf 126452897759334) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 9371810782835944980538) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17114587343) (lf 1103503965503078436) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 7231817312605183361044) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 12214255656) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136354878750920) (lf 138001863180350) (lf 136354878750920) (lf 136354878750920)) (node (lf 3375461) (lf 6272640667264605274138) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 105565330604086) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698586323) (lf 137997836746760) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 693629113566707720) (lf 2040055) (lf 2040055))) (node (node (lf 385055) (lf 1026922976333217803) (lf 385055) (lf 385055)) (node (lf 12550824099) (lf 15033253984) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 1103475377260806166) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 10671562903) (lf 9150359763266782461976) (lf 10671562903) (lf 10671562903)) (node (lf 106115557171377) (lf 9150566947541339553850) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789603) (lf 138002266636326) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 6494019607249497178132) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 102261695397928) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 954875278302806092) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 1103503967650562116) (lf 1941733) (lf 1941733)) (node (lf 3260783) (lf 828759099465662500) (lf 3260783) (lf 3260783)))) (node (node (node (lf 10000375941) (lf 981879286095626284) (lf 10000375941) (lf 10000375941)) (node (lf 103915460059277) (lf 123157785346106) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832804037) (lf 1130494775330652172) (lf 14832804037) (lf 14832804037)) (node (lf 1040507) (lf 7305658325498614562824) (lf 1040507) (lf 1040507))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 100617327796375) (lf 8412553067204515938358) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 1103472078994309146) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 909811796519632908) (lf 3244301) (lf 3244301))) (node (node (lf 12416393367) (lf 7379517368183718068248) (lf 12416393367) (lf 12416393367)) (node (lf 13624729795) (lf 8486421113790339317824) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 138000118448170) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227975) (lf 8781541973183208931348) (lf 3227975) (lf 3227975))) (node (node (lf 55528357437477) (lf 1144050653250650152) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1144026463994724428) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718415) (lf 138004682850414) (lf 17114718415) (lf 17114718415)) (node (lf 3539321) (lf 101166210334758) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 112163608428616) (lf 7449485359) (lf 7449485359)) (node (lf 14966907031) (lf 1130534357749841932) (lf 14966907031) (lf 14966907031)) (node (lf 2105565) (lf 882806691161735176) (lf 2105565) (lf 2105565))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 9150503894947532996662) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658228184424664121374) (lf 1130494776941264932) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293467) (lf 101164465651724) (lf 3293467) (lf 3293467))) (node (node (lf 981886983952621706) (lf 918817893981454360) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 112713432342723) (lf 9371981922920320254016) (lf 112713432342723) (lf 112713432342723)) (node (lf 15503777959) (lf 1130525564072607792) (lf 15503777959) (lf 15503777959)) (node (lf 3490133) (lf 101165136592918) (lf 3490133) (lf 3490133))) (node (node (lf 56628540203047) (lf 819749697295401004) (lf 56628540203047) (lf 56628540203047)) (node (lf 990904631520952460) (lf 137999045009434) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 679987) (lf 7305541231908302716936) (lf 679987) (lf 679987)) (node (lf 83571943604235) (lf 111062083567658) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1204357) (lf 1026904286984699928) (lf 130854232637520) (lf 1204357)) (node (lf 1400875) (lf 8265096202707324796972) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1103478674856214536) (lf 53331750412361) (lf 53331750412361)) (node (lf 958549) (lf 828744803935240200) (lf 958549) (lf 958549))) (node (node (lf 5167751181) (lf 864791193341919286) (lf 5167751181) (lf 5167751181)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 138002266488852) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 999873890375827464) (lf 17249067257) (lf 17249067257))) (node (node (lf 116558434312338) (lf 136348770959466) (lf 116558434312338) (lf 116558434312338)) (node (lf 105565801365676) (lf 8265042167208377647162) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510338129) (lf 1130496976098770982) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 8191048004439824875540) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 13690830888) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 9150566955237920948296) (lf 56629748359235) (lf 56629748359235)) (node (lf 13355992209000642732130) (lf 16442327102) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3506533) (lf 828755800259641370) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 119856096297000) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 119858981978166) (lf 59926672416811) (lf 59926672416811)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 8781343808202534502408) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187975) (lf 1144016569262653498) (lf 1187975) (lf 1187975)) (node (lf 34638307680295) (lf 15301689444) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 138001058545686) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 109961363914776) (lf 12282224791) (lf 12282224791)) (node (lf 140750441906360) (lf 9371954898024021098554) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069)) (node (lf 3162431) (lf 792714903646765076) (lf 3162431) (lf 3162431))) (node (node (lf 11208532131) (lf 1117002666804314152) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 8412697194487219961932) (lf 13490512069) (lf 13490512069)) (node (lf 15906676909) (lf 134703732015174) (lf 15906676909) (lf 15906676909)) (node (lf 3482023) (lf 882806693040783396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 136351925076026) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728711) (lf 134702523580428) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 8781397851398063046664) (lf 2089211) (lf 2089211))) (node (node (lf 3288473613) (lf 954875280517398604) (lf 3288473613) (lf 3288473613)) (node (lf 1107986675685277846) (lf 9371783759039157452854) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832853197) (lf 1130496975293464602) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 7305649320498383061004) (lf 3244303) (lf 3244303))) (node (node (lf 12416393353) (lf 837753100688637976) (lf 12416393353) (lf 12416393353)) (node (lf 15235375299) (lf 8265096213702441074752) (lf 15235375299) (lf 15235375299)) (node (lf 65427854647335) (lf 134702523875376) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490121) (lf 1071938082557263892) (lf 3490121) (lf 3490121))) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 9371972926716181774420) (lf 1679437) (lf 1679437)) (node (lf 2105583) (lf 138004682096720) (lf 2105583) (lf 2105583)) (node (lf 3391869) (lf 101166210482214) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760533807327459983364) (lf 15033524320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 125357748158536) (lf 4228243495) (lf 4228243495)) (node (lf 1745097) (lf 1130488178797658132) (lf 1745097) (lf 1745097)) (node (lf 2007229) (lf 999900281473581064) (lf 2007229) (lf 2007229))) (node (node (lf 3422773267) (lf 1144034161180262490) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 1026920777712959542) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862875) (lf 1130500274499485732) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785))) (node (node (lf 221197) (lf 1008889886529028120) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 7822338331533634011208) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 134703329247300) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 999900282413105174) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120685952419553286) (lf 837764095804915756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097415308) (lf 1103458883646619656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007251) (lf 5682263782215928414216) (lf 2007251) (lf 2007251)) (node (lf 112159246352395) (lf 7305793455477668479024) (lf 112159246352395) (lf 112159246352395)))))) (node (node (node (node (node (lf 286725) (lf 83571943735320) (lf 111062486220848) (lf 286725)) (node (lf 1035927981061849222) (lf 7527172396562072010796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 1130484879457419272) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 666607515802435592) (lf 2023603) (lf 2023603))) (node (node (lf 900799099506311300) (lf 15436177510) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 116561923440716) (lf 16040468655) (lf 16040468655)) (node (lf 1843353) (lf 1103475377126588436) (lf 1843353) (lf 1843353)) (node (lf 2089087) (lf 999873890375680008) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 123154631311456) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 7379562422871689527354) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862863) (lf 1103489671851704356) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162407) (lf 675621313334919188) (lf 3162407) (lf 3162407))) (node (node (lf 1279072873453092876) (lf 11543085096) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125908377247941) (lf 918844282260521032) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040039) (lf 16443179088) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 882787995705966614) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 94567328481320) (lf 1071978764487606334) (lf 1597575)) (node (lf 96218878664867) (lf 8486511174787770613804) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396644407632502292496) (lf 137997836599304) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 675614716265152520) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 1035927978913873974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 864788446912544912) (lf 125358956118106) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844770185242) (lf 1103512760522489876) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 17249018049) (lf 6051198665889813790732) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 864774695634141208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 9371864826031473524794) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668572) (lf 134701314981926) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 7231862348601457147924) (lf 3211569) (lf 3211569))) (node (node (lf 532505) (lf 15435874344) (lf 532505) (lf 532505)) (node (lf 12027736546106338197510) (lf 9150611991234194735176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 1103490773510832196) (lf 1941613) (lf 1941613)) (node (lf 3359083) (lf 7305793443383040573466) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 136348502523944) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 136351656640566) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 46734814781461) (lf 1103464381473275916) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161204) (lf 7305649318299359805448) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433739) (lf 1035933476472012864) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 139653412798566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 1130512368188047382) (lf 6241869909) (lf 6241869909)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 1677910025) (lf 125354526933016) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 9372062984415078187066) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 138001058709546) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 891794094777942036) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 1144030862041055272) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1008918473831350348) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 1130525565549002822) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 882795692287361060) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 12483387450) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 119859653066816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023623) (lf 1130512367516958732) (lf 2023623) (lf 2023623)) (node (lf 1711434936395595868) (lf 828759097586614280) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 401425) (lf 1144026464867303500) (lf 401425) (lf 401425)) (node (lf 136902151184567) (lf 9150449851752004452406) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1130511268944838682) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 909818393589497868) (lf 3211543) (lf 3211543))) (node (node (lf 6107389979) (lf 9150449835259330035736) (lf 6107389979) (lf 6107389979)) (node (lf 46734412161093) (lf 8265123235300205346880) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 1103490772168654896) (lf 15504007367) (lf 15504007367)) (node (lf 3244369) (lf 738672807629848598) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 1144034160576118874) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007735) (lf 5682227753418909384712) (lf 1007735) (lf 1007735)) (node (lf 3539325) (lf 882796791798988838) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 10201686040) (lf 891820490707484740) (lf 548875)) (node (lf 22542605918217) (lf 7822338316140471222316) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 666607517010395144) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 1138794) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 126457528238156) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 134700107022356) (lf 15101239497) (lf 15101239497)) (node (lf 14093884496544902398014) (lf 8781532959386884407304) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013756563) (lf 125351439925259) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450842) (lf 8486367067296275890234) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070879) (lf 138002266619940) (lf 14967070879) (lf 14967070879)) (node (lf 3309863) (lf 6272586620770541846548) (lf 3309863) (lf 3309863))) (node (node (lf 516127) (lf 1008900880973791272) (lf 516127) (lf 516127)) (node (lf 8412670172896167502018) (lf 8265096218100487585864) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876169) (lf 134706147819630) (lf 1876169) (lf 1876169)) (node (lf 3440993) (lf 999910178017755158) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 102263909990440) (lf 999907975236288582) (lf 1335443)) (node (lf 783720904639398026) (lf 9371972904725949218860) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 134703731507208) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 6125012661583527231496) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828891447050372) (lf 900822189384204346) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550856883) (lf 139652607492186) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 1130493676490096662) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 828743704692031500) (lf 3162371) (lf 3162371))) (node (node (lf 87421443301523) (lf 7527046284777389129752) (lf 87421443301523) (lf 87421443301523)) (node (lf 1581121) (lf 8412697184591615311930) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1103490771497566246) (lf 7181492323) (lf 7181492323)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183))) (node (node (lf 794689) (lf 981884780365135912) (lf 794689) (lf 794689)) (node (lf 1646665) (lf 8043735291414593568844) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 134703328395332) (lf 7315693645) (lf 7315693645)) (node (lf 3506539) (lf 828753601907441700) (lf 3506539) (lf 3506539)))) (node (node (node (lf 10000343173) (lf 864785695783780396) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308438262509764628) (lf 1103472078054785036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2040055) (lf 6494001586253917896712) (lf 2040055) (lf 2040055))) (node (node (lf 1695879) (lf 1144019867797536832) (lf 1695879) (lf 1695879)) (node (lf 101717107957911) (lf 7379535399074901999670) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 1130525562327777302) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 693631312589963276) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 139648178307096) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 9150485886046581620800) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130512369530224682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195205) (lf 909835986312675348) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 1117018059967332392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 9150611993433217990732) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718439) (lf 16845979728) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 12886040640) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 12885770304) (lf 3288719403) (lf 3288719403)) (node (lf 14967005335) (lf 137998105182220) (lf 14967005335) (lf 14967005335)) (node (lf 2056381) (lf 8191147077034557440008) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 1116998273120780440) (lf 8412616117599299239990) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825364451407) (lf 1130525562596212762) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7305703363693911605260) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 8265060162915189489688) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926090784102505085681668) (lf 9371954901322555981888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 134701986218032) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 909820593283874838) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 139649520484396) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 1117018059967381604) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007699) (lf 6493884492663606050824) (lf 1007699) (lf 1007699)) (node (lf 3441023) (lf 111061815132198) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846692946640920) (lf 108863999836230) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 918828889097732140) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 2007157) (lf 6051207670890045292552) (lf 2007157) (lf 2007157))) (node (node (lf 1400971) (lf 17046683659) (lf 1400971) (lf 1400971)) (node (lf 11215841098488869093392) (lf 119860995244116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711852185) (lf 1103490770289606676) (lf 16711852185) (lf 16711852185)) (node (lf 1153061709118619870) (lf 111059801866248) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 5704458261) (lf 1117019160485757030) (lf 5704458261) (lf 5704458261)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 17114587295) (lf 1130525563267301412) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 7305604288900155785236) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 12482723880) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 8265123239698251857992) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084331) (lf 134703462531134) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 828753601236353050) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 112159514787880) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1103503963624030216) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 7231817306008113594376) (lf 16712130743) (lf 16712130743))) (node (node (lf 647215) (lf 1026922978950807610) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1130496975025029142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 909808497984700428) (lf 3252619) (lf 3252619))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 141300197695665) (lf 9371927876426256826426) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 134701315129382) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 7305676346494193844244) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 1144016568389681192) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 9150539935839179931724) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 1130525565414785092) (lf 1941709) (lf 1941709)) (node (lf 3285391) (lf 7305703376888051138596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 1026915279751708683) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295802005) (lf 1130496974353940492) (lf 14295802005) (lf 14295802005)) (node (lf 1007723) (lf 909818393321062408) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574581133446) (lf 109960223342664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135801968320663) (lf 8486340043499488362550) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 1130493676758532122) (lf 761933) (lf 761933)) (node (lf 3326221) (lf 693631313797922828) (lf 3326221) (lf 3326221))) (node (node (lf 101715094446217) (lf 9371765728147973521432) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 918839884214009920) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 111060607172628) (lf 3260743) (lf 3260743))) (node (node (lf 10773096719422698307588) (lf 100067101294636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 981897982156300426) (lf 9150566961834990714964) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17114718383) (lf 134705073340496) (lf 17114718383) (lf 17114718383)) (node (lf 3187075) (lf 882806693175001126) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 14630469643) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (node (lf 16577716375) (lf 1103464382010146836) (lf 16577716375) (lf 16577716375)) (node (lf 2105533) (lf 891813890416492552) (lf 2105533) (lf 2105533))) (node (node (lf 1543675923) (lf 1026940568519524363) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 9371927874227233570870) (lf 1531963) (lf 1531963)) (node (lf 12913288357932668928030) (lf 1103475378200330276) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391773) (lf 7305793435686459179020) (lf 3391773) (lf 3391773))) (node (node (lf 981886983751221386) (lf 9150503878454858579992) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907571876035) (lf 1116998268758081600) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526599) (lf 1130534360165761072) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 882806692101259286) (lf 3359067) (lf 3359067))) (node (node (lf 88858040197222780681601030) (lf 7084387488397454164012) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 137999716098084) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 111830139851395718072385586) (lf 630578719991365640) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060024331) (lf 101166881423408) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 1335429) (lf 1035911486239457304) (lf 891820483057057854) (lf 1335429)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 1130500272620437512) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 675614715057192968) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460911) (lf 14227947604) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 134700107169812) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105599) (lf 1071931485487497224) (lf 2105599) (lf 2105599))) (node (node (lf 954846693886673028) (lf 139647305891946) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 8412616119798322495546) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321745) (lf 1103478676869480486) (lf 6510321745) (lf 6510321745)) (node (lf 3391789) (lf 6125057704176870785044) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 14227767336) (lf 10671579287) (lf 10671579287)) (node (lf 56630151028807) (lf 8486511190180933402696) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 16844980286) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539301) (lf 909820593552310298) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 123154362794024) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 666609718516678668) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 6125057697579801018376) (lf 2023655) (lf 2023655))) (node (node (lf 1302673) (lf 900825487650652224) (lf 1302673) (lf 1302673)) (node (lf 30239992635415) (lf 136354743648356) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 134700241240086) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))) (node (node (lf 6715326495144419672198) (lf 112160387203096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140750441906352) (lf 9371972912422530613306) (lf 140750441906352) (lf 140750441906352)) (node (lf 13134604257418382426180) (lf 1103512761730449446) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 101165002375188) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 1008918473160097832) (lf 11476967587) (lf 11476967587)) (node (lf 1646791) (lf 981896876067078220) (lf 1646791) (lf 1646791)) (node (lf 15906480301) (lf 138002266898502) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 891813892295540772) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 1144008872681259052) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 139650460008506) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728663) (lf 137998105034764) (lf 1728663) (lf 1728663)) (node (lf 2056411) (lf 7231889363602151653384) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 981896878281670732) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130500273828397082) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 738667310071709708) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 9371783742546483036184) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8338874188302428700867) (lf 8412670166292385923136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 138001058758704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440973) (lf 828747003898052630) (lf 3440973) (lf 3440973))) (node (node (lf 94569074278532) (lf 112161729380396) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 1103512765488545886) (lf 1958065) (lf 1958065)) (node (lf 3416479) (lf 999900283486847014) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 2040021) (lf 1103472078591655956) (lf 2040021) (lf 2040021)) (node (lf 1941725) (lf 1071957875511640072) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 1144034161448697946) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 9371972910223507357750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 134702523777060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 6493929535256949604372) (lf 3244321) (lf 3244321))) (node (node (lf 1812111373) (lf 9150593950447406153752) (lf 1812111373) (lf 1812111373)) (node (lf 117111747322053) (lf 8043699260418551283784) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 134703463465030) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490139) (lf 1071957876451164182) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952352403462) (lf 7527136367765052981292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219)) (node (lf 116557292929035) (lf 909834888680079408) (lf 116557292929035) (lf 116557292929035)))))) (node (node (node (node (node (lf 548869) (lf 83565568262155) (lf 108863999754302) (lf 548869)) (node (lf 1035927981531652230) (lf 8265042159511796252716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 7231790284410349322248) (lf 2056419) (lf 2056419))) (node (node (lf 900803497552822404) (lf 868359) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 2040009) (lf 1130496974890811412) (lf 2040009) (lf 2040009)) (node (lf 69826438225983) (lf 909834885995724808) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 8043645209526441345082) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862815) (lf 1103490771363348516) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211559) (lf 8191029990041315360788) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 837764092583575592) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 9150503904843137646664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892553) (lf 16845832272) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 909835986446893078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 1105960) (lf 999910181104762948) (lf 1204363)) (node (lf 102816082665643) (lf 1008900881645305900) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502259728) (lf 1103489669972656136) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 8191029983444245594120) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 100064887128118) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 126458467762266) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191374874) (lf 1130534358286712852) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105569) (lf 6124985642184786214924) (lf 2105569) (lf 2105569))) (node (node (lf 10256524826167014998022) (lf 1008889885857480728) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251527134608856825886) (lf 8265096210403906191418) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 137999849865254) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7305649324896429572116) (lf 3244337) (lf 3244337))) (node (node (lf 794649) (lf 868392) (lf 794649) (lf 794649)) (node (lf 13893181639) (lf 1035937872572366920) (lf 13893181639) (lf 13893181639)) (node (lf 7315742821) (lf 1130512371275055172) (lf 7315742821) (lf 7315742821)) (node (lf 3391851) (lf 882790194729222170) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 139650191573046) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262509879364) (lf 1130485979237498892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 206716307161204) (lf 738665111048454152) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 1035933476740448320) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 16643981418) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 138002266505238) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 1677893641) (lf 126454038577176) (lf 1677893641) (lf 1677893641)) (node (lf 5570617411) (lf 7822320312737077985344) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382180388) (lf 138000118300714) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522881) (lf 7305793440084505690132) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 119853881704488) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 9150593979034708475980) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 1103512763877933126) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 909835987386417188) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 12885426183) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1630359) (lf 134703731539980) (lf 1630359) (lf 1630359)) (node (lf 2105595) (lf 7231916385199915925512) (lf 2105595) (lf 2105595))) (node (node (lf 663569) (lf 981901276328181844) (lf 663569) (lf 663569)) (node (lf 136901614297241) (lf 7527172402059630149686) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 1130512368456482842) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 747674509326467084) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 9371810764144247308312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 8412724209487914467392) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 1130512369932877872) (lf 15504007335) (lf 15504007335)) (node (lf 3293521) (lf 828753600967917590) (lf 3293521) (lf 3293521))) (node (node (lf 125355869642884) (lf 126455380754476) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 9150621011627589025888) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 6051162634893771505672) (lf 974947) (lf 974947)) (node (lf 3359103) (lf 909835987520634918) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 864774700399067160) (lf 111063829250116) (lf 286739)) (node (lf 26940786663433) (lf 8043699245025388494892) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 1103472077786349576) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8191020976244990836744) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 35737416622121) (lf 13691076684) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950549) (lf 137998641905684) (lf 16711950549) (lf 16711950549)) (node (lf 140204310388959) (lf 909835985507368968) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161240211) (lf 125353654567012) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486385306) (lf 864793390150582330) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140202699612367) (lf 134701180911652) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326247) (lf 828747003763834900) (lf 3326247) (lf 3326247))) (node (node (lf 778271) (lf 1026915279751708712) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 8412670170690432434248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711983305) (lf 138004682702958) (lf 16711983305) (lf 16711983305)) (node (lf 3490145) (lf 6272631660065350516762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 122059347443792) (lf 1597587)) (node (lf 837765199746654346) (lf 1116987273641803820) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5704933395) (lf 138002266390536) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 6272586614173472079880) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 918836587625283642) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 125359358771296) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1103473178237517846) (lf 122610245066955) (lf 122610245066955)) (node (lf 3187075) (lf 666609714825691148) (lf 3187075) (lf 3187075))) (node (node (lf 100615582834835) (lf 8264916047727113371672) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592305) (lf 8486484160886587736122) (lf 4362592305) (lf 4362592305)) (node (lf 15504023779) (lf 1130512369261789222) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7305658332095684329492) (lf 3424567) (lf 3424567))) (node (node (lf 6510092313) (lf 1116992771199516712) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453701) (lf 8265096220299510841420) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693613) (lf 107760394567748) (lf 7315693613) (lf 7315693613)) (node (lf 3162479) (lf 7305658340891777351716) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074084997) (lf 900814492802809900) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 116560715481146) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916741) (lf 1130493675819008012) (lf 14295916741) (lf 14295916741)) (node (lf 2039993) (lf 828753600028393480) (lf 2039993) (lf 2039993))) (node (node (lf 1433759) (lf 918844284475113544) (lf 1433759) (lf 1433759)) (node (lf 101717107859607) (lf 7527109351664846848054) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 1103512760656707606) (lf 794717) (lf 794717)) (node (lf 3178765) (lf 7231817308207136849932) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 6863008534118911098904) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161584323) (lf 9371846814931498893376) (lf 14161584323) (lf 14161584323)) (node (lf 15906676933) (lf 138002266669098) (lf 15906676933) (lf 15906676933)) (node (lf 3162439) (lf 891794095449096212) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 1144040757645852712) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911055) (lf 138003609108574) (lf 16040911055) (lf 16040911055)) (node (lf 3473785) (lf 7305703377987562766374) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (node (lf 14161600663) (lf 1103503963892465676) (lf 14161600663) (lf 14161600663)) (node (lf 2105589) (lf 8781442887394336833544) (lf 2105589) (lf 2105589))) (node (node (lf 11879456905) (lf 116557561544788) (lf 11879456905) (lf 11879456905)) (node (lf 136351858475160) (lf 9150485880549023481910) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451359) (lf 1130534358689366042) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 101164465504268) (lf 3195163) (lf 3195163))) (node (node (lf 837756402512576650) (lf 8412634115505134338072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 9150611986836148224064) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 138000521101360) (lf 16577781959) (lf 16577781959)) (node (lf 3424597) (lf 765694405394120726) (lf 3424597) (lf 3424597))) (node (node (lf 56628540153895) (lf 8264961094718503436332) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 1144039658134257764) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 828739306377019400) (lf 811091) (lf 811091)) (node (lf 3506559) (lf 909834888277426218) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 981868290710913048) (lf 1071965575314260038) (lf 1106053)) (node (lf 1333091880732508168) (lf 9150503889449974857772) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1071978770998051014) (lf 1103475376321282056) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 991349) (lf 6124994647185017716744) (lf 991349) (lf 991349))) (node (node (lf 1663115) (lf 837769595577647158) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 123159530176596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950489) (lf 1130512368053829652) (lf 16711950489) (lf 16711950489)) (node (lf 1153061709118554334) (lf 999910177078231048) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 83572884127876) (lf 1117019160754192486) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 7822320309438543102010) (lf 12685107373) (lf 12685107373)) (node (lf 9371954918371161129118) (lf 1103512761596231716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 909811797056503828) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 12885426216) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167501956) (lf 8412697192288196706376) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930565173291) (lf 138001997414462) (lf 59930565173291) (lf 59930565173291)) (node (lf 3424613) (lf 7305658335394219212826) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 116557292929064) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 7305604282303086018568) (lf 17114783975) (lf 17114783975))) (node (node (lf 81605370723245044590002182) (lf 1035930178205564986) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837769598262853778) (lf 139653010145376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 1130500273559961622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 666609716033650700) (lf 3260675) (lf 3260675))) (node (node (lf 100615985488019) (lf 102264782405656) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115490054320) (lf 8486511182484352008250) (lf 106115490054320) (lf 106115490054320)) (node (lf 15504007331) (lf 137999850012710) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 909820593149657108) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 1008911876090232872) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142137864) (lf 9371900864724097204300) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1941677) (lf 1103512763743715396) (lf 1941677) (lf 1941677)) (node (lf 3309935) (lf 792723699739787300) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221601413) (lf 1035922481355735084) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002017000365523092) (lf 792710508083281932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 747672310303211528) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 109960491778120) (lf 1187857) (lf 1187857)) (node (lf 828762948696850582) (lf 837769593363054646) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 6272631652368769122316) (lf 3162383) (lf 3162383))) (node (node (lf 10268876937) (lf 7084387477402337886232) (lf 10268876937) (lf 10268876937)) (node (lf 15235342531) (lf 9150503900445091135552) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 1103512761998884906) (lf 56631493189671) (lf 56631493189671)) (node (lf 3293511) (lf 999910177883537428) (lf 3293511) (lf 3293511))) (node (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981896882577490058) (lf 8412724220483030745172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1144045712428351662) (lf 138003608223824) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40134926082057) (lf 14630871130) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568218308758) (lf 1130485979774369812) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2007277) (lf 111063023550472) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 1035947770123173978) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 9150593966940080570422) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 1130496975964553252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490077) (lf 882782498147827724) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 9371864807339775852568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 1144019866924957760) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 16443179070) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 891813891356016662) (lf 3391835) (lf 3391835))) (node (node (lf 88859811084653856798556166) (lf 8043618180232095678508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 138001863581764) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023669) (lf 8781280757807751200776) (lf 2023669) (lf 2023669)) (node (lf 100064618266635) (lf 101166881570864) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1597573) (lf 83571944275992) (lf 107757508788286) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 8265123224305089069100) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750363153) (lf 134702523547656) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 7231799291609604079624) (lf 2007269) (lf 2007269))) (node (node (lf 112709673787525) (lf 981884783653765174) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460909) (lf 136353669906516) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 137998642053140) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249067233) (lf 8781650052977196253192) (lf 17249067233) (lf 17249067233))) (node (node (lf 116558232961156) (lf 1144050654123114616) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 9371846811632964010042) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 1130500274633703462) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 6272631656766815633428) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 14630469672) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 9371954905720602493000) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355992209000642732074) (lf 138003608223806) (lf 13355992209000642732074) (lf 13355992209000642732074)) (node (lf 3359079) (lf 101165405028378) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 125353386082344) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964941) (lf 125356540198966) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 1103463281961631756) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 828752500516749320) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 918839886160166976) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 137998776123414) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567))) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 140750441873584) (lf 1035930175990972474) (lf 140750441873584) (lf 140750441873584)) (node (lf 13134604257418382426148) (lf 1130534359494672422) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 882806691967041556) (lf 3277119) (lf 3277119))) (node (node (lf 12013838499) (lf 1026932871938015272) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 9150566957436944203852) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 134703462613062) (lf 1957999) (lf 1957999)) (node (lf 3391859) (lf 101166076264484) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 12214255627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 109964048269376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827015) (lf 1103489670241091596) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 7305676339897124077576) (lf 2056379) (lf 2056379))) (node (node (lf 139273) (lf 1008918476045942860) (lf 139273) (lf 139273)) (node (lf 1107986675685179542) (lf 8412580088802280210486) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101305037) (lf 134702523695130) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 6272640659568023879692) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 7527136356769936703512) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8486457142587358347328) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 134701986070576) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 693636811356061718) (lf 3457357) (lf 3457357))) (node (node (lf 125355869642914) (lf 116559775957036) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285802504260) (lf 1008926170412744794) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1941681) (lf 1130534363252768862) (lf 1941681) (lf 1941681)) (node (lf 3441021) (lf 1071957877524906022) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79791760605869320014209030) (lf 15301640203) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600047) (lf 13422641224) (lf 7449600047) (lf 7449600047)) (node (lf 1745049) (lf 1130493676355878932) (lf 1745049) (lf 1745049)) (node (lf 1941693) (lf 882780298319216648) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 9371981917422762115126) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 138001058660388) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 828744804740546580) (lf 3277089) (lf 3277089))) (node (node (lf 172045) (lf 9371954879332323426328) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 8265060189303468556360) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 138001998348358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539291) (lf 891795194289569814) (lf 3539291) (lf 3539291))) (node (node (lf 127005875298467) (lf 7822284272944942678060) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 666607519493423112) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 6124985639985762959368) (lf 2056439) (lf 2056439)) (node (lf 119855827861515) (lf 882802289357127728) (lf 119855827861515) (lf 119855827861515)))))))
set_option maxRecDepth 524288 in
private def p39016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25228d8c949022a2a728d7c2830401191e32391ad8cca1f243ee87daa3571eec38851a98ae611da866c0b7219a01ea8d0c01b02e9466e52191a12336196c1918ac8a34f193c17751a58cda199c8d1c14b0675462630b9188a1870a0c86151a18cbe29628cdc65f14b2466c521519f8c4a191a877d0ef0e2946762b982068eef1f743bb519ba33246745638651233e42948cd87eaa33f197455484e709062aca8cec62d0ca2185c32387c923371f7439a917ea333196c56451978b0a2b028cad1250e29464e3e687caa3231b7c05b518f99c6079c65f518d9976079c670518b8c2e18948c4c649085a13143e484490edb1f743b64b778466351a580c65b0cbe27ec518831f14052b8e66b8ce30c1617fc32f8ca905c20afc56b865b15c60c741918b7695c7196c580831f15c5461e049865f046208bc01680cf2169079e0ce81e6a30b024c8c0c65d0cbe46028c1c0930cba197c01c8c8f230304040ba517f85520c8c17e47e78fd21f9c854517d84da09bc68d4087809a021a8abc40522ad45ee2bd8476a21f03ac88750c9817a030c8645179a2f2310c0bc8c4aa2f305fc0bd8c7a810f01ac32d8081010e03042c385d6a2ef175c2b58476a2eb19a42f15173831606246545171824a03e407a8c7a8b8f019c36e870b016e171c0fe50f7844202dc87b8712a2df013c83d516d8cba353c83c8d4ca2d706e42ac81fca2d31f143845167828604928b2c20b041e30428b1c14f010145860bc8c86a2bf1f14363515d8cba30bc83c8c2aa29f019c107914ea2b7019409351598cba101c8abcd3320f234ba88fc065223d1cce3f48732a2ab0d341fd51538cba454683c8dc0a29f00e403c514d9a6615646de46d18fae1b42867d0cf0529412632e8cd719d2156483c8ce68d8317d433290490f791a36360868ca297185c36090a8a29337042398dd6a1c714fc2fa90e30f25451e3eb8712a28b1b5c3ea86cea287036c1208294a21f0244887511b880e36f235dc7590d7302dc35d86e08d5f1c1438686af0d721b0c3ab911aa2831b6c05b46b5816e1b5c36d86af0d6a1b0c3a9911ba23601f289fc345016e0e8436d913d8f8a1d4a89dc06700d234ba89cc1b3046544de0dc81f6a26b00b411951338cba101c898cd6b20f2359a0f3c09303cd44be83c8dc4a25b1b9c092512b99ce41e4674512980f2000c09251278cd2199c2f147258da21f5c3925123a24602da890d121016d44963e286e6a2471b9c3e286daa2431b748358124a23f02dc36d86b50dce04aa88ec0b70dbe0a5c394c6b90e51446e00383a0a23302340478cdaa22f03a40708c32a22b17044f3511381224322888c7d50dc5443e02580a4a1e70194879510d80ca00ec06f8145221701e405b90cda19a1b0a378c7b50de1442632f81c30465441e02583c9010943968728704a20b1abc3718126a2071f54382510180d6020287fc7d70ddd43f60de8232a0ab0f6c32e865b20f20fa46e48db91bb601a41ff8345075e43e46ef840d0a2e146482a50fb8faa1d3a87cc3ff00d2065405b86db0d6a1d4c1cf50f78fae1b6237dd0cd0df5432e865817b012231ca87ac0bd054943ce07c90f1816e1b6c877c6b50dce049a876c055014943ae37487b50e1543a6092807921cf1b8c872c7d50d85438e3f487bca0bf025c82f50e18d721c3286fd07908ed43763f590db8fba1e9a869c70d016e1ae436f41e78cbe197486941df83be00740f350d98cbe197486bc09302e543560dc81f4a1a7041c0bb50d18526433e05b8723219b1f5436b50cb82f205ec6538c732193014c05250c78cba1014862cdc920f2374a861c1bb040143060358086a17f115408e50bd8c4a42b434550bb803e00c40ee50b98c5642de34586c18fce1b043ecc7d90cc942d632f865d2167024c0bb503b8c4a40ea858c69d0b9a1a4a398c64105c604d415782da8d7f1afc39850af838a071c30950ad8fce1b043e38644a157189c32250a98c4a428a35ec7cb0d7a1d1419850a7838200ca852c62d0d191cae3f4872aa147194c34650a18b6a1a0a3e0c7c10be91dbe3e6876ea13f196c3188692a13b1dac3bac7e90ee9426e3ba87e90f8d426625190978bea1de43e687c0a12b197c186830f056608b2849d08d0c254246151829d01a9423e2ec8682a11b00b40178538a117072c144822ca1130a1c116508789c216e41c283f0a10b147c3e587cd0f19420e00d802f071d42060df81bd20e141fe239846b022141f603580ef010141ee03583c9010d413e1a9904ea0f3025c205835307b141de07f8116a0eb045c01681e2a0e71c143ea87228623197c18b8310a0e3197c188473b8faa1cea837c65b0d420c64341506d8eaa41ae3da86e8a0d30eac2b2856f0c25419e06380cd0065419630c854720c719943cb87cd0fbd07060df81c10c25418604b8c3720bf10341ec505d89be0fda3c0c7d50f01416e26f83faa0b301ac0778084a0af01ac1e38084a0ab0e7c21090538e9e41463ea8762a09f025c20583d0a09b131c32b85a920971284332877520931fa43ec50478cae16a42cf50458c2e191c29f90438f921e563ee87948e3f199438f87bb0fc1410626f8682a07f195c26384a6a07b130c251503b8c8e1a2c81cc7c7206f1fa43f35035821e05c2325c6170c9540ce30b86290c9110de21a8437006540c632c82a9063a0bea322c6170c89) (ReplayFast.packedGroup 6 0x34428b8c20d01be22ac0f3860b0bfe07a4170917123ae477467b829f230d47760cf866b0cb6199c8edd1bd1aaa17746ac8d5315f31494343851b15f147663da873ea3af22ac0af8173033e061c06880cf00c633ee19487b50dd2061c06180630cba197c0a28cfaa2e322ac0af8173033e061c06880cf0186018c32e865f1a06037c0a291bd1a8e0ca43da86e919f745c409248ab833e061c03188ab057e33ec6cf820f041a07b406f81451ac2340c8de8d47011e460419685dd1b463674204851b0df702dc37d81b0a303034406780c30cd619743348ae31b3245561ea915507b122ae0f380630cda196c333865f197e037c13d9181067a32ec107832f1aba22ac19188ca9abb079c65f832f033e33346ae8187231b02dc8c2c6d70faa1c8c14c518183ce35fc62380c30cba197c6c5cd8b02e943f61969077846a0a926c5c1e7020205fc63b4d7f83ce067c6668d5d197e09ec06f818700c6033c6bf80b70dae1f54361918518ee00e40a38079041a260c6564d7f811e022c65a91b9188d357632e840519ff331c83c8cc499f7018c15f918301be051403c86c30faa1b8c67d46498c9208ca67dc145030e018c67d8c8f01ea049a67dc0c3230132ee6b082bf196d0ca613a81b9011e196c36e870b016e07f42aa85c30bae431c6ef421380ee01d4109820f041a0ca467f8d5d237a351413a808f19751c663c387189977018c0a28cbb231a06242318d8b08ce35fc20280b70db61f143a983a30ab217746c7432984260834107832904d609ec13a8c871a0646f46a34c878cbe33ec6a0809521f90ca609f86430cda199c8e98213041a0ca4681813f028e321c83b8c8e990f051465f4329828e190c09f82f323b2190c1098075027e018c177860b0bfe0ae4170832920ee118c651432983ce46f488c818d065a475c1948c8720ef016483b43298372476c192832905ee1a1c2ee8ceea3b7196c39e87410f8a1e1c38486df03fa02dc2aa8409218e0a142eb51d7a37a0cb40c683fd223202dc36e87b50e7e0c9419486870bba475c67751bd837a46f28ecc6430426083403a8077027e018c63f8145031a32b40f380ff19aa118c68a91d905720bcc196808d23b61d043c386df016e10242ee90c6a3b70ca434385dd1a3147662318d1503ce3354046806d0cba04f406180d108ce342420280b70db61f143a9839f06860f6468651d785ee35628e5c1bd04c9084e1098c53239646148eac17b19ad474e19e82f28eb31d0c3ac51d185c20bba109d1cb230a335c8e882130326349a8e8d1cd1a3e09c469351cd84d646e468d8279239946e6048865f049a08ba109d1cb230a335c691813f0c86196c32f91d119e647241798d1b1a4e46e417b828d042629728e8d18519ae023403a807700c6084468f91cf016e1b5c3ea8763239e03b402980911a6e108c1ed80a6a39f45648e6c5dd1a7d45168a280b6a397051c64151c980aa09440de81dca38f1b6405b5051816e109c82886d6a38b350417b8d60a387025438851c181da0a928dec65f012a092411851a1853e09928cfc17b18a546660bd8c46a187457c3694ce181f20492580c2f7043d1d1603790c28c9300b40ba42e7811e087a109c213052d05ce04381730f96466c8d081e303ce182c2ff8ce10192033c170858104050a5e30b919e82e71d145fa808703ce05cc8cc80932336269c336860b0bfe19a4173862505c207a43888261051a1924109c2130f9d05ce3a280872336269c8e08297237a0b8c0f3860b0bfe0b846818b0102e633ec1488a6c82e7024c32e865f05060a9405e8172a383021c8cd87cb03ba46860f3860b0bfe06ec17047cb8126197432f91a08e8b46641738617134e0844043919b0cbe467c3e587cd0e8a0a5c8de82e314b229b48dfc31f066146d6140823285cf021c8cd8297237a0b9c56347118cbe46d2109c7bb0e22084a8dec1e70c1617fc16d517ba2f6175a8b8c0f302e9338686c808698f71fac39ac7dd0e69256e89286fc852f021c4a481e7028e05148c28c76810f466c4d3866d0cce45c466e91bd010e30341078ce119ae0b3c671833d195205144ad4087a37a45c414b8c7b0cce19a4035804d010202fc04385e2a37b0a5c63d815919c145c614b8c7b22e201ac02680ef02ae02028b8d171181945ce3a983a0a2e345cc8cd860b0bfe45c465482db05c605144a451b780b206ec8d2c29f03b945c68b9829718f6469407f89a7237e335c1069170a2e7466c8b9813f237a46fc30585ff236e0b628dfd19b059e33828ded173028a32a28ddc7690e861b528d9c6c30faa1b8c0945173852e31ec8cd860b0bfe338c4ad8159029a0b6a4adc65b0cbe256a8b8ccd500b2045a884ccd515c703b412b82a4852f0a5c0c68ce2852f0a5c66e811319c2466c8d982e322f2260c66a80ed012204fc15c8ce315c60b3c1418ca922120a94032917119b6446411a86e904ee06dc3da917295c7466c8d98ce105c6269c66b8ae3041a053c60651738e2e088214bc11322f203948cd91b319c204fc15c89a702a6056c6549173181a01948b88211041e1b8c66a8cd70faa01540dd872319c60774138832f046a0a5a4c1c09101da095c87646b98d721da24adc98312b60c7c4b151b3a36633848dbc64f05e546ce8d98c0d00d646e407791b6a37319b4333833ca36f0f2404451b583860a1c11951b3828e)) (q (ReplayFast.packedGroup 6 0x44260d081f901be0ca4654808d196232fc13d818700c61c343c386df016e1c243e2873d0e2a442465a81b905ee0c9c11185c52267177466851098652068465480cf23724662455c27b030e034406780c30cba197c45587090f8a1cf419282f7196a08cc01883d9198d441613e806301c24632876c23718ba43b4681507384de0344067865b0bae15540fb9073053143be1d583ad00f9320e3ee87bf0be9316638687870dd604aa57ac235043d1b8e32e865b0cbe2bd418e8321166919260ac8116851f018c106803b00f107e60a280df0652061c03186491906170c0fc8ce31ac23384371817b0faa316462e86c300f6260c01d8d0283f3061c3248c830b860a3c0a280df019e030c031866d0cce197c13d90e9041a43bc117910519c21b9c0bd87c503f21cf419e832505ee31544c18cf6a20b0ca406780c30cbe08bc88c818700c6337466d81b90bba33ac6778403016e412436d916903f943be64186490cda199c0fc8cfb853e0cf2641c64906520a3c0a280df030e033c0318cd71a4e338467d86e718a605e43e28c830e7a43248828d1b04ee33ce17b83248c93048c194860b0bfe0b84147814501be061c06780630c92335c693808d01f233ec62981791906432411a91051a3609dc17b9109130633cc0db90ef043d44261948cd71a4e346c13b82351a4602340c380630cda199c68f833d05d6442469f91592239442606880cf0cb616142eb5105846a018c8dc82511a3e33cc138821100760a4c03c8d5da2be1c9a67dc32923a9192615f80bd018633ea147c0bd01860a3c32482bf19f7316467d8035006e00f462e8d93014e0fa46cc4cfb8652338c07c814501be061c031807b220a1b0a5bbc0cf0186197c0d981b916ed31660918329034636741d986e988be365a324c65f0cb60a3c0a28d27063a0c84691895d0652335c0bc815919050a3e196814501be0ca40c3806303f2335c0468ce10dc61ba43ea87b50d861b7432480b7051e33cc01d80790422347c8e6919e851f037c05e80c300c60a3c03c8035006e314c4c180a51a3e09448be428f8652335c1478d1f1306467a324cd27065e473c68f41f986520344061866b0cba19a432481f922aa33a20fcc1870b8619240a280df00c6023467086e30dd21f543da86c30dba1c2c0fc8c591aba00dc10680788b87051406f820f04de43a20fcc063028a061c67086e90f6a1c2c37187d50d86192406f80d1019e196c67d85c321d201e413e80050076437c0fc85c78aaa175a2e1c0df00c608342e385c304fa177486f45c7819e030c32f81b3046605ec62a45c38dba02340c380b70e160344067865d0cb6197c0fe85550bae437c2e185c717ca05945a150df9ab246f468c4cfb80c605140c38ce10dd21ed438b870b0dba023406f80d1017a033c32d81b904ea02dc0fe8555054a175c11a8221043e170c17b8da28c93051406f8187017a033c0318649011a338437186e90faa1ed436186dd0e161c5c67d820f041a35748dc82a515c608d467b81b904ea177411080b703fa170c68c4d5d830e0344067865b190e06e413a80b703fa44cc2aa85d71ae933ee0a280df030e034406780630cb643a403c826f04ea09f4002803b190e07e48dc85550bae3562324c14501be0ca40c380cf0c9243a4137827519ba46e466d46498652033c107820d22123372194c0cf0186197432f819f065233ec3248d3a99f7067c0f391c319f6437c6ae840915f2431a86fc65d0bfe182404790df1a9d35768e1819f03ce061c03191811a8e037c8bd8d5d016d45ee8e180d1019e17fc32d860904fe45ec6ac4d5d9aba05148ee51819aba051406f91811aba061c06880c300c6197432f8175005e03cc1ec81250dd21ed436e80b704ee36628efc27704da35828eed1811aba061c03186db0f8a1b9c0944cfb833e0344061865d0cbe33ec6e751db8af6175a8c0d181033e0ae41948d3b01a2033c06480c30cba080401883d91b9d460619480cf0186197432f91810c93476c3248d1aa3b70ca48ab8d2701be061c031808f04ee02dc36d87c50ea634cc194915701a2030c031865d20f20f646978343069a0e7c1d88d2aa2af19748ab51b384fe35628d4c32f0531460615c819f03ce033c06485ff0c1246a4103513987620e826c5c555040535fe28d84269abb079c06880c30cba197c6638cfb87b200bc0ba4af981a2033c32d88998ada175a194c1e70186197432f8329113235fc6c58c469157033c061865f21aa07d489c8cb49133079c1948cbf04f6037c455860b0bfe07a417080630cda199c19e8cb7041e0cbc44c8d5c8653037c57c88ab02be05cc0cf818701a2033c0318cfb041e08341948c8699f722ac0c38cfb04f60514874c06322521e1c38681f5001e00148744af99156067c0c380cf0186018c32f8af919f609ec06f9181028a44a43c3870d21aa07d489c8d54a253018c36586eb2251460657c8cfb04f622ac0c380d1019e018c32d91dd0f6a1b7438581f503f6002c2aa80b70bae45c620490c699f722ac0c380632306037c0a291b300f12be6106917115f24604681432986521ed48ed4af58cba196c32f8af5063e2b4257cc063041a037c0af8173019e03440c3819f1156079c30585ff03d20b8467d8af8a3bb22ac8edc6e9030e475e031814502512be6335865b0cce476c335865b0cce34542ee8d1915f2) (q (ReplayFast.packedGroup 6 0x69c03d4ca38cd6199c6518525034245640b1832903f2470c88c9109030e018c57c912f016e1b6c3e286e722f54566333866b194614940d081f923860ca488c8af9225e44240c38063016e1b643eb871302ca32c436d87c522b205ec0b186e722e5328e0fc91c30652446457c912f2212061c03180b70db21f5c389816519621b6c3e2915902f6058c3738ca3034245cc8bdc179024e31da8b9c32903f2470c88c8187024e32b665a8c47195a432457ac1b715e9049e0318145024d328e57c832902ca068c0bc817b22e6196c32f8c9f194e328c28d8687167545ce07f814d022e31860fc91c315f244bc8848cb1065244640c380bd019e032402d805318aa43f4630515983f20ca406780c90376260c101917900b2455e2c081e2a2ab0ca40fc91c3223244240c3806315f244bc05b86dd0f6a1cfc36d87c50ea632c405e80cf01920e842aa9139840e0a9415c832d064943f603180b70dba1ed439f86db0f8a1d4c36c87d70e260ec41a283a10aaa080c10381b30572087c87e8324a2670ca4674512f84ee46ca896c4e5223b0e642ff860908ed446e36d87c50ea60d0c01880630762362c1d0510995f2441620383ff1bb5414628d9050a1df196c8ed46b580c61ad235dc6bb0745432e83c8dcea18f1f148965073a236374a6c7c0630076084403c86c70f8a1c9c14a91a9046e351a65dc6d7016d27d619782f713e932c657c9126968716040ef4af995f207e2455d1df04e2351a35cc0b7219e1b5c3ea87232352351c11b8d0283f30ca40c380cf0186018c336866b0cce197c4558cb103f2335c6938d3b22ae023406f86b9067a347c197911d046a08bc68d85251a6e0bdc28d8b088d7317745a141f9819e2d0c45580c300c6197c0fc86b901be363c2ee8d73065e41cc0d981b91975363e35c8b431156083c2ee8d72997708cc6aa46b999620344067865b1686175c2aa8329030e030c031865d0cbe32ec35c80df1b1e431c119803107b233a2863d11919b606e459f4d8f8cba101489546b981be023465d81f919622d0c0c380630bba363c35c80b7065e46126c7c0d1019e196c2eb80c30cbe101466a832f20e606cc0dc823322d933562b58d6699772d0c10785dd01be1ae42008d6e8d730ca45a18cd5011a32c40c380630d7232ea66ac5dd19b932ee068865b019e2d0c2eb85dd0ad6359c6b78b778a360ecc2134b2b85ee2caa0fcccb101a2033c32d8b430bae155445581f9030e018c8c78b771b3e023406f8cbb167e083c2ee8d60997719742028cb79b3241e46cb4cb1819e07e4658827b04de09d48c78d47196e3582658c0cf0652335c693827704e2346c68f91b9233d2d0e5a18c4b989609f413f8d26989734fc13d8da29687037c4558329030e033c06180630cbe2d0c69f8cef1b46377c863808d016e1b5c36d87d50f8a1b0c3848c4b1ab208cc0d981bd1a32083414781f5027e0ae48d38d8e98970ca4677808d030e018c86380b70db21f5c38980bd05ee06e410f823521952d0e06f88ab0cba2d0c69d8c4b080e321e8978dce98970ca4676808d030e034406180630cba02dc36d87c50ea6373c83c83d91b8a0d0c1a68559227236d25a1c0df030e018c2048c4b168632ec04680b70db61f143a98cb11a66033c66a820f041a321a66ac409030e018c04680b70dae1f543918cd5019e030c32f8d471ac208bc869c2350529335666a832f1ad533560468409220a35aa65dc6670cda0cf42048329030e196c66b8ce319ba1a1c107832f119644125a1cc4b08120ca40c3808f1686335c6718cdd041e0cbc8824c4b8812037c194818701a2030c031865d1976335c625911919d202dc83c83d90db641246738343069a1f1467287532271312e194818701a2033c06480c300c6197c11991b9237a00c40d98c4b19aa022c01b820d016e2cfc36b85550ab21f546738cff8d8643ba65dc40901be061c031808d016e1b6c3e28753168632c40678d4f237205ec6344cb7a37231760bd8c5c9963034406780c300c6197432f83d900620d0c1a682331a92346c658916c9687037c5a14cb18ab244e25a1c8ab0cce19ac29280c30cba0344204818700c6023405b86dd0f6a1cfc5a183d507b641e436b87d50ec6196c32f8cb10d0e0bdc19381ad167532c66ce8d970a360ecc2104b43830e36642ccc65d0ca2196c32f868705ee2cd41958b43093e12742cc85951a662fe4654c2c105761b0259fd0d303ed22ae0fc83290c1617fc32d865f03420b8465f8ca9196222ac107820d196e32b48de8cb505ee17746688b3f03de2b6c2e08ad6967f07e40d08cb11156083c65b85dd065232a465f820d195a46f465a82f70cb6197c59f8cff22122d0259fc65d0c0e17fc32f8cbb167d44260d081f9196222ac1078cb70bba33441948ca9197e023413d80df030e034406180630cba171466380b720f20f6436d8ccb198a0d0c3e283b322e533fe32e86070bfe32ee884857e915707e40d08cb1197e22ac1978cb7226632ec1948ca9011a09ec06f818700c633fc38687870dbe02dc201840722a6331a67fc27b0cb6197c0fa831d064226d2455c1f9034232c465d8cbf04f6034406780630cba196c45581f70aaa175c668855919fd442683c8cc69977033c061865f036606e41198cb49157018c0fc81a1197e0ca46548cb101be22ac13d87050faa1c8c88482991975) (ReplayFast.packedGroup 6 0x2c9462a8d4f1b32374c17b8d158d0e33fe6e6866b0cb6199c32f85250a362cea62ac0630cbe025438882331a66008c01881b3037a09f468680b7041a00ec36b8b3f0faa155467f914c964b3734071849d1ba645c40ca808d00c6033420b8399164a353c13c80b70dba1ed439f8c931ba609e40ca82f70d0e0cac15c919d0b33065413c8598964b0334063849d1ba645c40ca808d02c6018c32f8711046634cc01681b3037a09f468680b7041a00ec36b86db0faa1f14361870900f207d409f82b9027a331c15f8d98893b197424e8b25012e41e420783d507b237141ed8343069a36d401e83b118aa375a654d15f0e293156046806301c60ffc62a826b050a0a2c6b98d3b1b3e083c0c98af898ab0ffc071865b0bae155421190530d712c9624e8dce8d73018c1d983a0893f018c32f8711046634ec0de827b18aa345224ec6b904d6034c062865d093a324c6cc8d9d07b20d0c862449d8d720a2c142826b01a6031424e849f032a059404680630cba2c94654907907aa0f641ed8343069a363c69b8d6f1b8236c410780e1080a00f41d88af995f202da6c7c195011a018c0718401218a02dc6d386d7076a362e3ea8763084532c61d886b49953018c3288bf91b9a35ac69980e3080206e410780b7167e1b5c36c86db0faa1f5c3e287230e261c2414a822303ea16ac2968ca8964b1ae414480cb032a32c235cc6b902ca19ac32e865b0cce2c942eb8d8b012e0f641a685250b0e324c6c783b321930ec46d84d8f8cb6197c58f84e71635362e35c8d98964b1ae42078d988d731ae40b1866b0cba196c3348d8b043609dc592809720f2103c1ea83d90bae00c4012801f06860d3406a83fb01ae0284076856d0b0207848b08d09198a359c0a28d8e964b362c13b86b9032a059404680630cb6331c6e680e3080202dc36b86d90db61f543eb87c50ec61c4c3a98709164a175c2aa91591b7a43bc69982bf037207f2592cdcd0802038c06380cd1649362e0ca808d0cba432488d8097081e00941ec49f598d2099411c89f48d7301b40ca8165011a058c031866b0cba196c334911b043609dc6c5809720f2103c1ea83d901aa175c018801f06860d3406b83fb014203b42b6858103c245846e08d2f1ace100410786b8a2c306540468063080a43146888d371ade083435c4d8b832a0234031865b1b9a038c20080b70db61f143a98d8b0bae15548ac856b1b794566200915580c60ecc1d14d8b811a3734071819500c6100405b86db0f8a1d4c36c87d70e261b5c3ea876300da031c592c0c1082636f41d98d8b164a087a899c011073d362e03181b3002606e41d08d8b1a652c963358669046a2c9405280ab00ae0fc2592cdcd080219ac32d86690cbe0fdc634809b164a139c210511b832a023486490f9196332c48b650c98cbe37346a78401012a1c441198cad036606f48645109804a035287cc65f012a0a2411980310cba103c1ec50c980c6196c6de8dcd1a66343420980e3080209ec10685d70aaa2cfa658c405011a058c335865d0cd2197c6568097081e0f541ec803106860d341fd8cb1218a354c1448232a18b023407183b321f132c632f826b04e2035411980ed1a8132b6031865f1a9e373406f80950e220a2411983b31a6606f413d8d0d18ab02dc106803b15f31b6c8af807c95eb470c6a94329a1de37020b1c0df0652197462a816319ce41e489941f985ee059a0b1caf902c6315432e865b0cbe32b40fc8af520f2366417b8b351662171467b4af59b9241cc193c40322a507e665680cf01a207e462a8327188e06840b18cb10652470c88c818700c6197405b86d90fae1bbc3898af520f2331c07c816705ee366257acd9705ee2bd2656c1f918aa470c8b64ca38d0e373a370c6e1016d311e623827704f2365c8778da2988f470c6a38d4d21de44ba0b1c3270342311c57c81f9238631548b680b502c6059465883292232061c0bc817b19ee100c8a98cc7193631a44c190c91a1a08d40db821f0e2a1f143738126988f07e48e18af9188e31de8978ca2988f0c9c19481f9238644640c38063016e1b6436d87d70f8a1c4c373816302ca0684658832903f2470c88c818702f205ec0938c77188e260c6564af582f205ec64b8c651306432457a8d08864f0ca40d181f918aa0c9c06880cf0cba43148b88c86a18b43bc6e284011b810c9e0fc91c318aa45b46498277065244640c380630cba02dc36e87b50e7e2be46438c9304ee0bdc67b8687064e196c32f8179034a25740a9814d191533de32e90c49927197465b4c5598aa324c6cc4ca39a8e09e46d14c93865207e48e191192212061c0318c5515f2368c6a38279016e034406780c901861974630c3d922360d346c944f78d0e13da62ac1f915f20ca48e191192212061c031912f016e315488481f90652034406780c90186197489983d922360d346724c55865207e48e191192212061c0318af9225e02dc36c87d70e261bbc65880bd019e03240618ca318aa45e48b082f721fa059c00780f7043e324c11a805701493156651832903f2470c88c9109030e018c57c912f016e1b643eb87130dde02f40618c5505ee059c0bd8011001e318410f8235014a45541d98c6c98ab0ca40fc91c3223244240c3806315f244bc05b86d70faa1d8c3618cb1017a030c6a983b302f631544c18053014e33dc1ed803b0842)))) (q (q (ReplayFast.packedGroup 6 0xecc6e642238e2602340098347044613242ca904a8f4f127432d87a71ba6105444c47a79ab208c413b808d0326018c05b86db0f8a1c2436c87d70e260bdc24e84e50ca2196c32f8d331ad606e41078223043e44dc2d5852d0b36156c3d387dd0fd61a244da4d598bba374a695c06320a508c60c9849d011a3564118871121f24414193c32719ed1c468b683ff1aa508c632e840d012e0f641a68343004a00c483c80630cbe437c38890f90466312c14080b70dae1b6c3ea87c50d861d4c6ba8d2b046234ba695c063073e0e941d885591a55437e32e865b02c6103428b8519012e0f641a6834307aa0f6c8b68d4921be0ec43a787d50ec610846a94d59893a31946ac845f20e535666ac9109a386353a86fc0631aa6414e1d9839e9ab3356413f81931a9e414c86f849d03260234884911b88be34ba884c27f00c602dc88480cb08be08c604a86db0f8a1c2436b87d50e461b0c13f816300c6197c6b3820f223608d4118802d036606f40fa8d0905720afc1478cc5027e04f288dc27f0529442604a865f045e08d422f86d70faa1c8c13f8d67041e0a5286fc27f011a064c03180b70db61f143848753073234cc8a68d6b041e07dc00983a4a0a7025424e865f050246f411981b320a6431622f8dbca0a702346868d3300c615641068b3e9ab312746328dd299a31b6c3e287090dae1f543618d59012a1c4469f8c4b02c6018c32f90df050208340da828f046607d409f8023005a0ae415f813d19a1319632d841518ca2266145889898cb17746398c651ae7117c65a4d1f857e43a265acdbd07fe3732639c27104f6347a632c5dd082a064c04680630cb602dc36d87c50e1232b46328d4d0b320a242e34c65882a064c04684730dbe346c24f8cb48dbf196c144856b0bad1666031865f1a5e35346b38095051208cc10781b303ed127e07c82bf223d127624e85990dbe127c6cf8c4f989e02340c982f7224e197483c8c651bbe3714203827900c602dc36b87d50db61f143a98c7300de1b743da873f0db21f5c38987630506375c6b986b90aaa080c10381b30572088c2e0832a9ae7025c32e834320a531ce6ef8dc5080e018c69d85590745127e24e85991bbe197436f90791b8a101c04b808d1aaa1c4469d827d0ab231cc6cf8193093d31ce2cc8d5501c231cc1408d72893f025c3888d3b18ca197483c8dc5093e1ad41078d7298cb197483c8c651b89127e32e90791b8a025c140849f18cb0ecc6eb4c4f81c6375a5bbc28123711b7e6e78599893a16646278b770dbe364c24e9171011a0654627859916ee1b7c6d1827900c602dc36d87c50ea61b5c3ea87631b3a197483c8d97012e018c6325055816e1b5c3ea87630db61f143a9809718cb19741d9842307b60e7c1a183d68dbf065404682f70dbe0a0c89346df81be09dc8b88063016e1b7c3c387b70dba1ed439f806f18ca1a1c19582b9218a172a632d17100c602dc36e87b50e7e1b6c3e287530dae1f543b1806f0cba41e46e48ddb18ca0cac15c9055218b1554103505580c602dc36d87c50ea64562658c5591a6d2dde5bb8cb11b27038c6ce4cb1893a45c40468195189e2ddc6d1827900c602dc36d87c50ea61b5c3ea87630bfe19742cc90790c0e15fc32d865f1b3a32c40b28b411b2e15646934cb18cba41e46328d9696ef12742ff865d0b3241e4303857f189e0654046865b0cbe0bdc13b8cb10d0e2d045bb80e320a92dde343917100c602dc36b86dd0faa1ed43b1873f16ee0caa649c34d01da0fea5bbc6870cb6197c2ff865d20f2181c2bf8b4122e2324c2ac8b771a6d324e32d865f192634ba658ccb101c6376a658cd3f04ee17fc32e90790c0e15fc8b88063016e1b5c36d86dd0faa1f143da87630ea61cfc32e90791b9245c46588c651bb5346688483d898cb018c1d98c649963196c32f8b410656324e0f789b498cb025c32e84e7073e10841a183db07ad313e6328c4f2386351a627c49d18ca368c2cc809722e20654046865d1a32313c069826b05020f646498d271ac20d342ac80e1041e32c46c94c4f9a3212746328da30b3231cc625865d012e197c119803107ae0f6c0de822f046a41e48b88195011a018c3338669016e1b5c3ea86cf189d415669b85591b8134666a38c658b32025c32e8c6501a609ac1ec83431a32470c8b690c51aa534666328d19050212748934d7580c634fc6e48d751b72083c01e83b100f9346624e8d191ab131962cc849d18e631948e1916d2386354c1d99171011a0654031912f016e1b6c3e287530dae1f543b191550aaa01bc04b865d040600c4829c3d707b6108a639c0e101b2038c6a98d6f237231b2632c49d189619742cc9079012e45c40ca808d00c6199c334865f016e1b5c3ea86cf18e634641178233046a00c40de83d707b6313e2f191b9189e314e01b809c989f31b46298c65189e0ecc2ac820d0d693466343849d0bfe19742cc90790c0e15fc32d865f22da346c2ac8165168131ce04b808d02c6197432f8d59045e08cc11a8031037a0f5c68c83db20aa00ec04e8c729b6b02dc36f8d8f8f0e1edc2e54b259ba6181c2ff865b0cbe36d22ccc49d22e2065404680631b9a038c592826b016e1b743da873f1b1e353c6cc86670cd2166414185e28b3316646e94db58afe45345a04d8f8cce19a462ac2810bc52c966e680e3093a374c8b88195011a) (q (ReplayFast.packedGroup 6 0x226463b8d9d011a018c05b84f311f7088c32e865b0cbe334417b8b350d0e376a44cc40f1b9913ce0c488990d6a23ec2798c4f82c6197432d8c470a2e35cc8624c478cba321a279c08d00c6226435a828311f6311c05b865d0bba13cc65b48fb91321ad48e1808d02c6018c32e865b076623ec2ee8c77016e07e46cf85171ae636620fcc6db0f8a1d4c36c87d70dde1ad48e18223011a058c031865d0cb62cac28b8d73073e442400881f8965735546278dce91f7226435a8283238601bc04680630cba177463b80b709e6366404b8c6089e71b743da878509ca088c2798b2a9133226447d819317f210446cb48fb9132197465b86b5238623ec63b808d00c602dc36e87b50f0a2264111865d0cb6197c67b84f7194e0bdc5988b350b822cbc2b98dc5196310346de4ca79aaa10446a64899994e064c44c8bf8994f1ad48e188fb18ee329c65888991b3d32c635a91c311f631dc0468063016e1b743da873f0db61f143a986d90fae1c4c3778ca701820a0c037822319620bdc0b38011001e1ae410f8555046a44e2658d1c31aaa10348844ca7876623ec35a808d00c602dc36d87c50ea6329c8968cb11af1329e0468063016e1b643eb86ef0dae1f54361839909ca105c1d980c1018e1ad4141806f0446197432d865f19a20bdc59a90fd1632059c3438db901e6000c07b834d00f6329c1eb813f00b60df408c4cd18dba1ed43c2822309ee3342658c28300de0b3c1038555074523ee20a840f08262fe447d8dbc97f3064c0ca8d9e91f702340318bf9016e23ec65882771af132c635a91c311f635125fcc8fb081e0ecc6958d7891f7104c20a86b5050601bc2ff86090b9e081c1678476893b1b6c3e287530db21f5c37786b9093a366235dc27521a91ad635a8d9d0d6a088c0b186bb11f617746ba84071bb523ee1fe865d0bba45c46ef8407219623ea35dc1930d6a023403186bb195a177462580b70db61f143a98ddb1962446c35d86b5195a064c04680630bba312c05b86db0f8a1d4c6ed8cb109ca127c5fc4cad881a3732374c29f045d1aee0c9808d00c61ad42ee8c4b016e1b743da87851bb6375c0c9822309ed1ad66e486b50d76058c32e865b1132145c2ee85190dd20ecc6b38cac8d6b1ad46e4c3ff0806177467b46b58d761ad42ee8c4b08be3722877c095050203526e4c5dd011a064c03180b70db61f143a98cad1a5e127c2318cc49a7f025c1ea4cad80c60ecc65646b58d7610542068c4b1a66103420886b5076636f235ac415082210346de808d0326018c05b86db0f8a1d4c36c87d70dde088c35a82f7194744cc0b346b5811a064c03180b719a2353c2ac91bd0d6a083468646bb8cba1aec6848ca3196d342632e8401190d328e68486bb0446058c2ee8c4b194623ea279c6870a3613ca651c08d0326018c05b865d20f2088c32d865f1a7e0bdc59a8ca3165534fe03881631a7e45b247dc65d0cb6197c6e28dc90d0e2cd447d82f71a9a34fe1408d3ea1bf018c05b86d70faa1b0c03e8005167d34fe32f8095045e34ee15080d49a131aec32e8cb70d76018c1118d9307fa02340c98c4b016e33dc68486dd0f6a1e1469d819307fa127c27b8467199934ee0c983fd1a7613dc69f4d098446197432d865f1b8a34bc6e48687166a0bdc6a691bd1a1208344e44d93881e104c6de46bb811a018c1ff83b30d76177462590df1b3e06546c950df8d76177462583b307fe023403181931b2702dc36d87c50ea632b2595c6670cd61494111865d0cbe377c668851b165532b61cc839f07460d0c6d3914d1ba51aee1d983ff011a018c6568d9f1a4e06542ee8da31896156435d4cad87fe0e640468063032632b46258417016e1b6c3e287530dae1f543b186c3018e0ecc1ff80630cba0e7c1a1800707ae01ec1ed81a7084132b6207819307660ffc04680631a5602dc13b8cac9a57018c36c86db0fae1f143778753073e12760c98223011a00440b382f71959088e1118d931a56127411186e8a193001c1cf4d2b9a56088c6ce4d2b8cba127432d81631a56145c28c82231b630ecc1ff80631ace0e7c1a18da71b3132c6203839900c632c41a18da7229a26d41d14da78cba361e04b83d89963101c0318cb10749359e3a787d50ec6109a695c223093a22662068d98864f10446e0422381be088a118c06f05060352111c49d044610346958231064e454c363c65b0806226467b4327812e197424e840d07b20d3483c8da70cb6058c28b851907aa0f6c69783270bba359c8a9820f007a018c1da807d0d8e1f143b28428846334ac24e865b04461034118840707fe376c44c8705812e197420683d9069a0d0c01780250bba09dc046816300c634dc6b78db10372083c01e83b100fa1b0c3ea86ad0e0a005486a80f701f20ae464f8ccb027a052c6c34d2b8cba127432d81630446103428b8519012e0f641a6834307aa0f6c83c823104ee064c0468063016e1b5c36d87d50f8a1d8c3a98d2b1b4e454c1da84209ae7025c32e83d9069a00941ea866905060354076905a9a57018c69590c9073d088e24e8d730445414e14590ee9aeb117c6e04223893a088c8624d599b7a11cc6634cd58cb622625fcd14919951e9e0318555167e083c66a449f8326023424f4223846209dc046819300c602dc36d87c50ea61b643eb82f7093a139432887a717f226d4111839e936b) (ReplayFast.packedGroup 6 0x436420b809707aa0f64649823082e7088c07d81630cba197c0b986c7012e41e41ec8ce7005e05da0b9c5dd1896088c07d816300c6197432f86c7012e0f541ec83db006200bc1a1834d216a33946778cd7209200f41d88407074a1d3c3a887570faa1f5c3c3874b0d621c341b7836d236a03ec0b985a70a562fcc03186512232336c0dc913722d6005410682c1057610bc87146c782c6436420b455d82c6436220bc0fb19d1088e2ee80fb082e32b41098223238644bc06691c30aba079c32e865f018e058c0bb802d01e60ff48d782b909e6332c6a986b5811e447a2aec0fb19d5088e07d8417195a084c06385dd02c6197432f8c4b0aba33ac0f3817701e604048a884f3044515762ff8399082e03ec304855c882f0ff406980cd018e177407d816300c6197432f80e30d6a1b8c10986df238644bc36381e702ee00b407981010406105c83c916d198a325c0478143016e46bc36d82b9218d105e2b984168dbf03ec35a86e30426177462586de8dc7117c65846df81c60ff406980c702c6018c32e865f0d8e079c0bb802d01e60404119822320f245b46978cc5192e023c15f81432241088e1fe80630446023c05b86db0f8a1b9c6998cc70dbe326a111c0d3018e088a363c0fb0cba44aa35ac0d3018e17740b1865d0cbe1ad40f38177005a0404119912f0d8e103437183b301c60ff406980c700c6088c6638c9b011e00e40a190cc8d8f177436386b48dc7065c66346df857e459a363c1e722391ad607183fd01f6018c677827f0d6a470c88c8ce9081a084c82a46b581f633a420685c781f633bc66b8559073217fc303857f04fe038c1fe80630cb6084c67686871232166605b86db0f8a1d4c8aa455d99d6079c23b454184f6346a279c0fb02c6038c86c8cea864f43ec361421f81f6058c32e865f19c6351c049821e844703ec0b1865d0cbe33a46a7821fa26a05da109c197033633340f38cec81fb02dc6c586d681f7037c109821f01f619746ce80fd1b8241e46e640fd81fa0ff466a80fb080a37343828dd6843f084c07e871103f30ff487c86df196903f610980fb064e023403184f303f203f48e188ab016e1b643eb87130dde2bd46ce80fb0446023432e865f05ee22c40b3800f01ee087c11a8239046e327c6368d1119aa016406080a481fb03f4109c1f9224d03f607e84f301f6088c32e865f1a6e084c6ce40fd89e603ec32f8d371aa6367413d8095051208cc1178193036608d407e44f381f607e46b7432980b642fa07dc1f90446197430585ff0cbe03ec1fe83ff0806342467b86c7093a13cc83c84731b3234cc1948c6489e7100c1ff8cf70446197432f8d2f1b2e36f410790f911f61c42194c2e1198e0bdc15f8ad08427083c47d40fb83f2199c33480fb0bc503f60468063016e1b6c3e287090446083c86881f505721b8a07dc32901f6364c66a40fb865203ec0c9819117f2365c2398cbe81f70ca427985c703f20234031865b01f6365c69386df041e09bc6a381b90f4e175c06280bf219e08d411c90ec81f70ca427985bf03f2088c04680630cba194432d865f04e202dc36b86d90faa1f5c36186ef0e26166417b8b31166a084c0b383b5001e03f407d821f047608dc35a8b2f0a5a18ac2ae879f0f421fa43ee87930f7e15042fa8b2d17ea15445fb46b58ad61e9c697459983f20234031832909e609c405b86db0f8a1c242e385991a9a1ad4038856b075a0ed41d5834b1a91166632d82890dbe175c2aa85988b8f088c04680630cbe031c069841508262fe46978d9704f6083c05b86d70db61f543e287230e12433c14c82350dc608bc15c90d51a9913ce0fc849d8cba44c2194c1f90cce19a42f184f319aa058c32e865b0652064c5fc85170a3236c2194c3b303f20234031832923be02dc36b86d90db61f543eb87c50d861bbc3a9849d04260bdc693820f219201f2109c223011a018c32e865f1632059c001807d00f616441098b32893b023403181f923be02dc36d87c50ea61b643eb86ef0436088c8e28ca2865307e4194849d18e609bc693449d865213cc1d9808d00c6196c05b86b521f20a242e3849c8d6b023403180b70db61f1438486d90fae1bbc36b87d50e461b0c1118d1b1a8e083c03e8003000a059c0fa831d05310ca60fc8d611a8243e419444f383f2199c33485e3082a2fe420781f9011a018c27991df016e0ecc44c44f3881e1ad48e183b309e51ad60fc86670cd2178c20a8bf90d6923ee17b89b08d6b103c06980c7076607e404680630cbe23ec35a8233037a0ca46938d611a0609bc107803b15f10ca61d981f9011a018c639832891f7103c1d981f9011a018c8ef80b7113334ac6cc46b5881e13ce0fc808d00c635046a38271065334ac05b41f982c61ad414181f907fa13cc47d832922e2226247dc4f307fa101444cc65d0cb6375c6e68d730a2d13ce1fe865d0cb60ffc2018d0919ee145c8298d731b7907e627981f9064f064c6ce41f983f213cc35a82832386088c19383291b3a313c6a988fb1bb50c9e1938d531132367462388fb8cba196c32f82f70d0e2cd244ccddb082637020fcc4f30d6a470c046816300c6197432d88990bba31dc05b8d9d11f607e459585171ae626d247dc08d00c61ad48e184f30bba31dc47d80b6913313cc44c8d9d09e6318435a91c3195a2caa630c4151bad226627986b52386))) (q (ReplayFast.packedGroup 6 0x1e443b947618f221d823adc7910eb51bde3c886f68f571eec3d547a38f761e8a3afc7bb0ebd1e663dd87988d6f1fa435b47a58fd21e923cfc7e90f3d1d0e3a187b88f131d0c3c447698e861da23c3c7870f6d1e163da87848dff1ed437f46b18fae1ac23a6c7d70e991c0e3eb87028ccb1f9433247df8fc619923edc7db0cc91f0e3f086648f7b1f7c33245f58f8617d235bc7bd0be9005635b80148d671acc00a46b18d620052356c6ad002926d617b819304ee0c9235dc0670d752466075804b220123ee03791ae9157196c8584899812a422a3e5c09521110f4604b83d0815b024405640a9812202a2100c06f04010f4e04b83d287af025c1eb420980de0822102c06f0409080e0378202840f01bc1034233812a08ca115c095045508b604a822c845f025411746998cb61a6234bc65b0d2d1a4e32d8692861b197c18646918cb61a4234ac65b0d2912e632e84b88977197425d44bd8cba12f225bc65d096d0eae03883aa827b01b409e408380d6020a044c06b0111029e04880a6814b024405240ab812202aa2a9c61f0aa5115e3108456810b01ac04243138cbe0c4a187c65f061d0c2e32f830a8f7f024c81a4171812605c20b7c09302dd05d60498174897f197425f42138326084a3d3c0fb22b91d4e02790588e9f03ec61d474b81f630da3a0c0fb18651cfe07d8c2a8e4703ec60e471381f63062388c0fb18291c3607d8c108e1303ec604470581f63012377c0fb17f91ba607d8c0c8dcf03ec61246e38d3e1a0a36fc5b90d051b76070914e8db70c6413046d98b7a098236bc17b02f23ad2149c27101ca0cbc14946c78326019c15f8ce08b8f1d8c21245c58a2e10e425e433f8f0e1d0219bc6730d020ce20f3c33f0cea0cda05bc04d03cd02066c180b701f630bc0ad87cb00d6020405e90d88abb03d40a0812487b303ec61040b7816e33a20b1c1bb05160526037856d040502de6cc86670cda02dc19e8149238601bc07d865b0cbe30bc6b58d4f0aba0cbc17b804b01d62c4c58785c502c6374c2e085c71619087e0dd81e2816f02dc0a480fb184a03bc037910718b902de1ec86d901f630bc07781490bba374c8e18d4f032631dc14191191b9a087c20180b70dae1b1a36cc06500d23562363c0ef05061b6436e87d70f6a1c4c39f8b010d8e41da36bd1c31a9e03ec617806f036606dc1018d0d009e171a363c2f701de064c141806f065a0a7c67991390572171c00e91ae87b30f646cc4651816e1b743da878509e10f660a491c31b9e353c17b83d91a2a374a1ecc0fb185e03bc03785ff0c12194423b815107b20202328c41320a5052667481491b3113ce14485d683f301ac02780848293199c0a4917509e6197c1448095046606f41178235029231cc0c9808d1a6635ac686806704160cbc07281f921a113ce0a484f301f630bc32d80d1019e175c05e80c90cda199c19e855d0096171e2c3808489e705246a782f701f630bc6b5866d0cba196c333833d065e1574075804b0b8a105428b806b09e5171632e865f160e196c58980fb185e01ac6e784e709e62c222aecd4f1ad619b4334865f13e9150636e80b689e712142408082829333a40a484f30a8203ec61280bd0192157462e44f38a82052406780c301f6182c2ff865f0bba312c6178d330b8e0b8466382bf0b8a13cc6a745c59a66019c6e9808d030e196c32f82f703722b6c56b85c50b8207f43868787043e46422e3c5dd1ba603ec6178149019e030c32f81a11b9e1a1c2e382f71a9e08cc20b8d828b8f33fc6e7455d809605ca279c4f3046515066cc85ff02921774303857f019e030c305865b0cbe34cc6e9914d0a820b8466382bf15aa2bfc17b831f1a9e1ba457045419b9a19ac32d8667034214946e7851b0d0e2fa20a4cce91b32052411144f381de1276011801d02e70f04042414982e6025432f82810466008c0a4801d01de03541d38084882f03bc20b41498bba312c0b98b7720e605246998cc71b9a31a406e849e829317fc32f8173012a0a04119802d00462ddc305822301de105c16c813d029245e220bc023003a458a1ead145013905ce0b98ce9032636620b9c3d50bba33a46a781731b310f66026804b22f105ce30585ff05c205cc32d865f05ee34cc6638dd300ce06e407c82bf15b62b5c2e08c5903f90f566a785dd19d20f546cc8473073233a417b83d91a2a311a1ecc39919ed0f566cc82f71ba62c9434384631b9d088e07d8c2e843f039c6e641e7829202020b9c17304ee09d469341738a82351a0b1c41519a903ee07d81630aba338a0b1c1730d8e058c8938177881e33520b1c18d02e631cc32e86c720f2025c07d81630cbe088c24e8ce71a5e03840f38177041e040410f422382e61b1c32e9079012e058c2ff865f0c12088c0f38177005e0f642068476844731cc11180fb00c633bc66e8cd72092101c070820f07aa369c1a68ce50762437c357800b03ed0f5607d840d0b8e33aa111c65d20f203ec0b18063081e43e46d3802f069a42d46728cdd19ce335c88c803d07620384107807d0d861f5436b80b707fe33aa10fccc5192e0afc0a190e882e703ec0b180630cba197c2ee817319c6463c6d1809302ee460c0178101191e050c10f808f04f2366483c83d91b2e0ff420684f31b3a367c1d981992199087e0b9821f0502351a0b9c1630cd61974334822302e6) (q (ReplayFast.packedGroup 6 0x41d2766c0c3004e04f4048872d029642940498f9e8e5b024404990b11d9905364328027018604f40a6815321b21cb2430c2a910c11cb601380c3027a11a40a6846321862194091889f0e5a1aa415488c106461a5447e48c18c524332396c865113e18a415481230122230418e82c721620bf439a872ca1bf1afc16350d982ca435604880931d9605fc78750cd858e191435fc6bf0fa5432e0138019023d43262d588a6a18f009c00c8621023d431627384a2a187025c04990bf887212f285ec03700f6430c3e648c391860c744504ed582fe05e476a50b986320a7c1a050b59aea111a788c6170c8a1f243ca87af0bd614fa766cf1102fe3b32858c17902f63aba852c17b1ddd422e14381c3040542268738124a0f70a0c82c50778ca616ac2e090b8a0eb16ac10e87d90e660bea839c66f0cce41a60e481cb0c254186047826d232141660dd82028d5b019c0da86ac98bb0d2c62e50578ab20e8a82ac3d31b0e414e26d8d32a09309ec0cd914083ab08340da81d4a07b03840718fb6815303b412680a8a0773d0c1da8f3ea06b0a0412481bd04551f9e3f387c69f1b410c3224f078a561512662ccc5073d3b4e20986908aeb117c1ab86910aea0eaa719c0590239377e07a80f91d45376e03290f0995332a41734dd780ba15440f14dd380ba00ca6e7c5350c7e184a6e6c5530b7216ec0564dc981a60304101801d0109364e2058d929b8b3c1c22f8f009b83062c6ded12302511e2e265878b0a3d36e62ce821b061536c623c8481071d368e07680a89b3f0ab41854d9d864640cc81c90a29b3314a429f4d9789ba1a0a090c10102dd046e090801b0235364e1a983aa9b171be40c24d838f2e1ea21cbc5b30d050e361c6801f072d35fe35186829af3015c1f4834d071d35d63b987de9a13169c6844d738eda1e5429e85ef088d35be21984569ad70c7c17f4d61870a115a2cfc7d90f4a167a6acc1351aab190423b4d538c820b6a6a7c7c31a9b1eac2d04d49870a154a6a3c641026a0b6a6a2c4e7094935063e486448f1b1aa4341478b8f161e343b69193089217a43224d3b8a6614c40194d37886612da699c439097134be14d8d3a9a570c5c3414ced898a33b2693c5d501a9346e31c86949a2b1eac3e14d118a161a52686c1bd045934260478cf29a07464c3d44cff8ef233de8c9864499e714ac2d04ced885a129a675c6390d31339600d81dc99c719fc34083f099c3136c25e4cdd8abe1e8c2fa4cd580ae029a668cd3f1b0e0d3482d4ccd999a38740c98e12999b06440cb8e32864f0e84193807c864b09c419783249997187c0f14cc7807a0ec41d08cc5864e01ea65fc04b014d32ee0108170996f142465ac439096d32c60ce810702dd12c625887be995b18e43494ca781de014482b4ca3832e0afc0924c9f8872135c27c84b68087037402183dd0139326e1e48084992f00ec03e4c939f1610047c64c8f84b21a0a1aac35706aa184a643c759073d31de87281f68d8f0afc36390eb03e931ce2e9869098db10b42504c69836a0a3c87281f498cb0efc0414c618d520cea62ec3bb07553166200879098a703b48894c4f86661a0a623c6390d3e30ee2808694986f1b343b484269867068409e4c2f8bc21a0a615c17f1da5309612c80a496ef01345bb4c21850a0a9260ec40301f930663508692982b13843414c118c9e1262606c345073d30261a78392980b152c3094bfd827e41ea5fcc3c521812fde01881e284bb097412d868297eb1ccc3ec4b0996121b0a5f9c7910dc21b0c3ac807d000e0e7a4adc95b22b52fa615a811696ef05548804b3f8046077259ac23501512cce17c86c083cb07040f24b2f88260d2c1d54b2d868a0e82595c0ff0279098e0c880f922b5097e131867f04bd2c961a583bb07252c4e2a88392961f1dd42504b09a222049a583c34b07252c06892915a869f0d441a7861295eb100c2114adb8d3e18e4280869095af0134880470b8e1641ac0954ad58c820b8216fc64105b10b5e16b860505bd2b460ca90f287ab022c1ea49f580ce2cfa346c6530d191fa603890688d5f01a435747e5831644323f1c08f16011f862008d7e8fbb09c48d444f7881213da24fc27b093d1f6e329914a8faf194c81d47d580b241d22aec18b0ab905ce0388172824f062c09345c38316170a35cc3ff0d711f360458c528f8b19648bf47c18ca642f23ddc65321491ee632e906080fb018c03e407980c601e203dc06300f501fe031807e8b4719542d1459f8caa167a2d0c6550b41167632a859c8b3719542cd44a58cae1292250c6570941150e30c85428a8b18642a241f580ce07d204ec08b01390886047822082cf02340b343a180d20e821cfc069073d0e9603483a4874701a41d141fd80ce07f20fbc06703ed07ee03381fa82570194095412980ca04a2092c0650249113630d844c8897186c22544498c361122344c6530d110bee32c82fa894f195c25344a38cae128a3dbc65720790c0632c830085ff196417f42fd8cb20bf2223c61b088d1a2e329868a8a8f18642a3453d8c3214f229fc6190a7d02de03680b68f6b1f343e0472f8f9a1cba3cbc7cd0f2d1ebe3ee87da8e3b1f7438e46f58fba1bd2359c7c50d651e463ea8cba8d5b1f5435647498faa1eba3a3c7490e8d1ce63a487388e431d2439046f98e921be23c7c7910f1d1df63c8877c8ee7) (ReplayFast.packedGroup 6 0x222864c6c90eaa0ecc1cf800700f50c960c683248d5f1abc0fb50a58c1a18440e65099846608b41569077862e0c3283ac1b51f3f09f40fb4f9b809603ac0414bf980a22fe2209c41307553e662b9905898e71a746394f9387d23e3e1a683d09ebb18ec3494f0fa15e0802786c43b06b6184a77dc27503f93ba60cb812a9dbf136c1e68cb68e8703ac04245c98e86172276bc38b00b2154a764c40f06b60f4a75ec7c31b171eac2cd4ccb8f561dea63cc3151b3d31de4a281151531247608a8870920b01bc101802901a923e63e487950a7923c626486570552059484c48ef8cbe0c5434148e78b9a18dc34848e3886223263208612914316b445048c7809a430245bc369116b14ac29e48ab826a190424488a6915318ec46648a7887212dc6c9847691430d9c29e44458bde11142a243df8a5216b429e83df0ec21e6a44fc5b10136225e3e1875f07c5212e26184e709411cb62d781d30522091a122cc7700f908fe30b84cf0c8d0536396823f1096225c0a680c5003200a4100882d048a07bc45b8581116a07840e98f61112e0afc7dc4245812e3f6211fc23f048a224a44ec6371155214e0e98546848b11f4396802700320914245811921aa0594013801910a611f4245811911f1211e0f78cdc8d4b186c83b42458d4a1cb48618681067508fe3968097108e22a411f88a1048a3af444e84d32192185c32c81650fb2226e3ba8cec90ef137c44d424597ea227c0b2809501263e6c10e88a6847f05343968847048a21dc30b80c50122025401480930992059415486591f363b2c7ae823f0cca1ce417e82bf04023e52122c84711521cb412286171192238c47488c709aa226c46d48c7843a16ac1548f9f118e0c8c0b288f120ea239a471c21d0b560aa4048809509a6231c0bd8ee8919322a443d88ef108e1cb412280970122024c269889b11c616c404d8ecb21c641d425d891d220e362a122c72d108e22a448284d709be23241548617043a16ac26086590cca231c39082451995232642388a90e5a241426b90e3119124162608c7909b623cc0b28905055216ac8754c798e5a237c04d8091012a024c7748c791d953b1e3b984469c5f16c477d4d8b89ca1f6a122c33701360a3412248a99152211a66cc7af16ef1f2432548a9899e185c32c8b772192229c3ec87af043a1e943e486450bce188c312859d115216fc60c4b778c2e196481987c9214a1eba4adcf0f02f63ab2464c09701263e8a41ac95b03611cb63968834913716d487448818c52219630b864690b316a442c4835906a211a430c0910032025401481e304cd20ee048809504ca097c2dd90ec906b0c640488095053e2182396c72d10c920a60bd8ea48e5b024404a809311021cb441488c91136432c5fa84e1107620d40b2809b1d8d232601482350032077446480c500520804048809519b22ddc6c5817b1dbd362e0488095041a05ec6f54b7781722ddc44d4cd98172006404a80931f260834717858d0109243e14685e290531cb411a80290032078441488c9812a024c76b8f8e8faf185c19187d68e5b22040a6864f112603140148201043a130432c8617114e243c39681132196138447185b10136362c332472d8122024c464872c98f30874487c4c10cb2185c45390e30c52136c47185b10c8d220611a8f99003200a40ee8881121e33643548c790b6620a476b4cd9843a2232665c16511b9243e4408235003200a466c821d121e3b240ee8cca921f08d404880190052024c19a8c790b6a16cc471884303c23c344874cd9812e02540498f9c9103024404a8093066644244408cd91d930244049823d046e3b22440c1651102441444d5109866608d400c802903ba332c0b28ed71102441617b872c9103432c43bcbf510ed20a641481d3110143ae10e88c6a1d3025c04883f691f323e4863c21d113541d604b809309f612ea44dc89b02f6226c048809502f23aa276bc091012a05ec76b4c79812e024c34185fb218e12f443b809101260594624817f18f13e6604b80809f23024404a809302ca026c6658ec9046e3b1a786c09b03a63b0a77dc5ab11c53b36216844897eb025c04984d917e93af664f889e99b33b1c1208f989997024404a80931d863e3c11c8f9097eb10cc25e48c991920afc77d817f1d7923363508694829b053401380c3119a04f22b1c5630c2523362458892919302440498f0b02fe3b12463c659012a024c1808cd917e9230e665826690c316dc132484d8b560874180859d0e6f1eac39b48498f861e6429e414da1d221940618027029a3b342608673027a213483a886111864424464884906462174463889a9193025c04981652209212630b86591092432433287390602231e10e910691871a04339833c9137024404a80931d8e05fc786484da1d221940a68ecd098219cc30b8659119a18e462386931156230c2df889b063a232446390eb1099226e0d6889aa1d33b340a6886521d24434466c8cd11520c7c44d48cd863a0c8c466510d8122053433e8681012a099433991098c7217743495107914e0c8c48e5105a20a10e423184bea20b23f4191889ea1fb14bc30950f184ce43b600c802903c543ae29685ab043a345668a859ca1d31a0433e8091012a4682871c16511f1436604b8093219b10e428584bea16319643d750a5908e16ac44650758d0219cc8d14f9f8cb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff612c82a48ff70afc13d8dc08c9307c403580711d221ff420d841f0ff604fc0ac8e0900d601c40368e21031603d40378e530c92376a407c1791c6d1ff60358071011a3a3c71b84b30ffd1fee03581f100e201b4710818b10220eb424c806f1ca6106c20f88f71c1203d40a091490c9309f41378e930bba39a22a7c15908aa12620f8c3b303e21aa42ed83ad0ce219cc34e854f0c92203c3fe87fa901f01bc0358e59096639523fec43900da01ac40784b30ffa388a407c07100da01ac74f84770ab2190431e911d11491ff601280170ffa11fc1c98581101e15640d688c4901f01ac74c47fd9022126422a87fd035a203a42bc31f21511ff603581411c151fee1d783b30836107420f881100d639cc74587fd096611fc1f88813035e22fa324c3ad083e106c1d983af03e219c433986750d3a176c2f0854f0e96204406680c900de01b40358d330b8a19247288e1f1d1a38d413e88ec8c9301b4035864908aa1fec42b827d122637e4666c1791c25244e03588ed1bf6062c07a8141229123b60468191034e43ca42bc06b1c7605e470847fb80de01ac71681791bfd1926037806d00d6009400b8393093235e42c08551027e09a432487fb1c2e38b472d8e4d011a064413990f28ff701ac89885591cde37dc71d826f0116156a324c91311da245442b86550c36132c32585ab2359153e06680c90a2e01ac0378e591d3e1564038806d223a153c23b86410c7a22922a7c07100de01b4301860d0c2215fc17088a483e30ebc1d9841b083e2044064806b004207c47398e8b0ffa19243fd806b00da387c037854f1ca119260108017086613643248456997703340128dee91ef008400b81168ffb01ac1d783b3075a12640ac8e070ffa05e471a84b31d0d1ff6035806d1c3e01bc72880c90042153c3fdc1711c69153e24f8e7e83e30ecc20d841d083e0eb4408806f00da01ac8a58499027e153c0f88e4f1cf6386c3fd91390a161ffc718855b832243ca0f8d14b075a204420f841d08360ecc2a78639093204fc0128017072615442a4861f0e9601bc036806b02b2333422c850b0c261ffc0f88dff1bf2155e6fd849f1c0907c61538025002e0eb41c985510b020ecc20d841f00de01b4035851d03e2385c70a8557008a06d43fe8e1301ee156c13e826f1c52177470c47ff819232ea3fec06d00d6063470e455b80c2471c358839b0ab507c61d6806f00d6018407a818b22b644942ad839b03e238f43fe9141011637a46bc8e548ffb01140c580f522b641ac064806f00d6018401080b1002a06dc72581791c5a0c2485941f181ea456c83582a70aae07c46ed455b91da245432587c70eea31b447b41f184f601ac030839b03e200540228e408aaf023440187fd0ffe33b42ab855b0c36195c2169096999b01bc036806b00c21a4472c8e271c1e17740c580f51cda39248ad826f0fea448a2a7c811093204fc038806f00da01ac2a78e591c4e3a143fb864105c2184423b454f9022009400b83930a92187c1c7854f0e960334064845908c2145c30984db0d060334064851708b2126409f8025002e0e4c2a88581071e01ac6de8159229e33341568dfd22a205e42598e2a9b7b01bc036806b00c2393c70d87fb1ce244e40cb82bf1b79333606680c90a2e116424c813f004a005c1c780cb00de01b40358159229e0ae41569151096635e466685d722a637a40bf8dfea2a701b403581b522a6378c0bd8e12a2a704a437590e122a609f42ac81fca2a738440bf8df6a2a30324010816f19c1453e0108023056e0c54175514b8e96452a3fbc061057e09ec3fb8dc08e970334064806b0cb6197428b874aa2970eb42a7845308aa452c1d9914f102211fc1794e4980de01ac72c8e49041639b28a7c6210d06032405d806b0042005c4778319014a05bc8a6cde51bc205ec6fd4de582fe05e46f2514b875e0ecc0358e7308aa452a2a7c025002e16d42a78390a297106c20f912f00de01ac727913900d601b470d8e0301ea062c8a44def8b6a0f4a3fdc06b01161fec6f783e91ced45266ed847f0fe544e613e826f1cfa17747324327a26e39d2002c013000a0c9a408c64f08fa2042429c3db07290dbe01e807b06de1d34362482f8b5e214a408d13909164524417848700e2009400b881107660ed42c58393201944e6243886f229201ac0128017091620542c583932272206a8a4c021002e04fc327847d023a44ba703c0711c0e0ecc1da8f469c0f01c40358e09075e381a897c06d00d644ba8a2c4c30d1944e61b48e72a26f0ecc1da900ca26b1b0c87d839ea267009400b854f07253f462dd868283e70a3c36181f30f21331e1a28cc69f9f01c4037806b1ca63ebe7d782111f9d3ec6037806b1cae3ec41088fd09abb357414a513180e201b40358e211c2a38a470c855904162102897ceff1c0601b4035912d8282386a77fc145028e3bfa385c70b03f944ae71281411c19449e010801702394476036806b1c4e0afc742511b8f1e133c28f5119828a051c782482f8c9e20ba886c2490549442618a833c923b2474405482f890e11f4417510780e201b40358f77028a39d2417c07100de01ac01280170046162c1c981e3202a3f6c73c90111f7e0ec4106882ea20b083c1068fb2a1db083c40250eb80da01ac7bc81451cf1438e00b802303c543562c581e2918719ec46150cb8792) (ReplayFast.packedGroup 6 0x1014462806b108a01b46fc8199019a018407384250ec61e043c884f11c16022c24d8f931bc1231628d82c290270b0c03888c51e9e146c038806b1c1238740368f0103321004071806f1e5e0eb40308025002e388c70991410dc245a43b4881307220f6c21248138aa23c9c10681b5102607d2714c6e10ed21092711c49b00e201ac7048e1d00da3c040cc840101c6018471186509c4f06d40fa4e23817601c400b808b1d663d341f480a69c3b01bc0388f2f04de09f479c85dd1ea5384e066807101163acc7c98f4c918b23140f84e0f843a40c20f9c07100da1834300847683e301c403581f108aa380c7a083b31e8507c603582c3075a01bc03680611c1e10140f88e791ef23f6c0cc854f1f7e43ac01d820d01be01e436190fb222204a40938009002207cc1d241f19c1e01ac1d981f11c05383e03881f11e813816308860508ed37ee070820f04de1e446ed86c3000601e215ec2bd0f8137be6d380809b8b36fc6dec3b51b4935e60dc89f498d308346344d61851a083c7e747e78fce0a5a601c4df071d2ffe18b816e873b09bc0da824107aa02741ce86d322d207da589c025002e188430f839291db033403580251b4e088a20fc4c51d990b0e20f88ed0585240623c9126918b115446248ed88f207c2462c159224d205e22a8159023120561068fbe883f107c43c42c3902a0b0c038806b1c12107c480841f058601c47a7881508fe01c40358e091c0e01bc79783ad0a9e23147934815858601c40358e091e9e0ed40718e07192a3d440368f0100de3cbc382841f075a02ec01280170a42148c0c58145102a12442a7913307263c9c341853b007606d4106828f0d8a1b2438186ff03ae06c411a832d06360294759817b047a3c541838f34902b01ac0388e0900da3c047a881451e82193c4108479102a140427c8823102e0a5c26287c90eda113245fcf1502f63aca161c2c3083e22fc4764913841e20f2476c3b1076623b47a54901903201dc41e48ed91da150c79448ed80de3cc4462c20d107922fe1d682c307620ecc7ac847900de01b427c8f051e623d2c2a78f290ffe3c6406f911901f2155e584828e8587204420f806b1c1e01ac0378dff00da37e422c8461058613e470680e707fe1ffc2ab42c380d6300c0378dff00da37e45ff83ad00c220044838e0d1c0e0ffc45f80e7057a384416185550bba3804035806f1bfe20f42c9820b0aa237f2161c8010586240245fc06d00d637e40cb8e04858701ac4228c0300de37fc0368df917fe30043828061057a0b0c70882a70ac52116035806f1bfe09f41378e110bba3802161d141227a0e940088349068e447c1618844857b156413e9141227a0e940088349068e447c16182bd108b191435b87c6883f01ac28c81ed083e211470648a58eaa44f483591410012456a422c51911ee07b420f806b02b239e2419c52b0b4e14fa3adc64b10410ede32583b70eb61f42324c5df0bc21a0c19982f2883f107c324881f82b223da3c6c3190f19206e35488ee883f07b420f80711e9d107e0f683b11e96107c40f881b21c63ca240dc06f1e620834408881b1089207e0378f3110220e142a88f29041a207642288330c961334842441f875a0ec47a5806f1e6220442a78f29041a107a324c1ed1e860eb4408806d0c9204fc88383b1093211540a28f748c9307b440886491042206e325911b0fa11e2e80a874b87624042324c47f03e1153e01280171625107e422878b106d07c60108017023d07b61d6881100e201bc036806b004a005c20f81f103da39d47eb8f77226e153c7a0845509320e4c09f855103163ef414786c3222204a415f90068a9f07b403881f100d639d489b806d1eee01bc7eb841f028603d42a786c32222328c803454f80d601c473a806d1eee050c0378fd7051e3ef42a1c55121c514760bf81791da107b632483b503e20eb4408807100da07b428e854f028a3e021cbc61f072d14760f6864903e201b40a381451b8907b632483b503e2106c20e841f075a01c4037806d004a005c011851d0a8611fc0f683931c0e3e047f080f5024e1b9483586d10d920a3c36e8fc31ff61d2c0f041ed90360eb4012801703da0e3a40dc3b500e201bc03680170046381c7c08fe101ea049c372906b0da21b2414786dd1f863fec0ee874b846a095c3e68ef483db0eb42dc861f0e96204406580bb00e201bc03685490aa207b47b48feb1e5e118422c803901ea184c09386e520d61b4436480791f9e206c17182a5046a17843e68ee307da323a40dc02100460adc038806f02f20bac7cb833511de136c3ff41ed8aa201c403681ed1ec6083414786c31efe01840c6827b0fea1e420f6c53b00e2062c40d823503da0a3c79380f5024e1b9436887cd1db635e47e341ed80e2018436186c522221c0c8ad81290012000c00780f50f223c9c0f681d69037032c05d807110361b0c1478f270dba3ed415282e30fee3f0240dc0712222456c09480f510270afc7a24543876a07c420e83ad10222084409864b0f921f3c3e387950f4640dc2a1881b0932201621884e11ac1150e2a1881d103e16fc2e688230ac3189434445438c4e14a42b08543041a201240fc07100de18f42bf85270a7a169c40f451d8c920ed40f8841b083e20440ac88210c961f243b687f3022601c4037806d00c21474226881508aa3e047f087fb2039)) (q (ReplayFast.packedGroup 6 0x7ae372915a83570b0c291806b002a1fdc09f81f101ea0ebc0f681ab065e39fa0d5c0e5031620d2054c2e70e32418200ac5230f160b0c0f8801500d60ccc3fe817f10250056161806b0a4607c42ee8803080e1b740c588ed027e03d400b80151d12309c07381ed191e06ac047808b100239746f884df015106ae13e806b00c2448415f8e7e802b0b0c035852303e21e2c2ee8803080e1b742ac864f11da0a3409f80f5075e0d146188c8f0ffe16040d58015120241b41d2401585860ebc291806b1d36148400a883d107e20741b484e1106d06ae0358017011e022c7318df51d2a0fac054401583e2011c1618345080e09f40c58523027e018400a81eb120e06ac8a048039d3a0ebc74647ff8586148c0f8878b0dba193c0c5806b051a04fc07a8061080e156413e88031082245400a8e8901ce376a00ac27d0ab2101c07a8345008e07ac3d885cb052e1f3c8d58219036a0054835890119461f9a36ec06f00d6205c728455781163b92291c2c307660ec40f8803901f61e2c09f83ad00de32a46b080df0aae1b747f2852300f2203c2a18fb08dbb037c1d683b1076632a43ff86dd0a4603ec147880f1f6d1b761d683b1076632a407d80f50a86203c36e8ffe8aaf0ec41d9855702fe150c77b455781ea05fc06f83b300de3b9c2ab8edc9ac304fc68fc2c3076607c407a83ad1a3e114c5ff812701be00e4037906b0d9205fc03c8ee7041a153c76e4d1f85860ecc1d881f10192008468f84db02e205e47d34d1f85860ec41d981f10176005c053817f1ded32a65898dac984b09bc580c0e51bb51fce34e86828f171e2c0f88113225d1e2e3c5806b1cf20b0c1ff81f100da386c07a811302ba1fcc0c580e7160201ac0368e1b031601bc7278061227245023c5cca901c20b0c1d98ff71952036416183b300d60f641d680bb00e2005c3c58d851de62ffc2ef85e1184a1a0a5ffc025002e0fb45ff4ca985860ecc038806f19521e2c7ed828f0a863efa654c6c322220b0c1d981f100de01b47bc8fdb01ea328c8054c0383162c2607a915a920306648ad480f8bbe313a3ffc0f50db907b628c81ec8a4703d458442c3901e07c40a380df019202ec038806f00da008400b817f02f20b0c7f48f891df23eac0c580a502de08d417a8523130609347e48ff1051e06d413a8ca88a4701b40388f8900de3fa48018901041e347c81142c383e205fc4078071017601b400b83b505863afc7c080a707d23e1a161c1f1101e0ed40bf8071017601bc00b82c31dc63f8405383e91fcd0b0e0f880f50192008440783b50ffe05c40bf82c3028e01c4035873f075a148c77a8c631806323c77686dd96121b72647c5df185d300e012801709b62ffe229838e9227136c1fb4523819200840b882c3101e01c4035873f03e2044c05d806d002e029c05284db0b7a244c6018d7d02ba2ffc89b8683123a148c1f4844f096d300e26d807100d61cfc1d68c031626313a601c07100d61cfc6e28c4e9227244c48080bb002e029c0c583b5028e037c03883e91ff6083c68f901c922724040c5814701be01c4800820f1a3e4082480c07104de09ec7fc47ff82f201c405d801712250b0e40781f100e202ec00b86750d020b0c2928b3f02f224041da87ff122714747d280a707d23ea2480c0711df21acc7d547ff89f21ffa161cbff122607c4038851d12261a0433d86750cfe203c038806b0e7e07c41618c0303da20f448083350ff9300e03881791f55244e407807100de1acc59f8ef91dc607b460189131dd9300e03780711dc61a0433d867f00d61cfc06580bb066a20f4152820d04aa3b6a5ffc80f03e2051c089807100da01ac80a815d03da206259fc17f03e11ace06480bb0042005c5ff80a483d7449407a855d03d61aca3fec0cb01761ff2480cd6100e23f3c462c20d1f69211600b8b3e901f01ac03881f102fe203c6f941ed8a3607b2407c06b00e201b4710818b01ea05048ad86eb0e5202ec00b80a5046a203c4228e5e901f01ac038806d1c42062c07a814122b61b948a3806f1ca60324010827503720b9c17a816f101d211605d8017014a08d4037807100d6394c411824d1c8a39a4105826f01ca0a52411c0bb002e0944052481f811e06e43584451804a005c26e8c028587005c011825d03b90af6306845683e30af40f8807100d611440f882bd103e0b0a40bc3af1cad204e6fa83af1be11fde73383af1cd5114673a8e73075e39e21cec06d00d6387c1d78e24858701ac7038e0c857b0b0c1da82bd00e2405440f8f4e813b090404e42c380e207c415e900d103e3d1a15ec3b3076207c40388f4b057a05643c542bd858613941d983b1080a07c41d6807100de01b48088f851b5e36ac7f2864f0332240424c845108ee190431c806101be05143f988210fee0af441141f1875a009400b839d071e11fc00b83ad004a0e740f8864f071e113c16184e500e201b423b864105dd0e760f88021002e205c42282c3102610140f8806d118a3c140cc839d1d6e0fa47aa4c4f819602ec19a82a50bc2323a1cec06b0e0a0eb458983db006e03641ce8f3b0bbe37e47048335866a313a704c06f1e62032c05d8061054a177411a8f5b04fa0f526fcc0c90042136c0b8817b1e310e7606c803700de3cc403080170046083c137839d07aa3ca411a855103c123160358e0c908b204c1d982c307b6) (q (ReplayFast.packedGroup 6 0x8a43118db119d21f643d787330f4a1f246d786450b4214ac55e4db19b4e36ac32287c90e6a36bc2d38a551ad62afa6d7ca591ad62b226d5cabd0b4e2b1a6d3ca6d1b3b169c5344d61835a21a26a2c6590caa296268fc2972066291a36ec2530512025c2ed86dc8b3f19542cf46dd8d0617dc34a85d70ad61b7406a8d03833a11da677c6530caa2b22674c6a919cf29bc5368a6914e20a5c2958d030b41227e26a889e8aeb11942ba4cdb8c5a367266bc40f20a9230e33b88c2999b038c86443df86ce0f7a65fc06720911b1e13d86c6903f183c40f47fb8b4e1fea04ec041013922de2d388b691c7188447141d580760752654c40720ad323e2618d448fc709dc3f147e181ce1f823eec0e50fb913de0cd84f6903b071440e478b80ba1e2a228c19f08a11fde0cf87f6989f1aa485c4c2586421eea2aec0650ab9304607781728f9b03643e64bff862a0c323dcc0fb0f712316046865d19d241e4673808f19b6470c66b90f919de181c2ff88c4967f197432f8175005e435c0688d8701012cd63508f5c876f159c1db48598b622162589c69d11cd1d0e02587428963067c2584b018d36427a48ec34d08ad245600e801f121308b406983d2800b156400249078972184483848f9817e0304116803107a523b620a828901a923162ac857f11052106302830a907f06ec100483d855a0b6241bc1d30b5e366241ac283040d209e016801b03c5208e31c8c18904300b432f8313215e10e40b8481f861a0c4c18b8898903b0b2c10248198376081240bc791102700341cf480f9a061912357c0e100090a4e11b8292800b0014357480383723bea400c50b1a651ffe34f86948ffb016408f47fb86d63c1a3fcc1b504f607d23e5c0eb197d1e2e1248551037a07823adc43309711c260cf812081bb037420183d48d67184c1a785378a6e00ca1f3c62507cd1ab635485e2882715ac209464983861f2a2a7d0690465150e7d7820f1189114620684b30a2d0fbe00f8116876f18042fc86070c1a42bc1cdc28304050b0e02b80a483e30d141ff80430da607b689e839e83d701441e38082830303bc86540f78b5a14f205dc6270a5223e432240618ab23e7a00ac06d002a0b0c0f8806107660e6c05d83b300da06041f48f8a81770eb40a380df076600e403680bb00de009400b81811ed60e4429d85511eca08340da828f0d8a1c0c0bf81d7166a3b02030c01503e201b403583b700d60054036806f1c2e301c07b81eb0e121e2c16183ad030238945ff83ff03da193c64789071c3209bc030806b00da01bc70b83ad004a005c1c885511c2a082c41e406187b60fbc341880101ce018434e8e2912120e760c7818d0fcd03de3c58015058607c407b839c876f05fc6f1439d80d6005403681f1167e0e746f140f78d0219ec33f806d00d61c24089806f00720ecc0c08f6b0a863d94106911901be0a3c36180f71ee2313c1cdc17f1d8103de881806d00de3dac0da826f03ee0e6c0bf8ec10d663d7c04680f70d590e763598ccc83d700540f5806d00d60b0c0c0839d0a8638521cec06d002a01ac0f583ad0f161c2416181811626114432784850c9238640378e170416209a0f5c3ad058600540c08451162601b403587090f1607c408980cb00de009400b802300720ecc7b5864f2232037c0f584910726153c29d8f65041a06d414786c50e0605fc0eb8ec1046a203c7b88237045a3dba0f5c015058601b41d983ad03022c4c03587090f1607ac3248f7083d7005403682c3076601bc8768f6a830301b41ce83b107663e1200ac1eb0f160edc0c0864f03e2050c00a8113075a12642188d1f08ad148e2708456876f060400a878b03e20eb40f58c110226032405d806b0042005c218845709c213640b880a71bc907ae00a84790a45060600a878b03e20d7c0f5864f028220841db878b0c9e00540f8814103d60eb4038806d0ff2206424c875b089e1f443c781810a3e0bbc2728d548ff3146406f81f10f16193c00a8141031603d48ad91250dfa06c419682f28d7b131421684468a4724740f843e7a15a1a220f5c01503e2009400b814103da20646d8801503e207ac1c2891c83d707c40a08015075a07b440c8025002e11e41c940158a460054037806b1caa121416181f10a4600540f583ff027e03d4030848b0316039c0f6915b1002241c89287fb1bb61bf413781b10d7a192a0f5c06b1d29005600a83ad004a005c0f5847f071d07ae1d68015004a03346d38b130a461e2c0f883db07ca0f9c1f481eb0ff205fc29182c300de01ac0308df51bd20ffc07381ed03161774714827d1bed1fe619a80cb017601ac047808b1bd630bc12582a483d700541f483ad0a4601bc03581eb011637d46f48ded03da2004248854f1bce082c3fa41eb802a0fa4291813f03e203d4161806f00d62cfc6fa8de91bda0ffc0f547f7896605c236ec07100da0b9e2fd824f8bee11da0f5c18b184906ae0c58b00808f07742a940158a460b0c0358015008e022c04688130d6638e41d78e34808f005416185230dba01ac0c5813f03e203d403081eb03563a241278345008e207a127c06b00c23a247318345008e1ac40da8e47049e211200ac2c30a461b7403580150fee062c09f81f101ea01840d58e89068a011c17387f903d6207c358817f1cc606d440988231c8d1fe63fc86a906790b9e035832f1d05) (ReplayFast.packedGroup 6 0x2a9455f8e6b1579212e216884a9cdb2a745548ab3158e2b24735c42d109633fe3128cfe9ccf18e46394e5f849203040668229012e16142c8858b0a72197c319848b0236022402f8033056a388e21e86128fdf29945368a6914ce297c5388a6b09ce0da42e0902a849f103c1e580d1019a0c5c32f87ef1c96093a617c5a70a56388c45b424f849e38ac6178e5e9a9b11dc0988498985f09341fd865f062e35fc10d8d4d0c3e30ba6a6c35f1c26399c3f882b520ee057c6a64e6795522acc564842d109642742234e5f82e2178472f4e639bd229ea72fc65f062e397a3f7cc730d3a38f2127c65f062e35fc715822920f2025c2f186a7049e0fec12880a300661fbc2a9860d0c020ad483b810708ed395621e81391aa938ee30681390221258609c8871887a04423f7c21b1c75093e1f4896104d201740f141a383e638ac04b8d87004a0d6c1a6824f10e209341248d2f19a2154c73186730fde08a4113821b20ee426415386050d2a068c0918e548fdf361c1ad8df7069a09242a98229044e086c70987ef19de08a4113821b20ee4264153861b0b0a37a4423c61b13462a9455f8ab9147e10b4296862b0b82211a3f7c21b1c262aa45368ab3159210b4273884b21321df452187ef1849398e6c3834d049a0fea438c24f03e6361c1a6835b10e2154c12883fb0ce6396c72c4871845207cc6c3801f03c621c272dc6950c0a41da438c1f31c56361c012801f049e197c18b822910e209a41f58097044e028472d80d49cbf38943414e5b9cb6068a72ec4e70fcd396e1148317044e197c10d812320ee426472082a71cab1fc472d8ce71bd22afc55e8e55147d396e5368ac714862b2472ac321118121c66bf83eb21aa09a2127c1f31b0e0d341ad8e2b0cbe086c0af8309049e09341248cd10aa621c41a6835b06b21fc41fd86790c26188c72a8d4d9c6e353272aca9d1552392456348719b0e0d6c1ac861d10e1093e0f98d8706120d341ad835904520c5c32f824f04d2395430f86130c7239661fd867319d1395e84d90aa9cab39346c34e379bd238da6bfc61d1afd394608a91889c9b007c0f14d4d9b4e3534531424f83e6361c0178171033a007c1a6835b06b238ac18b865f20f209441f58dcd049d392e35385249c9333fc6764e418d3a1a5471ec5f70d05093e10d824f0d4e1a8c71dc7f11c7535365328a6919da14ac6a6877a9c7738d46f48e3994d238de0d68aae9c6b29b4718c1ad1565093e12786829c5b37a45574e2b862e33ee3548cfa9c5315a42794e258bfa41da065c023019608ca711cd830b4107ce26d81f31a6538862f1824b0d05387e29685c10b4538760de85529c3708cc06580329c2f0e24129c1db0aa507ce12981f29943464c14b42538d4e094a3f8c6170c362a7a30ac29f0d59094e26d852483e7057c0f9861504a6328410d86dd0d52299c5598a5304361a743518ab7156a0c7c31282ff0e721fc43458df18b8237062c08ab0994308a40b6867509b60f341e7809710f23282129c61509b60f3432e82531be2086c36e473780ca370230ac1f30e6e18526a7c6551a9d385631285c10a5a203c2d14e0b8f920a5a6f1c6650f861ce43d58de290e318cc309473790e2136c1fd8737167719d42f089618aa209a2468c1a712c11cde70386750bc21cda43ec82704d121c626d83fb079a0f3c04b816d045221f443888d11c1521f6114816d09b60fec1e7809710fa0dfc1c4803310df0054437487d89b60fec33a83cd079e025c59d861b045205b426d83fb079e086c04b838110fa00ca468c389006600544684e1395322a74706c6191bd121c604b838110e1382e33a809716770e4c00b805d167637aa43ec87d1bd2222230ac2531c0e1852673cda719cd38260e182870465381e00e801b0466033c0b74df9817e02f4119802d02dd185626d83cd0cba18546f8c61f0d06092c6f84df78c621a526fac101023d37c668d8ce98bc60a242c085d68c2b0f340f984db07f6094c25a83cf0cba0e4c30a824b1a36178c2c384f28e6f09a40de81e28c2b1a0c6588615050237d230ac233005a047c39b817f0c29094e0f984b509b60f341e7865d012e0c5c0b682290d06094c650cdeb00660fec02e8b3b854209a239bcca10a36327230acc6b0a3631ba129c5f719d107ce25a815f09b60f341e7865d0436025c12883e904a6028c05081f30c2a19bc43c8deb19621b742a985270c1e1804297854f05120a1c34c82e10e6d2cde59b85c116751cde5298ab315622adc51e85c10f8a1cdc2d146dd955e35146f88ab28c2b025c32e821b0d06185430f88791bd61b726f6c2890bc51b765578d450dba2aca6f5c22702d603520f9c25103e637b46588df70aa618042978dea98f70c8c3e28c7b0d1537de10d8df29beb17dc34a85e3051245da6f9ca99153a35146f8c6190db937b604b816d045221c643880329bd3195436ec5a71bd107ce12886dd0aa614bc0e58601012e07cc01981071bd716344534de98a56353a6f3c6531bcb18943234ce980da01c423b46dd849a12d40af865d04361b74016816d020e04341198289050e33a42f14dc58c4a18a45234ce99a8a186c354869d0d46371467487d90e661e946d78de38b4217c4295830114a937166d58db10c4a18a431182e1148d1b7612686dd0bc633ac677866f0c36057c10d80970d521a8c6b0803320d2)))) (q (q (ReplayFast.packedGroup 6 0x167c30f8ce90d3a34ac2568e5a99d3167c01f858b19d22a742c0858b04361fc4542824f153533a62cf8e150c3e3b9c5598eed035a29b414f8ee519d13bb630f8ee715661aa47664ee78d4e135c6954e158b3e086c01f8e149dcb103c2f14e159c2a3b8e2d4861b049e160448e8ac29c2b2a4c5488e151dbb16045464e63888205b425c459f862e398c76d859e87bf10741ef4edb8d52197c7208695095a2ffe3028bfe8b3f398c10d803f062e33bc14f8e130c36167c7068a8f06d616b43ef876107c2026413481cf20c9167e30d8abb0b3e16fc30a4e63843600fc7318e5f1db502ee1b580ba9db72c4c7098e910c363a4c7068a8f15820dac768c5ad01753b0631d86949d272a2c55d8ab9049f16a41274d759aea1132731c21b007e0c5c32f8cef1c26186c7608d7f09ae121c731848b1c263a4c71a4ecd835a29b2749c61b1d2637a43ef8a8b18ee1dcc1b2844c9d8300fc10d8e911c26186c74f8ebd95762b2475e8a8e9d3f186c74f4ebf8cbe0ab46e74e859d0a2b2275ec5ad1bcd3a7e7498de91d3b379c55f459f9d26167a74cc35308160f4a749c5a91c1a2a2a731ce6314fd3a4655e8e0d158d3a3e20785d69083210434a4e8d8b4e1eba681c15f09491f6e54a8a9914c628e454b8a9f153a2a8427385a706421f6a3c6c5bf1bf100fe3c68e8d007e0c5c0688d8706b241e4185830f0c0a340a746c317007e0c3c18b803f0f1a3a2e0b88e89856a0c2a483cd2f1c360764130478d807e136c483878c9cb334bc13081cf1c93195429585a71ac3418c29f4907862e1a9c7038d2a8f1b00fc18b8097079e0f3426d890702da05ac3c68d61061538de2d38de69c4329c46d38de714dd358618b82b31ac2386e6978033014609923c6c4db062e197c3c68e078bfa0c2a6fcc6550a56169c75e4df39116383443f4deb8a5e36c631e861299cf02f467348cb865e1a1c4654d2b8cbe34aa625c03f09c2005c6f1864d189636c46f58d49070a33ca6f5c03f1bd633da6d7c65b1b5d37ae23e803e9b63025c0e5835b1c3525e60d681a512f133de00b90790c9a38240d184e1019a312c23f8de3086223640e585a308f6164a48ec6170caa353c3de85e719ed19361148097002e03346f184370c99236604b8033022e2472326c0170c9a13841148de3019a11fc46c8db09bc713841c380a307f536c608b809708ae0d3401988d9856a41da326c229002e033404b864d086e23626d7c6390c25236671580170c9a197c18b80cd043636bc46c4ce782e203040178d8691b3138431086830d4e35fc72088d902d238dc6734daf8452138404b838508ae0404019835b0aa633ce12883fa91b31384310868310fb1a9c71a477b88fe045a326c01b003e05c40688d8682d3185c30c8abc819713841be8cf30202115a00bc43309c212e400b83cd1bf2032c326802d02d2040411990ef08ae0a241c283e90bc619d443e464d89c21974310878d086612e400b80971c0e1dec0af83cf0436386c0e581bd20d2352432686a70d462362326c43309c212e400b8e07079e188432e80971c3641a40de81cb1a921e343bd815f0436149432688d98c46351471a8e0d157a185c6d88de28ef7138421984b9002e0f3c32e8e0711b200b43bd48d98c42025c70d863920d1234e34e8d1a802f0f341e7865d09c2188404b831702da1a0c00b8ca0917b005446c40178866005c679865d09c218843c686a7117a00540d688d2917b005445e4d619ac221e246ac01511a933ce270837d08ae124c08b4ca182da08a42708deb006602841c383fa989700b4017823301a6361a617c02f003e047259dd0ab1589033601280cc8eff169c679470582be33b236ec2f319f91a2e31683210d1503360668d868b4718f42bf41f38c761a620d1c40f0512328201fc1a303e600fc2d142139996129a01fc6dd007e034c1408d8706b60d342a982511cb100fe2c6861f1c1241e41ed8235046600740168031039606f408f8d870aa6030420783e507d2021459d85e304961a0c38287410e9e44ec62586e70dde084c01f80dc8dbb1b743bdc233051233aa36ec69d0cb6187c01881cb037a361c2a9840f07ca38822d1ce09043637cc30d86dd1d1239246178de914aa2a9455f816519da1dec3bf87ab0e72387c17f83010f8a2ae418f85f1054e28fc31f8a690b460b64170868705c632c408d8c771e3530be52c8aa9185e05943bf87391b5e369c67dc31919f53a2630d8d450fb21dd46178de91bc629540b28aa4985f29646178aa89c93186c6a2869d162639246f48a55157a2a9455c8165085a14b43138ced0ef21dec3da87ab0552168c51f85bf1eb9392652c8ac715522b040b286271c9130be0b28cec8dbb1a8c36e87ef850237b236ec6a31cbe086c6f9861b046600740188d87081e178c2c28591049a0a7c1c9905b0fde1b747188de9185e29545528ab9063e139c2e090249cbf1a6c6fb4ca1846600c46c347ed99421fb23d6c42d0caa14b43158e1f0f521eb43da877d054e397c6764e87833a041c0b84e858642290a737d1930c9539b67868d869cbf057c83b4e2d8916046a708c0771c2130be55f8aa1185e2a0a6a6d03b1c05093e2968d4e834707cc83c821b034603441e5840f049e19cc33c84df07d60f942f182491cbe399c7368e2d0aa61634306860f0c0235340b890769c5b1fc47098e2d1bd2) (q (ReplayFast.packedGroup 6 0x1ea43d587971fe220dc7f3899a9fe3186c54584d10f853fa62da85b30caa3fa42e08feb951a3f9c55c4fe98caa2a4c55f8fe789a23bea74fc5b50b6616dc4f289dd13da14ac1b58e9f06d6161477989ea9d3f16dc2d989e50a5616d44ee85a51f0a166c74f87a88397234c0e54fe58a52189c8224fe19bf23dfa7e3c5a70b5627922cfc65509a6186c2cf8a6f1b4e29ac76dc7af0f9242aa2cfc4d30b3e186c32a84d30b561ebc3e48eda9483189c5204edb8c9637aa2cfc65513d627944f389d50b4e3e020e5c1cb09b6392c7e3858b1db6167c4ef8cef153a2a8454b8a9f0b56189411f4fc79db6167c7f089df153a2a8454c8fc70b5620cc3c985850f4a3d6454d4fe19542277c54e8a99153e0a5c3e4879510663f1e0e9899c9f6316bc2678de69f5f2adc56584cb1f5d3b6e0e584db1c96167c7d88edb1f6a3f1c7db4dc19eb237027e3cfc71f9f162c5634fc799de134c30d85ab0f861eac7ac8fc18b1616045614fb78b1627aa7dac58b15953ec62cf81cb09b63b6c269861f1036186c7da8faf1e9e06b47d88ab29f5f33bc30d89ed159216ac3de91931f5d3ed6269861b14e227645368fb18b56379a7d7d0ab0b022b127d5c64121f93ea630d90b49db7167c76d4fa5823631f276dccef1db627a47d28ac89f4f40cc5214fa5957616bc269861b0f7a1e5c7988ac7134e20dc8cb4f9fa15640cc5204f89959617045614edb99de3b6a77bcef714e13d7e2d3861b1bd237e43de821b0f2e31e453885c114d6161c45b8a5e9db73b6c7af85a709a63e1e30d8df90f7a1e5c7c48f869f2f06b47c9c1a512853e262c3861b1c9222dc7c481d313313e264f5859113b53e1e7c28f870b822b0c2c888b714f93e1e562883713553e1688a89ec9ebf169c269861b1e771ef43cb8f3b0b0e379c45b8a829e77186c26985a70f7a464c6f38b3a9e63134c30d8de69db7134c30d8abf13ca16ac3e187ab1eb22ae4798864309a6186c55f8abd13ca18942d586468f1b18c434841cb8b3e072c76d869d1ebe3cec7608b1313be2a1454e8a99153628e42d584d50caa18647c0878d153d3e0631786190c8d3d7e0238f5e9e77072c2cf8b131e761d7276dc3151db51d762698a8f13d2285455d8ac106d6026c29483e11d3e1d7279dcb131eea12d4269861b16261a747bc8f3b1eff195455c8abd0a5a1f0c31887ab0d2216fc2cd4f7995222a2c3c6c6310f1a1a427bac4b50caa134c30d87af0f923dc479d90ab15713dc68558a8c817727944ee80bb13cd072e0e58e1389a6384a7afcf5307a5072e0e58a9d0396167c7af85810b162a847b7c6551e8e2a6c3f88e9c9ebf072c2cf8f5e9ed716fc2f14f5f9ebe2a8454c8a9f0c323da66fc85c10b0a2a6a7b2c65510c93d8e30b8de49ebf185c25a8655150a2a8454c852b1bf21ef42e0879715363ce6450858714e93bee1b585a90c361f7c3de8de90ec21e5c1f0823d0ff5072e2cf81cb0c3633bc54789e90b62026c48a87df0ec20f841b2858d14fd3a763e187ab1eb1284e0608f38896b169c50941cb8396167c74e804707a612d477d80c10c3e206c7a98f390d4e3d6e5378deb835a2ad225acf470caa186c25a87df0ec2379c6f544b5896a3bee3408efa808f00c400f80469ea7034c0608f349bd72a4c04d83e106ca163454144b58c3e206c4f689d91e8e187c32a861b0cbe1f0c3d58f531a6612d41828f591bd6279a7acc52d0b82166a7a9c65f0d063d463538f4f835a278a7a3c5ab0b52277274ece9d0b3e3c1c32a8f471c2b14ac78386550c361ef43cb8e151e970dac07b4e1595262a442c28e149e8f186c55e8a8b13ca026c3ef876107c20d942c88a7a9d3b3c1c7a2861b1d393d1679d89099e0e19544844f3b86d614ac32a861b0f7a3a7e3cb80f69213186c5498e150f7a1e5c2c388b714e5072e0e589091c271354542490989a6072e2cf821b1212072c74f8e129d2737a47498f318b0a2af25e5c31514530ab41864a15945216bc2d68a14945328a42d88bca942716ac2d48a129d3f167c74f89090396086c7984f398d46034c79ac2a51dc93cc630d8cef1d2224546f485851d253a7e2cf89090396086c74f49158c362452484c02d005e242274fccef0c363a7c48ac9e915762a3c2d8836b01361f7c3b083e0839724540e58031008f0d6c1a6804683970f4c83381cb037a3cbe2a9858d071d3c6e130852b039e41122cfc59f099e3c6c2cf84c11c962a5a78dc4d30b3d3c5626984cf09aa2eba487c5bf121d3c1602a80a69d7b13545d9459f862e197c2cf8ebd1afe3bee256830e9d7b0c5c2cf8f051d7a2a7401f8ebd062e167c77d865514c61fc45428aa10b521f0c3cc81ad152e3b9c30f8a990a5637e445085c114ea161c54d4ebd862e167c75e8f058d3a210277cc7c921b6166c2df86969d7b00fc77c8f0515663b9c30f8ebc9e0b0c5c2cf8f051c0e3b9a783c5a90b4e2a2a782cef9007e195430d8ab5156e2a242d48de49df300fc2cf8ef9062e3bec7664ef9862e167c01f8efb1df13c0605f80d305360f4c132801f014d3bee354829f1dca098413283d300aa00c405380bf0c2a455c2eb4ef9807e06b45378a7114c216a431286550c36191a77bc5c114d53bd618b830a9d7b2b1c30d8ebc9de703dc82182968ee71dcc2264eed839e02641334e5b9ae6382a70aca8b151a33a62e08df88b3f) (ReplayFast.packedGroup 6 0x8b2744ca951542277c54b8a9b0b563a2230ac5b31a7e0f5c2078615008d1d762d587ae8d831d7401f891502fa02ec54a87f1153e2a8454c86c1152e130c71b475d807e24540be80bb1a7e103c3ae4e8989ce072a3aecdf70caa2a7c5508a991e0e1d726fbc5b70c2937a684282968c8f19543234d03855a0c4a67fc09707963a240194a138b4e3e3445a459f8c7a387201fc17d01762a7c01f86a70b3e284a5efc5bf19d5284e01f86a702fa02ec5ef8a990b66284c4234bdf807e112c295817d154202ec54f87f1152a2a142638ce91536161c53a87db86ce3bca01fc17d153e02ec01f869d0b3f2c4c54d859f19fe2a622cfc52d0b4e3be4855403f817605f454a8a9709862a84273859f0b662f7c01f89df0b561f6a5efca850b521f6e2c081cb1535167e0be8a9701762a5455084e709861fc432a8a990b4e37a43ed87df04360ab43be8d030625072e7ac90dd0d1105f605d817d0d3a245467f817d0d3a37dc749844b017605f4589869d1d82072c749859f17be3902771c5af0f5d39065548abb13d22b1c5608a430cae16bc7c04cff908e0c5c2cf8d3f07ae0344639802f0c0a05c418649158d3a02ec48a86970b3e33fa0e5c1cb08963902763c369116a1e6e763879a9c8305f405d8d3f081e2b6c0e548478b66211a0e5c17d03963b8c2d9861f103613047204ee3839616cc0be869d01763a4c2cf88469c8316cc34e80bb122a1a5c01f8cff881e34fa0e5c17d0d3a37dc0e5459f8b6a197c18b8cff1c81072e05d817d1d26072c771859f122b1a7418a86971082103c2ea89151b0d167e05d817d1d26072c771869d1d822c4c2cf4ee38b6a00fa749c17d0176399c69f4e57a0c622d20bec0bb02fa19fc2db85b51a7e0f5c0698031045a03440178d1e87bf16441ef4e1d840215fa1efcabb15662a3c56083df14fd38562998e1c97bf13142658bde9bcb0da42234cff898200fa509c61f0d4e0c5c69584df1a7e0f5c0688ee5005e0d6c1a68d1f0492154a344c5c10c561a22484c42d1f5121f60e99044839713142658aa282fb02ec0e5817d1212011c1eb85810b1621f43608ac915522b1c5598ac11cae212a43ec0471b0e21f47a94915806208b2484c1cb017605f4269861b155233bc5648abb13d224542d787d90eea212c559844b89be392a0bec1cb09a602ec18b803f1a7e0f5c068840f005e0d6c1a686151a3e05f42a9824910fa3b920bec0bb0396134c01f8ac90ca6134c30d8aa9151e2aec21685ad06d61ef43ec87c30ede1dd43af844b19da05f41f04847808e3d4c6c346c18d521b023d6c02d04591e5e33a8f348e0b04544a646c189be14920e5c4d301761b040e5803f0f2e1c1432a8f868e0b02ec36081cb09a600fc3cb86550c361ef43ec876f0eea1e946f2858b0e091e5e2d58fb71f8d1c162c08acb1eb22b0a0e5c0971a7e0f5c06980d1081e00bc0b881cb062a185484a41cb9a7e0f5c01780d109a6186c0e587050a763852382cd3f07ae1e5c32a87d90e0a1e943d64797808e284c55e470587ae00bc69f80d1062e347c10d8e93049e3f02360c4d3017624241968315108e00fc67f8ee30a56195430d8de91ebe1ef43ec821b0f2e1dd445b86c10c4a3ce42c38efb14ee1c148384f398c3619543de91931f3d1b0630d87d90eea2ab4523842d19da18a4360815f054e41c2771c0bb1212211c269803f19fe195430d87bd0fb2464c3b787751bca160459dc297167533fe2d58fc713da187c40d84df19fe3b8a423c3150caa134c83c8d3f07ae034c068840f006200bc1ad8615045a05c47a3804718f241c410082a70c0a15fc7a2884692131954269861b1212169c79d4efb8c360a9c3da842d0b0e29da771c9e11096278a76ec5871505347e0b8830e92131954269861b0176242401f8d1f0f7a1f643b787750f4a37940238d871ea616043538edd1eb22a9c4258ab09dbb011c6c38f530d4e190c7d74de589a62a9455f842d10962abc2428c770891347e2d58fc713b2011c6c38f511ea5242632a84d30c3634fc1eb80d1005e072c48480470fb21f0c5528abf151627943ba875f0136212c1f08aaf06ca120453d49099a7e03441eb802f039605c426986430caa186c3de87d923261e943d689091a3e0ab4188821b1dc5242632a861b1bca2afa3d6ca9315163d6476e41cb82e2186c2d48f071e8e2a4c5438581062e2a343d6821b061d02ee0e585a50ce216cc2da80bb12123b046fb8a9d162619545428a99153628e454f84d51f0124260e585b70b6a02ec2d985a519de2a1454e8aa1153213543ae8a9f0b662a6430c8f6915391d762958619150a13543218f6f0f7a1e5c79c40bb839616d42d985b712122c4c05d875c997716d465d85b70cfe19c404b86971082103c2ea88f901a902ee0e5890909a619543388b130c3616d42d985b70b4a02ec3d787c91eea3bec7b88f789eeb134c30d8f751efd02ee2698b130c3616cc2db86710b4a02ec4f586310d223f862df8fe0817716dc2d985b51626169405d4909839624242da85b30b6e24562698cef12291dce3b9879a9fcf007447d4e9f9336074c72449099fd23a7c32a81cb1fd63f9c2da85b309a624227f5c5b50b662a2c04d85b50b662a2c26885a51fe21d7c1f083650b0e29ea7f4cfe91d3f3a7c0e54fe98caa072c2da85b31fd6072c7f486550b6a16cc2d2852d0b36))) (q (ReplayFast.packedGroup 6 0x30483c858d0aa6011c53f81f90f2e2b222cfc0171566032c55484c3086e0f5c05d859f07bf2b1c2c283de8b3f005c065843707ae02ec0188d3f01a62acc1ad840f20f200fc3218aa909861be42cf8e408f2f10742739029205a0ec474d4047869a16dc1ad855301a21a746398ee50c0a09240234437802e00fc5ef8e34819700fc23c8437007e136421984b902d6057c00b862101961e5c40d85a50b6e16cc65d8a8f19d227a40b48cef1d251e5e00b8e348c8f16dc69540cb91a6005c01f843309b212e406588d5079a0f3c73180970f2e2acc32383e90fb627a45648abb158e05a47d847db8b6a05ac18b8d2f19420992323c03f09b2398c21985b50c8d1e5e21984d90b6a0e14323c64708ad1be632f877a886f11f401f4017807e11f401f8017019a10dc248c4dd09221be41eb8031005e007c1ac88d8886f005c3cb8d3f1cce10da023c02f0b66011c0b88310886f005c3cb83d706b60d640188d3f081e034c21b9079007e18845558a91156a2b2c2d484e703961f6c5614797886e2ad401f8bdf035a29ba326c4cf09922f8221bc017086e34fc733864c8def2a242638aa28c9b005c21b864d1a7e034c1eb840f1bee0c5401780d1012e05c484a464d807e211c00b84370dee193429585a7062e0f5c0178d3f01a2185c5e489068c9b005c21b8d3f07ae00bc37b864d062e034468f8ef304362472326c6631782312c31285810c9a203c7ac46f7802e1e5c21bc017086e00b40188d8701a21bdc18b82291a3d193655884c3154d10de01f8097002e03342da86f71bc610dc27083170df22f243268cff1b0e00bc23f88d898972a942618aae8def00fc5ef80170df2195437b8fc717922f8e30b8cd89793133c2648aa297832f2426184cd17812f7e31085b509c2206a5e4cbc9098e2f8a28fc41d0a3d241e68f821b1a9d21a630b8e36908f137472547db9d7e167a3cbc3d7006234fc069822d005e03440608d1f0cfe1e5a3bdc2ad11c51be62708e4a8def13842da8847070a011c33a83fb1b0e034c06080d11c2a029400d8d1e802f195401f86210866136425c815f002e206c2d285b70b6616d437b8169152227ac26a8e928def005c37b803f0866136425c816b0c42206c65d85b50b6616dc2d2815f0caa1dec43486f9007e188426c881b0b6e16cc2da8655086612e40af85a50dee1dec295847b13ba1f6c4ed46f9807e195421984d90972057c310881b0b4a16dc2d985b50dee1dec30b87c30cca1d7c37c8e1b1d3d21a62db89ed0c2e39240e989aa8ef7185c67b8a8b0f8619943af86f91b4d1bde26a803f0866136425c816b0c42206c2da85b3122a14ac65d85b70b4a2a4c4ee86250c8a1f243ca853f03a6266a00bc0171c4200fa323c3fb00a61dea0c2c4cf16d5005e323803f002e13642c086631c96133c55888690a5a1f2486d8f590b362f7c55b40178c8e00fc72c80170caa185c3ef86f7070a10cc26c8457022612e42d9815f030a02641fd4869a1562ac200bc6471cb216ac00b83cd079e16cc01f843309b212e40b58e63012e21a44ec8c4b062e241a00bce59002e191a37ac69d0d29005e01f83850b0210cc26c8457022612e42d9815f002e16ac4f390ab0f9206b437a89e3030a026482d4017807e10cc26c84b901960f341e785b302d6398c04b8317002e21bc4834bd18c4a189c5e84e59807e10cc26c84b91c96185c323815f1de639642d986550c421f7c3ec86f70ec21e947448d2b0d3a29c47ac8ef98b0229aa72cc6550fbe1f6437b87610f4a3be40d68e589df316cc3108d2b0d3a06b46e08ab69de716a4773ca611d2306b45444647807e191c710c4d914de392c6f546478c8e388401f8663099e3a4426c8e4b13c63b9c4698ab69dcf14ac14b87c90f2a14fc0e989a09d271f7c04d86f70ec2369a710c6471f8e00fc7498a690c2e37e42df8ceb1c41032e2da837d0196115c02983fa9d27185c26c86550f7a464c0d68e911bf216fc6758e4b052e2ada748c479155d3a265308e1b13b139664f18a891c37026c6d3c3e1030a0d7c089845699ef2a2c04d89e48c8f00fc31085b71dce369c323888f899e2ad2323cda70c8e0f341e785b7007e136421984b902d6398c04b8cf7062e16dc4478e1a9b4f191c01f84d9086612e46d38663079a0f3c04b84cf0b6e13643108d2b0d3a3b9c18b816b10f22adc5578ca11d11369e32385b7007e136421984b902d633dc1e685b709b21884695869d062e025c72c88691b4e29c45348e899a5e189478d4e598b6e188430b83cd1dce0c5c04b81ad10f239645574e2b862e367a70dce1b05663bd2706c4d5099e2f1a360c4cf0d812d4626784d516a11b0626a8bc28c8f3a642db803f09b21884695869d1dce0c5c0b48ce90c8e3a4455e821b1bf23c0477a85bf1f12181430782b3055a3872323c03f0c4216dc26c8d2b0d3a1b040b486250c4216dc7738ce91e0e191a674c4cf09aa2a2248ac4d515151de626c843300ba016422b46c19e0e05a474c83170b6e19545498acb157e13546fc8e0d0b7e086c7808ef50c0a183c15982ad1c3a291c7c08ac482fb1de4647815f061902ee2d98046807f05f454e803f0b1600fc2c2817d007e1a8c05d8a9509922a642d386190c862a6c3608fe119d51b0630c8ce9154100fe0be80bb007e2454360861f0b66206c30a8e2b09be16047444e159c2a) (q (ReplayFast.packedGroup 6 0x5e40bf8ece9e173a9c0bd8f0a9d9705e47655149947e074c4ea51238076448a89cc03b00f544ce103820305a242ba898cf75022d08ae834822aa25f10347c7512d8386052237dc2710df5449e2b38612a247084403c46e9967e1ba2890c03700f5447615482fc9dfb067c0b74e199dfa38647004f81806200bc7c050d1811e09b411b90d0a237070c143820096db013408e497f92fe2db40d3896692ff06b40d2897ea22b0edc83d85528593019403382c88db716dc36d51078516081a400c4d9100135760708d5d00f9441608a844c9e23186478885e70bca35821e8c40d07a143f626487aea1f3185c26a8de6a0cf14ac3cc87ab20ce14fa66cc61709aa336287ac05d20211abe13786ae95f3018c57c4b0983322c22879c095050e0352095c19902553bf60a381451df91d6e26c875aa1db038403e4f7b85720bba73dcf7b028a39ea875c2a9058921e60af87c49017202c0d38878a1c710e42858476a1bf0aa418e82c4a0cf385c0e7821b04c13d4630782e0857b0af42a94c038282300a744c69d1ea1166e2d3859a9c2f169c744477b8cb61dea6a4c5bd1c2d22d62d388b481b716e46a4409d81b6027277fc4d71dfd2086329906685670acc4104ad180ca4482452c08d15a10fd603288a487e70fd433e83f2999b0ed401e807a998b051466683b320d6049c00880031989429e02790a69dc718647714d758c3635d234fc69f0a02149286ec4c70f7943568418118a193013404147db8d260a243ed830f021a05c2693c5d31a4d43162828c72a173014486050b58126025c25e50ad82720b727f0cfb11fc124263088d528def242437b41f3898a07ca850c31f149538660a381411c31253e18f894ea13f080c16b4b0396062de284dc5332019386e3208e1aa1333eac2f1509784ce09a414d8232848708741214eff89f234ca701ceff225a380a842c48505e541b61c283faa0cf196452e506586f610d422b4b558b6216ac5aa4acfa0862b3a711c63d1c454176049809520e140362d9900ca023025c80850438cba410a82bc31f05f9415605c80c50549412616c8cf705e5410e7d888c98872232281dc5c5097540b605d83d2a053034c814502b819e43d2610cfab184140a606082a4a04b02ec6c35021833a041c09e4ce5805a3392808c34d0065403600e80311e5d402e14f8268a00f3fac4f5500385b2054c170500188220eaa581cb45063a2c0a7ffc3cf07e13fee6d384bc9ff33b9469f4ff78c4a437c14b4b118c7e3ec43094ad995b22c427f8c31f159939967328e3f220a3eb24e2c9c50d7a27227f5ca5b043a2b1a7f4c45908c207027f0c6411c453ec61578fb099a301bc6684fc1859a184a7dbc46908ba184a7d5c0bf0182175a732cfab1cc93ec615880329f5f0a2c1014dfb80ce37ea77bc2f307b12c46588832315c92ce677b8a6c966f2cdc59c4fab8422082c7274f9f8c8210f415886129f1b04d416b4f898c82184416c4d599ab212627c3c31f05f5257618e895c9ccb3f348828e649f030adc1a74f7f80b6047256cc321063e2b627bcc13b1aa93dd608181050c253dc621d835c97cf272c0f78be699a301b416b43cba0ba33441e5905e9edf0da472b459b8a56166a7b4c32106613d4e1b58f529ebf14045894de3a37610925eacde30fb12efe5df84c5098e2ed25dfcbd509a22efa7acc4e51c953d4e1b48b86905f0d9c4174f4786d63d1a7a8c5d50d253d1e1b48b7c8fb71f6c1854f458a5a1672665c59b199612923c6c655098e1e3229bc63d0c2614d629a85369e770ddc22b44a38be6128a380c7690e0121f629585a710f93ce607380fc9e6b16d41fd4f1b8b5e169c5174f0781d2108a780c69d0d253bee34e8f5c815309b40544ef381d209cc8674ebf8d3a428274fd0db0efd2c3e58787929a33025c68c4e9b856a0c32749c5b51afd3a26295859c9caf195472b4e6783a62482731c3690d7928560f7855e896b12d450a4e498c3239223fdc6550c36418c3fd4e5980a604723cbc65f0f2d032e2df84e50195390614488229c6f16fc5804e358c2e379a710c40d1a7d386e21d86129bc71dd42514db98cae19545de4bf18ca619545f84da7881a0f4a6a7c1bd101d347e1718d46976718e44664a1da10a1912506ca0d0b6216a450e4a0d976616ac506491d9e8e24744f44cff885a1eda67bc13515a932ee216903e99430074018838e989717a47d44bff8c3e3eaa0fcc65503f12f1621690c494232f142d485ab14212f165e285b1144d2f963138ac497c323541854bc18c4a18a43138afe9463195c32a8aa8923b16c45474909899a130c5434907861a0c3c04a88d491b3024c04a830e91ab0acc15a80328fe70c3c18680950c0a1fca423cbff1199203e140822c8fe71a8484a830f0fb70a24349479786162264309478d8fb21dd481f477b8c3e16cc3f9459f870a0d341e94491892216a42d58a18892328c42d88bd2886f14b42e08db887bf1924187435b838207720fcc6530cae2f920f9c657121103361a683d681971a6c3c64047807e032c06684910196005c21b8aa91566130c02383df002e10dc5478047157616b40658d3f081e167c6fb8ab31552130c32b83d706b600fc0fc8ac9162607cc5608f81148507e630b8a6d0c4a139c34284c30cbe1a343bd8e84808f167c2db8017086e2a3c55980cb15520f5c1a6835b1a7e) (ReplayFast.packedGroup 6 0x31f4657c05b023d319e369861f0c42095c682805718ce328e1a6917e98cf095c68547f787860e32369c29f007a1b4c12b8d0f076a328c03d86cd1a16095c687812d0c421da43f08d13081a319c69f80a3023e1fdc63e817919a5319e2598c6719a5328e30e8ca298cf18840bc8c7d1073014c08f46d3853e00f41af812d0cf216dc1fd86d318d631341da82490d8e230c03d86cd0ed21f846378da718cd1b4e096829f046a1b4c1da83b11b7e3a646e546d3807a187441c8d0f00861b4c8af807b194704fc36e4839807a1884363807b0d8a05fc36887fd00863272363c621027e051c71991c483af460c8e2412f8c3e19ec15085b71a5e43bc04890f0825b187414f812d025e0564179412f825a1884097813f023504be09680ff0202337c30f882719fa04bc016829b197217dc2fe82db1aee0804690820d036a1b1a096c02d0bee17f430e829b053e04b417981d7107232e416d8d77040224d415f8d209073187414f812d05e64714083836182f2337a0ebc12f053e04b40a391c4825b0a6c01681d70bfa17ec09681110bee0a7c30e812f00e6057417582e10406067c33c866f0c4214942b98d59053600b40eb85fd025a17dc14f861d025e01cc0ae82eb05c2161c10141d78262187c4138021004e34bc0eb85f70bf6342c206840b08ed075e079861f025e0a6c01080271a5e037c09f802f003600b431091d503ae0e4c1fe861f0c3a17742c9836110721b0c89c828f199a0ecc69485731b4920e630e861f0b2615541fe91110e9220e465183a90aaa17e42fb8e1d057204940598199032e172c3f38caf076636f2657c61d1501328e2aa8db71a7a331c2b98dc69073440c888820d194641d46d043618aaa333c660918f199a15cc3618caf2206083483a41d7825e00ec1fe80f3005e006c016861f0c420a6c11a83ad077a01ec36186c50d9a4444881876908460f6c1ca85dd0b0e080c0eb8ccf198632bc2ac918e83af075c4808d39081a34c20ebc7030076018c310820d036a075c6e88da506d60d8441c86b09ba324040308ddd081a37428eac12f01e600840138d2f01be04fc66491d50d8644444808dd5081a372a8eac12f005e006c30f861d0c4244e414783ad1a6a0e4c2c985731b5a473e1d88dbea38b18741798c88825f006c1508c9b025d46f62448084825f04bc61846eb87860e4a097c29f0542006c8e191cd025e301c15c861f104e303c09f80f3005e187431091bd075a0e4c2c985dd03160494613855518721bac1d790e1185215cc609827d036a07f28dec29f054247148de51cd8c3a0bac60f51c58036470c0ac8c1ea37b0a7c150801b23860a6c8de802f0042009c2fe85fb185a103482f80d5096604b408851bd9802006c8e1813f186a1f843b291252379470e88090c6a37b03cc0bc91bd19be041c4808cb8a37b187417982eb057204bc2ae815b180d46ee8dd8422a25f422c83d8266a18f18741798c1e918700c400f88c2a08f015c823505d8cf2187c310838d00ba0fdc1a68392a0770fec6d28e991b5126de310813f02360bcc0a38c8892a3376c1fa894f80220e7a493c94f12a1249649281a7034a26da492c927035a24927f8c10d02dd3e461908ff09e2f03bc784c15b011136c60778c2b80a20212254c0ef01110f961f284a9225d2ec626984d517611e362d4878c908710c46d8430f812e0254049830f06261a0430884bc904b2094863884291e710b408a844891d3087404b8091012a237e04d8eea91b7134c26a84cf11b621dc47446d7812e024404986d71856025c04880930dae3c5a458c6570cb222c246ec8f311be130c46e48f3898e133447940c78cba031c0618097012640ea6fcc27715a108f611e82391e4123f618a905c91cb18646fc43e381360f8a45fc1451ee520a64148f0891770ab482e4311812a024c15683108a3b147445f485d917623f44728f9110b946e604a80931a0546d622a8392a3671d648a851af812a024c18a830e897f10e425f51a9806200bc15b4d7f8b6e35fa8d3c6550b5213543d74b27899e134c5934efd805e10fc6708efd096d468e2678b5a8dc7196c3714b65899e13245b24907806605b448342538b760e2c12951a181da029a8cfc50b0d2d467626787aea32f465c54f51998766341a8cbc36b1521463e6648cc31982038c663518d8bfa19ec01480950032024482e88c3029935b607180e11ad9462655e89a903a627aa8c2c9a1155e074c4f14bf780ba2fdc1c9518382fe316a608c67b0cee0f04608874304c907de00981f6a3030284134517f87d20e528bec529109145ee0718ccca2f3011c25b4e578b4e395a8bbc51318e5411e30f8621160d332e31f82e08427332c82385ef0425332e2d484c7199528563178a14a2eb0c242588796a2e7074c419517186b212bc6c3516d99c21c2638484b69ae735cc6a0516b80a602b27f0cfe10065459e31c85150d291afe191862921d61afc14b4e5b86ca13442d68e5aa2c7067c18650eb83de43aa8b0c06301c209b42a0515d88ba3c3a8acc6210cba1364341515389ce1582765c4d702e12c3e262842d0a560dac58780f685f70c8c15482fa9d8b186c49f41058202041425c4b7382fe3b2a586c17f02f23b120fdc27b03f52b865b98b0d06462b82002c407000945460c680e70dc1453e1448232a1bf18bc0f790dea297186c26987ae9d9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6de232845b0c2506ce2358471215d04be096895d12cd04b6493895481eb2b6458140b79f62354a053c929022a277a025c69d22cd011632b86591661010e7aa83dd1d6900fe01881c7201a0e52011c023025a188414f803f05724734021829f0c3a00fc15c82eb1912460c14f803f0572008c8e682a1009607fa01fc023053e08d401f806f016e01148638c31180e04fc073818b036630040bf80f50aba308c5fd86e5049a095c8a38c17181e06dc05387e307fa1004605812f033e30d20d9c5f70bfa02dc14f8023008a4734863815905b501160968621008600fc0eb829f03aa02dc33d85b7043e446c47d8cb919fa32241338d430366019407a855d008a1d0c04786e5077e0f143588d7d068a35ea10fc29f03aa02dc2fb85fd05b507fe8de91c283af013c0eb40b780460a8414f80b703fd075e30f821e807f008c14f803f18260754690403f807e075c14f802303ff431c09a91cc83af00fc150829f016f02dc0a881d51232075a0eac61d03a9052e5928c62807f00fc011861d053e052c17981ff17f605fc0ac8c0083ff0a7c30e803f029607560ad82f28297008c09685f70bfa188414f82dd239a316c0bf8c890087055c5b6403f807e008c2fb85fd053e0b7402191cc807f052c12685dd007e008c30e829f05e60d840ff81d486c304fc6038c171862023c07384030e6d07fe0258c1083ab04fc01f861f0bf217dc30e857f0b2605641e48c07182e30c4600818b011e039c20180f515a1052e2ee80231872010e1e48742807f09d413e8d568047052c047803f0c3a0a7c1798153027e010c011803b00c6037c0ea8cbd031a09dc2ee8cc9199e100c8a0915f00f633341d683b31982411c66141d581be052c14f861d007e0bcc0ac813f0086062c0ea8c8d04ee023c03185dd193a3294201914122be3334648829b193107560c580df0046052c0db808f0bfa17dc14f861d007e0bac179815305c201bc15c813f0086024401d8063025a187c07a855d0dca41ac35886c9068601ec1d685930bba07fc2b9803300ae07546cd8dd91b7e101c05341d5999a0ecc6d2414b8bfa17dc14f861d007e0bac179815305c2056415c813f00860934011803b0c3e32cc642855d01be41ac364807b075a164c2b98d510766352a053c08f1bf100fe021812d0c4200fc41c8c88807f00fc039811302ba01b40538679007e04fc021824d0046018c3378d4301be361429281a1025e0ff420a84111b1a35f40ea83b30d8644e201fc621025a010c72c829f238a008c1b080a70a3219e433782a11b0a14940cf803f002a13fc097403f828e037c89c86cd0ed210a41ed803e814f010c011812d0c3a188414f80df014e39648e2814709320eb46c2913902961b3488887690d8e1f846c446c788c6300c65c414b80761d8c36180df0c3a188424c83ad00f61f840a28d8908c632e2053c0df0046010c1268d4300c604fc053820d1a4217740378d851b1a100c0ea86c3227233341d683b3029635ea0eac279011e1e440c3818f025e36242068d80814f04fc06f8023008600ec09682a100f21b343b4803f07b6029c6bd829b1b01052e8238d7c814f17746c28d8d076a2bd201fc6790c4217ec053801f007e3602021c02300760a7c0ea86c701c61c0c03d86c32222010c62d86dd0c3a0bac0a582b9187e054c2ae8c448297187417582b90dba052c4298c4480871b1c07181d5004600ec381807b0d8a1b4411a90bd00860f6c383829f0e06075411a86d30d8e038c011803b00f61b1436880430d864444096861d0c420bac15c817f0fee047c0a5805b1982214e0c581288fef1c0c0ea82350d8e038c85e83db004600ec03d86c50da2010c09686790c4217ec6488c99069a00fa383c61f0c421fdc6bd46d38c421b4a381c29f0c3a26da369c11b02fe4712363c61d053e214c0ea812d0c4208d420c811f003e31ac06c86c6883332740bf8c6a83ab16dc33d8023039e099c09686790c3e18743108235075a17742c98555083231ac6ec81d51a6a01bc2b981c31b7e0ec46d6838d07ee404402d817f1939075610690750e0e1c0c0ea44198c3a187c1d685930bba008c0968621053e038c1da83b311861064571813f05e61b4c6be8f7f238a119c0a18cb895c7187430f8593051e2b8c2b98d7d05e60564592c17f19292b8e30e8d2105e605640bf8c8088330ecc1da83ad0c3e188411a86c30d8a1e0436887cd07b6107420c838d1b523694205904f00e2117c097849b1b66061c27848c38aaa1b746388c63027e15cc628820d051e439483a46d38c3a1b4a363d0bd07b61b1a429c13f05e6361236ec61d05e6316a363c6c71b951b4e1798d7a8d8f19e431085fb007f0f4c6d383d701a200fc0b784b88847187436e429b80ae187c3108ca28047037c30f861d0b6e1b4c01183ad0bba164c14d82571a0a343c823919885370eb4031861f0c4208d414d8d051a1e345c1c683b307b6341c22f8573164a344c678827d189a00d40c780dc85370eb433c905d1b5a0ecc81d40238da604b430f862105360a7c11a80231a1e36b4571824900ba1b1c63588c310a642f2011c6d3025a18846338cd30046317c0bf87fd1921008e30f805d03c6008c310824911860e541ed812d053e08d436387fd217a30fc01c807b0d9a1da421181791891108e3f0842318de0ff40cf812e99a718846828c4d02fe) (ReplayFast.packedGroup 6 0x39c0618ea7011a02c4751819d1d422bd66248eae852715540a88eb30526261e6c98eb48af33a9c169c27b1d5d0a4e0a881f7877a3aca0a8c0c31d4e07dc7508eaf04f6061c0ce8ea3011a3adc07381a11d72019c0a88de107662d720a8c1f71d420b4c0a88292893b0ebc60642d39d6e07dc750819d1d4602340c380c31d4e019c0738eaf04f6068475c83ad16b90a4e05e808883ef3adc1ff80e7198a378405e83c91e123ab209bc405026e3aca0d9c14f011104de2048ebb1d6a0d4c20940c981c2448a061c293018637841d18afc81870a4c0678c43187e030c0fb8ebb1d5a0b3c103857922b9030e061829301be018c0d08eb91d5e06cc0c3807922be032488d8ea915fe100475b40c987460a4a061c293019e03240618c43187e00ec01e8ea51d6206ec10182010c7e0b4c09b8af485270a4c05e8ca315fa261c75d8ea1093a3224759449d819e12742b98202930f316c05e801d0526230c880429385263a8239bcea91d4a3aac12f8237130d0a4e6f081b301be051439b8ebb18b606ec0e18ea51d5200ec03c86cb0e520a4c75747379bc205146228737007632147524737828a06cc39b80df030e31ac03c8009211131ae0fb80630366061c06f8c9d22152bf60678201017a2bf20d9c0bd019e31ac7508c990366326c100801d0d8f1b1c8804c9b98d62b7a64ccc6b1d4202f4067813f19323784880801d0746080264ccc6b1d42033c0fb8ebb1d5a3264167883e98d731ac64d8de1028a06ca635c0bd019e080400e81bb18d604fc8808de103ee326475d4c6b819e081c2b980cf040e15b475980cf0402007405e81b3010a446c754808f030e3aec2038279075a31aa64dcc9b017a15b42b98ebb1d663224651c13f2195322615c8eb701ce32247574c9b817a033c1018afd803a326a0d9c0cf1bc2328c82c82071d4a2bf40d98ea09947378403181870aaa15b42b98ebb1d66101c0d98ea1033a06847578ea31d7209fc343808d01be36d264ec27f1d5d316e067814885270a4c62d4c999d4a084462d41f7819e310c61f81451d423ab40fb8ea7059e081c100857108ba42ba0fbcc45028a3a842338eb301be061c0318eaf04fe0674751808d228245a489e8c9919520e9403b81f69933156464ac4671d651cde15c911b1d5209e404780cf040206ec752801d040e061c05e8737010a12741d68eb3080e31ae4a887e581ce3ada39bcde10fca101c63541b39bc2037c7578187019e018c0d982b9107e446c1038ea51d5215cc2b68eb31d76101c57f915f22720ecc75b41b39bc2037c75780cf188630fc6428ea504223aac2ee8ebb04fe322475985730406422c75481b3011e3ae420487369913061c13f840707ea1cdc047800d1d520e942aa908a990b378406f80cf03763e6482c8eb30aaa15b475d8407198e375c7584c81a236023c7544c7185720802637c0e315f131ae2b98eb298cf15548aa4c63850641ec1038afd1d49317e00e82028da71b4c2e54c5b8bba3aaa628c2f702cd1e1e75d840301d2155413584671d4201940cb8c491d4e0a1c75490610f0e172c3438c0a9893065c03282bf0e16450488f9169001e07f2385c00900161c2a622c407081230467598c0b88be3ae2601c32f23220cfc15c82cf064a26d475082f51d46051456880f302dd0a56136823705291c1e75b83ff08021c1c7594b73a1ce475a5b8c1c5038e310c61f81b696db04fc0a2813d1d412d76200905096830f042b98dc907552ca604b8eb4964b01ac07780d496170634138879096073a8c17a816e95ff023c13b914095fb083475682cf1d4d2bd61a78dd295c701bc6218c3f224601e47528035037600f4019834f1d612b860cb8adf9d5a0b3c7504ad3831624c250cc18f031624c475c49cf87923c5c75649b78bba3aea4b3c26b04da09bc1398ea91d4e44b475d495d918643023d8ceab042203a4139908b052a08dc754449d893a03041e080310ae60eaa36ec06b046243bc75386dd1d51175e071807c895b0a2420785d707a634fc34e8031095a08cc323822c882f249c75381bb01d21ec489e8787080e01a41ac855521163aa48308eaf032e3a8410283a3859e3ab21acc3b3080e0e8a152cfe7010907fe14082a50c2209244ae8e091d4e3a94306860304660d64207840b081a3aec759857f1d7231cc2ac8eaf0d0e07fc4e78f8905c2083420b8de086b30d6421c8d8692bb011c4adc40d22e125560478d789263118c750492d84163a9475b892790a637842aec55d1d59230e0ad8eac90a703a413e820f000b0ecc00247f787fe3ada3a4c3db07a51c1e2398eb8848b0004005824486870ffc38387b10e9244f43b183a11e0e0d0c1ed8da68e0f09cc07483ff0b961a143fb83a1227a1d94213851908a21c1a3fbc34320be12cc38347038e063ab23d9c1531d591e1608387079d46064c757470383123a8c0a990208dbb1c0c1e086dd1d651c0e07786e58d8e022236ecca71d6203bc047827d00ce156420383451d5a053c7578089075a0e848d98eb68da71e143d946c7829e3ab22b1c559068a101c1d2455d82b645ba238c5690ac50eee1dd841288d71a7469385e2808b1954022445b926210a62d8896e882316bc2d68a18877f16b4496436196e6256a10fcb5d063e2ca20ffcae116820c7457f41d795fa2dc418e8b3c83ab075456f832316150756190831f15a5)) (q (ReplayFast.packedGroup 6 0x340c17b882c857708cc50c82b901ca004c17a82ad064a1cf419f915f22522b8c16a8ea08467051456f4173906a3adc0b3cead02930ae416782cb1d421b94757410982a604f422e84691f81034e1a583ba804f15cc5b8820280430b2c7564013805e0e9475980d31d46004c1fe84051d723ad42598d8680273adc01380211d7604243f283a51d66004c750814901e6006c0c58cc51bb62ff46f0402180263a840108ea70fca05241d281671d65009e0108ea7074a3acc0098ea102921f940138ebb02cf156457a402780423a9c0098ea1029203cc1448eaf1d52065c15f86b4804300840698ea3021e043462d402180420a0c75580e500263a847578197050e3aa404781668043034c751810f005e006c0108027005a310c61f82010406159c588410981a63a8c017802d011e3aa475a840f046605b46c340d39d5e04240698eaa8213042475d80131d4202341d28eb30292009c05882850fca05cc5928de11d6e05141ff855a82e70424085c2c11d75034e07280d31d4e004c750849f074a0aea084c7e500263a840698ea708ea0e942a08eb281a700b4069810901ca0e6c755410982be034c084802d021605ca084c3a51d66004c01684071d760a2c084820881a71f94757856d01a60e947598ebb0a83101c0b9c0131d4202340c880f30292447a069c3a51d663aec20380131d4206440468065029203cc017802d057205cc75580e50402446c8e380d31d5243fc17b8562874b0e940098ea10a8215cc2be46999d6e100475c457d805e15f41de83aa8afb0e9415c80131d4200b406982090a833a9c23ac2bf1d5d0e961d2847388163ad21d2ceb71816039c01783bd0756155421e80131d4205240798c43187e0664200911f011a1c2c7518ea7021a15da0b9c283005a31c20b3c14901e600b488f810b85720812084c2b110e1004e017810702e63aec0098eb308e6335c75a4013802605cc75d828b1d4e0a2475481b90292006c05f82851d5615f403381071d463abc17b80e502120c4c3c2808d021603cc0168c43187e1cdc1d281670de61bc438c85410fc6101411a8eb903c211d460243a58936004c069802f074915f610786c71bc105ce00981731d560a0c75380670f0a041c751808d029215f462f87e5238d15f60838ea3002605cc7558eaf05023aa417b878501a603cc01790ff0ac7059c24d83a59b0e3ad20b9c1731d4e3ab4084810b005a0b3c62d820482e7004c05f801b074a083c4968de102e63aca1d2c785020e3a8c046814908c63ae4204806701ca464439483498fba3aba009c0131d5d0d1e2068eb48263118c75c4013802604c4160c40f1d6904c609886f1020e3a8c0c9810901e600bc01682c11d6a312482f8ea909363142160c107005e042c75a8d8707a6136c25c42bb8fee3aca098c7e5020e3a8c0c9857d1d4e019c04681490e0e1502009c7e51d76041c75181930afa3a9c033808d029230f4620869918be46448a090e1227a04c42338eb30ab2158c65483a51d620eb40098349068e27d40fe82c1057642e475686b71bc21f1c03b86450c9e260234cc63d0aaa3aec0838ea3032615f47538067011a042c084814901e600bc00d802d188630fc309852f18923aa418981b905ee1c5c3f182351d6a317c2a089550de2059c0f0849b1d4a417c0e98eb90d321a1c59e4c5f8212041c20484071d7241fc7594717811a05240798717228e1bc48e38167080e126c75990791d6931261199077045915f61d18c488aef15dc2be861298b730fc621863d224d312601682008293052464e8eba829315e4135802d02912dce83b864906252d760c78b5c95a703cc0b78dde92633a9c2b6908a8dcb065c0a286e516e61bb60738c43187e01ec1d98eb3076e06da372c19700ca039c0008007000600ec0928ea50dda449483d87590aaa1ae4759857b1d761b86201827f2281166610790ec8abb0ffc0738cc7028a24c21fac42107b6413c0dac49b09e1030e073806707922fe475880c3075e3ae44188b5c80c33a9c0da8eb300c21c3c8b490e10eb2101c13e855900ce158c1d28eb1001a01441fa8eb91d6e039c569919087eb063c8a080d7010904ae095819b1d5d04ae1d980e7080e01a413c808f0a821e44370906b0d861d641fa855d0ab23a9c83d88351d4a0ae401d807d18c63a844a7812a8abb023c13c840700d2039c2cc43f580d2039c370875918cd08de1d7913e81873ad420680970162030c75580ef0462177475385591d75030e2aa80c30aba3a941058ead1d4e056c04490c1017e317a061cad30186259c14685551d6a0ffc073806900d6310c61f81cf046e0fd475486e51d7615648458ea68dcb02fc20685d91f5645c43479069045a08cc18b8268846f103404b83ff01ce01a405880d5046e3a9c2ac8ebb05123abc754832f21a108de05890f305163aa475d808f046e3bca1fac08f046e433a0a8c3f5073d030e2ae8ea48163316c0618de101620eb405e81510dca3a820a8ceb7080202c41d681511d663abc6248555130d030e05883ad1d6e039c0a88eb301863a9c06883b51d62317422f85550ad6119c75c8ebb1d4204dc13e8af481633adc058840118b73ae40a8829388be3aca058c0b11d5d061e3b487e081633adc07382930162030c7538067030e09ec6248ea103422d7475c4c4981863a9c75b8afd81ce09ec62440b19d6e) (q (ReplayFast.packedGroup 6 0x1b0c005855522063ad46c981f505723abc15f8ea1091204f2038c0c51d52025475b80071d6601c400280b11d6a102c06a8eaf05121e1c0038eb31d6a102c62e40c5806a001c7598005004e3a9c13780611bc2083c0728063011e25548a08555130e01846f08005004e3a9c1078eb722be01f4758800707723aca03ec03d076a175a036c45f1d42066475c40358d320a4c003ceb7073200140138ea704de01846f0820f01ca02c442982c107660ffc75d80071d52025414480d500da3a8401a87f5004100d60cb8eae800f001c757402180c62fca003c0271d4e06e404783ff00c237841d9800504de083c072806317e60ffc0308de1076600140138ea704de083c01081f50e1e440c3618599000e321a010c1970041009e00280e500c23784031802704d60a2c1438ebb1d523abc0478eb7080600d475983b300fa3a940dd8417018a15542e586871d723ad46eb8343046e3ac2062c0611bc200140728027050e3aa47578eb7006a3acc1d9807d1d4a04dc40c4035806a15cc4c34035804e0a2c75d80051d6e0a1c754808f1d5e09ac06280e500c237841d6807d1d4a04240fb83ad080603940308de10256155440c810b037601bc0308de1002600d401e80331d620dd40f1412b825604c2084c005077a3acc0a48eb100c237840028ead01ca009c1458ebb050e3aa41d6807d1d4a3adc2018063068a042440c82cf1d4207b415d410980c2378403180130162310c61f85550ace1ae4084913d05763a8203ec03b042201f43658729052905260308de104223a940dd8dd682172b8457c40279d6e00140308de10162310c61f80271d660ffc08585550ada15c42b38ebb04e604ac09882111d4a3ab420b883f0b963abc16586870c263ae475a840d095e3462098c0e500c237841688035000e00f401d86b91d623a943ab855103761ca486981e0825701846f086c321f60d62085c0271d66001414680611bc202c482c8ea50076084416886cb0e521ec40858904800b3aac002812b02623a9a095ceb71d56001403880b1029204ac2018ebb1d6a0a1404b80d482573aac0d9812b1d5209d475b80e700c237840318a19011e45048b4880305723ab400980b11d5e0afc7508153027905267558473000904ae755800500e202c423990ee800b001475a402185721c0c7504005804202c404b82311d4e3adc75980611bc2177475d827d000a0834752812b053e2114848412b80c237842ee8ebb1d6e09f4002820d1d4a177c2f08c43187e0524754812b1d72053c341825503be42ec2a883fb1b4d053e0308de104fa00141068ea502923aa40958eb903660f942ae8eb082930a0488640219d6601846f08c43187e092c33e868102920c942ee8ebb1d6e053c75383b7225e0b542b88eb5081a3ae40958ea903fe0084309414f80c2378413e8005041a3a94124814e800b01846f080e700090c9614f814885ab446c3a28266829306cc2ee8ebb00c2378475b83b301ce0ff4031801301620c9475382d51d4a3ab47578149031a446c5b68ea92272457c57f432580c237841d983fd04fa3abc75a840d1d721f843438d8f0ecd0b565a1907a84973acc6218c3f049640a42ef82d48497177c0308de1188630fc2ee8ebb1d6e1784341824b029f053c75442d5866a3ab2168c3b30bad06ce0d98ea70aaa177475d85591d660ef44c341b39d6e15548458ea90162177475d8283120a04c475980611bc2053e09583471d7104c61418026818742bc101406180c23aec0618eb30782104c00f895c8187018475d89cf1d56259c75b80e702623a840c5806507fe0f240a7813f217245bc7588ea5075e06cc8a0913d05a20cfc753820b018506ce04788311d52082c498414f82623a8475b80e7139e3aac4b383c907fe062c0d9814f12a106ce4e78eab12ce04c47508eb707fe062c07383c9001a05440a7c3af1d62230c85c4061939e3aac0a78eb31d6e0b54753892d00c1053e75b8403139e3aac4b380e702623a841e08ead029e3a9c75a8d930aaa2bd20a7cc43187e15cc5a0881d16e20d5c70d820482633adc50c80b1029e3aac0778b291d6a06cc0988ebb1d72103436e413188ce10040a78eab194e3ac409880e71d660ebc1a28d67073d06ce20782851649053e00980b1188630fc1928eb31d5a0f040a781b3027a4304060846f059a007c3f44325864a3ac402883c71d5a053c86041318a3604c2192c345075e0ffc4b380e71d5a01a400980b1029e04f415c8eaf073e1d5489e91d922820c940468b0285ab230c16a433f87fe0ebc59642d587923ad41ff818101122fe486082d11d560304758801f227a0ebc3b287491e0d018675983c905aa3a9c49380611d490b561e483490e4e44f446182d187fe02245fc90c1017e3ac400e83af068a080c2aa83a085833acc75382d11d4a0b0475d88531bc20f2403042d1924e042a15dc0e7050e0a2c7578ea91d76065c04786e0826f3ab409b8eab02923ada09bc2770436023c1198a1901be0ae40378063002602c414682bb04223ab47528c0303760b4419f807b026e3ac402e82d4867f01bc0098035007a3ac416ad0111d690b4619786c305a21cec17a8324826f0eb41d8813718210b4600980b10d861cec4da816f1d450aee1198a1905723aac072801301623abc16a82bb1d5a0b3c16882cb1d422b8c569908885ab3abc75480931d46) (ReplayFast.packedGroup 6 0xeb432186ad051a269c2c9861f034e25242578a430d7e07bc52c821710360ed426d844c895f1cc417180b181623e32251c18315662b2456090ab0fa21e3c1688a8f0b6a1f9c1f385bf075a190c31084e1094629b440d86ad14b2164c1918385222a290c0438463066a0b5a251c183156606bc24fc47f129111d60c184cf15650a4e0c18ab3110e222c2aa85870b0a29fc56384cf0fce0f9c13f8de9052617248a84473845241c2237c4df0dc51176264816517a90fe62de8d2a87df187c7e8418387de060c2418ac68307117454784d1090229fc1b284851292060c1fc8b131582189c32287c90eda44121fcc46f07f22b1a237c45d151e1354677848114fe162c2c28abb158211a630c85290b5a418c450445d8306112a0a7c621029d113635e8aa8810f197c32e8b3f010e29640b28aa887f30fbc0c183f9089a112c547444d86ca0dac53f841b8b1a2aea1fcc4d31592189432287c90eda113408a848512910f9653f8365158e185c677889e830713fc28189a709062b1c35383f908360f943e987470f921c743ca85e3051a222444690911a5e29b44f483310a0233bc5648e85237e296422e858115763b8c0c1872c88bb0ab432f89a7158220dc55d861f034a252467b8d4716e60a0c2589132883716fc2418ac709ca140420bc3e71591101e48e886487fb02841e543f98a022b242d98abb0b6a2a3c2408a7f09062b1c23c8e5b15390fbe23c8a9c87cb0a5c2808ac883cb1de40f243c1917e39c21ddcf7d028a39f21dcc4db0b720f3c1bc83f8827b0b7c09e43a58a5a17042af42478136135438f82468747186430d8b8e874309a412f8317229d092e22a824a86eb023c87b435980b646d21aad1a906a90d2602d845521a90d1e7b381451c9d0d0e2948f4a867f142c46643398cb20aa4641432b89b622aa192c5c11e890b560ef81e30b6e472a15fcfad1f720afc7b042d3878a0e32168c4cd0a3d0b061ff8cc48577169c7b742958c3e35248214293883613a46f442878096349a142c56d220d0a0685487eb0e6a1ddc25182fc82571034095425582de05d40cf84b68497016c6178392848b0fec26d8d8707e508de35588ee84670c741918b4e84630b441ff913484031ef42f5853c83ff0c642db915883fb1c2485f41fb8bd221920fbc6391e0107d62bf85bf07cd07b631b86310b25078602790c08367196443241739d961b8a0b3c5b50d4e41020a7c6a71b2d041e5e58c79020e422c1704149870e148a09bc5eb208904c633983fa821304c456d81090263189455641098b9a0422097c5bd04be09a4340831703460fda096c3fb07ee04ae1a68d86824b192466541098c4e311c5ee4101805e0fba062c3bd0ae6364a05ac6710cfe0ce2058c29d040501e682182ea80e316ec2a9406d843a0bea030c6730ce20fc201ac60f0c020b62013c40103361e42009c3e90199003e0808170801704b409783210646255a004c04d18c9001e0738c58800b193c1754003800615e400180b500c2378475782711d563adc0b3800e8007018401a8003188a26da001c0071d42001406b80c100c237840318eaf032e002c7558eb7028a002475382bf18d2000c752400980163aac0048eaf001f01846f087451d4a00ec00280071d42051475b819701ae018c47d911b038a3aa457f915f0dd9002e00480611bc2002c108820f00e23a940dd8ea68017001406b80611bc2018c0038ea11d5e065c005914122d244940098ea7057e01e40078ee8802700240308de1002600ec75281bb000a02fc10040138012001c7508eaf032e01846f08063000a035c005801301622db4885400b80123abc0038ea1000a02fc047800100163aa40138ea5037a01c403686c3220601e441f8ea680f30afc0fa4071800a02fc0308de1041e0804753406d800a035c0308de1002602c45b68078804f00240038ea11d5e01846f08211004e3a9c15f882a804f3204004c0271d4e3adc030800501e201840b38de0800700243c8914115a21b0c8b48003001e333403d81fd1d620ecc2aa8c5d1d6500260028eb7000e3a8406b80611bc2023c0048ea9024a1e2c8358eb10d923332013c005000e3a840f48eaf01ae004c0588641093e0b8475182ad02dd001e00280d700c23784031801301623adc06290fb0e0e001c5b682331d4e119c7578eb3031a09ec1d98816800f009c7538707018a001406b80611bc2018c757818d04f61e440478ea9004e3a9c0308de1000e0834752800500da3adc06b878b1d623334366876900e1001e0138ea7021204d415c80c522061cec0028eb701ae01846f08063000e201c8af812b05ea3abc0c681fb04f61b8419585551d761a147d5412b804e3a9c062910302120ae435d8ea900da40d475287f91d5d042e28d84f4821301b40308de102163a9c0b9863d0211042e64a80c521f601b475b80611bc20ecc65489b68213031487d800500da3adc05f80611bc2310c61f81730aaa3c3c2378eb30e0e4552062c76300e33adc0308de108ce118c7598eb907661f82003ceb708ce118c7598eb907fe063c169800680db018401ac0f10009001e00280d700c237840318eb70766001a013c01301621ecc1d1813c800f2fcc00082d0800b00140038eb300da001c64a40059d6e00d40038eb3000a009c753826f00c2378410780e5002602c40388eb1007a0ed403e8af9048a)))) (q (q (ReplayFast.packedGroup 6 0x69c53344f7863228cc538831701e60f0631683230d021f9c32284e50f9234cc39a887887770bb4147c1151e7903ce52480f304ef06b452940f3890a069449b40838de22f3a005c47d00160c5c1478cd10d0209dc34c8439216a020c0a481d7016d020e1e0828f0d020c5c23d800b08fe020c3ea80f30d69049e2bb82dc81e7231c2aa849b03ae117c0798e7b05ae049c2bd83bb0d0e13dc204827f0da51ad613b800b062e0a3c66886810d323b7c21c90b503ae35542868d2f0a46097c05180b68a47382416b43c188f6020c2c9428f88fe071618c82f281e703244a2400b86320bac18b83190cea1bc4041847b0d02002c0798127827e075c1e088c70db5002e13b86dd010611fc00540f383aa03262d38086801719fc3408319062e19d437887070872002c29187d51f7203247b98cb101fe30cc25c40c988f6231c738866d046a037c06486c30d8a444436881270f9a03cc77780a3022d0326064828f1fea3f4c41a88fb038a071c35a45238872148c1f486c68e0f11ec21c916d097a11fc65887071c06002c80447079f36244a36dcf3d02823dca363c00b1e7a05fc777459f887242d4284850d1a5d09de18c86dd08f23b9a041c47f0105094e13d82771f95020e18c86dd04a60e14340831708fa11ec36d837b071610e485a867b03ae115404184e50b3e2a4c54887e714c20c7c19088af159d167e2728385071614bc860859f12e625dc4ba89710b820f9a2cfc31905e6380a041c6810bbe0c5c0eb8253070a10e436386810bbe0c6423c825308aa0c5c0eb847b070a0e2c23e86dd0c820bb42cf80c10106380c4af81ad12d9094e21c868108ae11fc129860108c21c1a129c68108f60c5c23e843908ae11e423f81d7216a094c29788a70a12143438442538cf619b412991308e130c6430785330a5e152c38482f305b51c2618c82ed11ee231c1028d2f1cca24921f2c3e516d206944bd470784a6041408b4703863e1f9a379c3bd08ed1bc62858d1a8ddb075c45346e594a6299c42b8ab683af118c6588d3283ab07540eb46e18c7a18cc2c946dd8b52021a36dc4390a16200431c85df19621b1e74c84768a9f18142fe860b0c22153a289c5131da5095612a84bc8d7704340ba46b991b2425235bc4c511e50e9631583a4820f0ac408344cb8996379235ac62110851a661e78efc848716ac121467d811e45820ffc6a903fd12761ff849c8213146408442a581de0a92004c157001119ce2708f3a81b303648904637853e1b6a2adc5b70ab5177e26c8d368b9718e48bb406b80d6429a0f8c3af03e117262db90968afb132c76345798b5a1fea159c5b31e5d070e0e182b28ac7136c7ff455d8cba23222adc3192015150618a87f2894713145e2449f8c2e2aaa23ac4b320bd106e1448d0c882f066c3438db4864f0c9c80a43e5834e06b44b143b7899a0dac6b942938c2e10b482541838996312c4324087810e29b40c18e30842f18bc87540878ab62aec7e7855b1576163414984171552128c10b8643010e29fc0c18ab309b613645478a9d083a0f92043c4a315920edc521862d010e16fc2ad8abb0b66187c35488ef1a6629640af8c7a876f060c55984a30ab62aec2c583b7151e106c53f841d0a8227a41f281a7093e2a7220dc55b08350ede2ad8abb0b162b1c1db8aa9082f060c55984a31592139c20b43b78946156c55d82170b66187c35484db11de16341db4417810e16fc2518416876f19046998cb106571604453408783062acc2518ac90ab62aec2d9861f010e1aa42ae8581158218ac2c5858d158e29fc32287c90eda0cac20e85e3151e0a742b18203222a0edc157835f070a2a7435e88c915510cae2518ac90ab62aec2ae85810b162b1c0c18ab308ea185c6f382171bd2139c0d3854115522524195891c8ac7128c564855b157615742c08ac10c56162c56386450f921db423a86171bce187c444888d053e24742b1835f0a920e241c28379153a1af48218aa88ac7060c55984a3159211d42ad8abb0b162b1c30b8de7053e247414e855d0b022b0431586450f921ddc2d980871c2a31e452c856309b613845548a9d02ca2f122b1c5b30c3e0cd41fd8983006a154a2aec55b157616042ad8abb15823f3c4d38a4309462b2423a86170d7e379c52c855b1576187c2d9881b09462b240c18ab319f6247426d8bdf155239ac54e44a3904616fc44688890ab62aec1438fcf134e060c55984a30546156c55d858115821aa40c18ab321561f3c3d187c90eee18e40f382e3148628542f78695067a13942858315155229640b287b68ab712bc56384750ab615742b189e91dc61f248558ac10b9a2cd47d345638ab618e48bb8889111a158c28a90910d520c6419e45639766156a2aec639067e28c22adc4af158e11d46778ac90c4a19143e48ee3052515060c18ab3034e313c17189488a3f173459a450f8a1e31ca10bc4e5042d13d6845830a89d3118c170429399f627a210bcac90526085c56384af83062acc24584a3834e252210bc21714fe163455d844d134e2b0456483e7215616fc3e48795106e37dc4f4444d934e190c5608ac914da0a5c3f387c91d0a0c7c3ca864114b220dc15689e9062e0c2c8458cf705e620f210bcac103062acc56490ab07ce1f442df878f05a22a3c2518a9d099637a476685b51582060c5598ac921561f3c8d587c90eda) (q (ReplayFast.packedGroup 6 0xbc1dd411380f2044c005831905da09dc252ca97035a298a176ca65035a2a8a13bc27702ca192c3e4877719d9044e336868106320c5c005807902260bb425284b88777190435d90d71d0e03440cf8f7907760eaa25cc4310d02115c1af8bc9010e38e430b8e56894b11ec437843108ae41941c584b90dae129225cca3d094f06b451944a588623ec44718bff1a760a0486b80d1033e0eac7bc4277862e0c6413b42ed86320c5c1768277949201e413b43398a5a2852176c07900160c6426282ed16ca29940b2842d067109e6273827886730aa432c86290c2e219432287c90e6a0ce41808597010d0bb603c800b063213145b28629062e1a0433a86450f921ddc25282ed16b2059425342ed8d020c6403c84c50cea0c5c005843105d9129621582ed8226190c15c86290c8a1f243bb84b902f20c8c5b282ed14e22d6431c869509ca1292176c45708fe0bb44bf86390d2a459c09590d71f45131618e84b989721cd40bc911c89731f24819444d8b162a92195c16515550bfe3828aa0855711e408d429590d2021a140c60f1c7509e60b284c9050101e6242807883eb420c65741278aca317203cc12700f2120c23c800b062e08d40d28941127e24dc4a584c5063e059414084ef09da189418f88090d0a0cac32287c103521f2439a905705fe0aac13c859506e9049e03c8675024e06944a6407988f2120c005831900f219d453881278c7230ea03cc31914ca298c5378939022a462a005c319001601e414a812708f207d4538844d09a6298a226ce3514dd049e0938295090a07d40058479034a0cae4a68f31127d049e03c8681062e0a5423c848509023bfc65884f9063207d421c8acb065619046aa88a705e6049a205c94b022a2a7a093c11b1962049c7f880bd0112380c4a5432b82360bb456c894b19621b6a14ac31900f2002c7ad844d052a113418c831700f20cac3208f5b0c7a2ac45298a3d0d7e2682195c3190656102a1a1cab7035a29c2195c07906320cac53780791bd50cae195800b05290cae195831914cd0cae3408439065612e42728319062e07d40d685088657002c1a184e50656113471a84cf06320c5c0fa85098fda1b92226c319081707d453881f50d690f0618c8f5a86870c641a1848903890d0e21c8681096e0c5c658847706a6102c0af831903ea002c33d866d0fd20a9c195864b06861f221dcc4cf16410d0e39a861706862adc52e84cf21610d0e14a8a5320ae299a195c31900f23d6a093c67b0cda049a14ac4cf1c690a3e2678be283eb19d437840798cea18cc2418d11062e01e423e800b063207d45938a4d14ba293c52986530396164452541f588fa33a432c81f5034a06b412ec48b128507d65308a6714c6186c3e187990396297c2c7858914d20d0c53541cb8c360d9420e8d7502fe225a0e2c1c51f26299a0e2c1a701e706b449c4079862e002c03c40c58c1e0b6a03cc48b08fa046c327868103ae1644319858503ea229c70184e5010e25340e58946802b134c8d1400b8016164406284e5062e03cc14786dd063200540e240258b2a088200ac00b0b0e002c12e8681062e1a64062850909ca03cc1478319002a169c22640158b1a139433a867f002a16fc2f182590786091200ac3e7157d002e00a80250016122c6d5400b8d020c5c03c80c503ae143428484f901e619040058439216a12644088d2f10221a0418b8699216a19fc32782db052a3ec20fac6810cfe020e7cd90b907f501e600a80250d020c5c0eb80f30c82002c36e8a910916161408d864f05b60abc03c80891c0625cc2d3896e80f302fc84f4015802a0094037c6430b2500560128681062e075c06284e501e60a3c32086dd063219d403780150c1e159c170406f94c201bc38180830b4e2f4a037ca550b4e2c8a00ac0c508be139407986410d0219d433f801507ce07d42df806f0b3e178a00ac681062e1a640058643018a13e424c81d70a1a1424079828f087242d433d866d0cfe2a0c00a8079162234bc14ac5230146097c02e83fa80f31a0418b869901e619ec2ae80c508be14342848439216a0c640ad82cb0b4617442ee807901aa028c0784025818a117c340831709f21394079828f0c821b7421c90b5063219b42c5832b004a0ee412e83c117fe14bc165829503ea22f21e0c3c114e22ce41f344f796be17045b043c18d6a1f9c1f3831f035a2cda12ec319018a13e47ad402581e610e418b86810cf600c4012802f003e14c412a901104ba15721dcc4e503890cae062858b0d020c5c0eb850d09ca03cc14786410dba10e485a831919a20b6c3078ff1217e09741a682950389097630780c509ca0c5c079828f0dba10e434090b5063219ec33686750cfe154c12e81db1f620ee40e2ca61149a2a4c3818a90818b031421c868101e60c5c6998cb11aaa19041de832a818b07140798439062e1a046998cb1096e355406282d6877719ec336857705c107160e284850632032471c41c58c9e071210fc21f17b50a3e32086751a2103ce33a86f109ee0c6418b800b01e60eec523831f051e06b451e428f9472120c242811b05da0a3c49a43bb89ee0c6418b80f307760f040d281ad129a121455b46b5835a2ada1ddc4f70776122c2428dea877713dc18c8317001603cc18e811b0d6a120c4a583bb153d1ad627b8f93035a13de18c84f714de122c241857b9272) (ReplayFast.packedGroup 6 0x121407c41a9852e1f4c3a387e70f8210243e484ad171e2d2c8a583310b2a08ec0d4837481f318a411987e9052e1f9c3e087c90f8e1f4c20487350e561d1c3f682a90f8a0bec16382c5011a03e413a87f3237e06940d547f382be059477f8b488fdb2c140d289588fd32d3c0d2896a8fab032c1198af115da2b3456e8ae90c4a1f9c26984e5036606b42d687d515d51f962d390668fbb086c31b47d588962b9a2efc2a92066336c2ef88c10f921f4c20487350e8e0bec82b91bf04da1f523ddc323206e1ccc3dd84e50fba44723f1c4e722891f760af875a8fab039445243bb82ca13241dd43418d560d021ddc7d90e661f1218ec4d309922e2a119c31d15ba0c741198b04863b0eec18e8f9115e1068615681a1033e2dcc17047879d0e0b82065c0cb08fa1e1a3e6c2a30bc51ede3db847f01950ff628283fc8f6f24ec0d28a5e8f6713ec2e847b1843a385a3cec7930f4a385a3cbc4c909aa2df23bfc4cf14f1052610e877e822304440a4803283f7142c0fd478da032093e80783dd1de1032e12780cb062a1e1c5808e5f0c62187467d878b8a821cf60cf850b0e791e1e44e85928ed71a4c302861a8e7b12c40b882b50f2d05ce27d8172849f093c53a43a381da02aa127ca5f0e7a093c06583a30a1612be26d843922f10e8e1d18a7b0ed6169c257476b89a612b43de876f14ee107c24580f68e7b093c53d876b14e629dc3d880868d5f1cf4357443f8e7a10fa36bc73d0dad14d639e85348a6f1cf429b42878e7a0a1a3bec73d21e902de39e80b688d71cf423547758e7a2c42371c73d120d1ace39e8d3a8c471cf45f045f58e7a349a284c73d1f61128639e88d488bb1cf435943b78e7a34ba172c73d2121035639e80d480671cf4019424f9502311c1d18a7b09a6032425687bd232642ac0d6889d173903de08a893a8197032c3b580cb01ee136c28582e481ef292c06583a301ee2e3c127833f8c720cfa127cb7b0b5a2e4c5a384d521621f2412781ad1719093e27d845c81ef032c26983b714f6142c58984ad0746093c3de919301ee0e8c3018e57175503de8558b8301ee2e721dbc0cb09f6135c172cb1303f5093e2d685a7170907ee31c86ec81ef13441b583b70bce17a43cd80f6819729d4525824f03f60b941d180cb14f50b961728b350bba079a065c58514ee120c2508999085a12b40658a7c89432bac0d3848b12a507ee12781fb14f2069c28440cb8a520aa431781ef11e2032c66e41fb849e18c430e81fb0b6a137c37190c50636397c1fec73d10ee16d434e85071a5e178c1fe8d26849f093c53a445da1562c4c5c842f9a29e1a4a149c5af0b4e2822127ca4b074629ec04385a714ee10b42568a81229611743e484e521562c4c53e41fb83f629ca121c83703a60a44121879c83f729d40fd83a314f6093c3c58b98849f0dac2d684d10f621e1c2c28ba683f70e8c0fd8b7b16fa10b45c08b15095a164c58984e5170a169c22e41fb874607ec5cb8b8b1e8e134472b8b9883f71ecc1d184ad098e093c2d6829317261f7c3be878d17222c4c27281fb09410a4e17c8b1309ca16b45878b1309ca131c256829317550be61d1869d085a0dac2d684c7095a1edc2958b0f116a1c2c27287930f3216fc34887750f4a188c65d85a105f217d23dbc4ad22fa2e9a3c6c4ad1db5093e26387b3074612b45c78ba5085a2e8c2d4878d209a13945898ba10c4e14b4599824e8f672c7458c8b1706d616b40f947b186d62c3c065870a8f170dac2688e568f0f12b48be47858c4e21923bcc38b1dae115a301cb931ea62e92256c655010d05ce46685f70c061a844738697062a2104423816d02d6135c25b81730b6a12b23b5c50b1cbd1d9e2da905a8eaf195c8254755868a0db23a4c5b50c791d1626b83968e7b21bc244848110151cee1058c128e6f05140a08c008e633cac700820d1e411c9626c8d6e873f0ffc1cf471f9426021a38ec65721b90ede2d683b68e331324858422b8c260c241154717a11620f2143c28703ed1c2e45a87099b06166a382c70510511c1e0bd817900051c160bf81791d85090e39082428dcb026c0014441809e110404280bf20b206ec8ab415192a200340a846db8d7e42ca36bce1b1fc1110602781bb0b1a078a21fc441087e00ca369c7fd195e154a368c05503c51b1e3298659168908860dc827504411afe0b88312881f103c1e946af812a23b234ac3b30d5d18f63108c148c370c5418545dfa06640e434545d1808e177a2cfc9ab0b2f074c4f6458f8ca611a211ec23d000515de630902a8acb023c136914085870fdc16183f08a473c6c51585ab17d913be29488a084bb18ec27d87fe80f309dc140400b801601e418c825d0a46122c2774523835a097653381a504b9043e0ba90d71d0e043c01780d1075611da284c48b12750f0630c8e56801701e400583c0825b1a0433f812c89df069c49c44ed8c720d2c28983aa898b02743929142897304bc2f143bb9f222c7a005c079062e0c640058a53022706b4524400b80f2002c08984b915460eec54b84c50ed6107a262c00b00f212e41dd8aa3152e059444d44b980160c6425c81ad14c912e618c81130cea05940d684b90776298c20f909d19fd0eee23f83ba897306b427284e71a3629c21ddc07906320eec079c0f312850eee03c8319034e069453342ed8c4e2a9a13bc175021e))) (q (ReplayFast.packedGroup 6 0x2682345c47f035a121454b42fb802a0714345848505f616ac7a7468b908213dc32f861f0c52005432287c7206e002c0b3884310962adc6f8868a9097187c32f800b02ce16d431486450f9e1e8c2c0869d0b96012c4d08ab110f614b41db8f6b1429210e0d680148ac3002c2da85610ac7025404882668ac3002c2da86390b96012c74483b72302035200bc017206113de0e28485038a0bec2d38e3885f711fc3f48562802f16543454015838a005c23f8485002a19544ec85ab17c5005e0e284851086071423f8629002e0bec53886450f921f1c3bb903709ee299c4258a6489ef2d645ad84f722a50bee23f86290b020bec32287cf0f4629ac19c899685f71a7431c80150b7e1a442728a630c5219143e4877718da299200bc8430016210426d877b038a18a423f80150caa191443287c90f8e1cd481b8a71002e0bec3eb8a4885f7165417d8a48802f136c21c8867002e1582433c5c11df113de5b1858109ed005e2728017096d210e0e284851086005432a86291b3a2192430c52d0b822852420c1c5090a2102423c5b710c1211624281c4908318a4420865510863c5443285a91d21210e23f81c490832d4432a862910ca16a453042bd8d0219fc15e47db97ea23721fec4df0c3e20fc1fe89ab14ba160486f8ac48f6716a466c47518e86329c13443fd87fa112a3a2c65510851ac632a86171d1915ee2198ffb0eb5158e3148f64897b16344a241c5838a021a1cfc5b906f2158a0e2c1c5126a06940e28a3283a3069c50041c583a218a432287d30e8e1f2432a864305e2185c0e284bd0d6215ec0d289290b560a448d3914b1ed224f449f894d0b660e7c18d87b3210e02ec35bd05f008d1ac625e81c50c5219143e4865513b216ac23c914b14c512f60e286a70b66187c31486450f8e1cac3e4864305e2185c25e857b034a469c49e84df1a5624dc2c090df0fb515ee0d28920897b1a9c31486450f921db449c84bd0236298c08a86b70016322c3a28a64897b16cc005839e889320d488385e283ef17740fb442f841e12f21cfc4dd029e0e7c42343638b6e02fc150854f04c107460e88363034a25121cfcbf907b10d8e0e886290c8a1f2432a85a71082452c42241d18c5219143e490db0eda1e5432182f114d2342441988b5009215ec08d89971272219c53181d1022a22dc26983630892297c21783bd0d623d0c7a08751073d15ee23c857a90a7265c0e989d8908f053c30483d908ae123446347719b161dc2323c69d0c8d21160d2893e908319542d3888108f22102421c5ab23391f6e53581a5128d1f364bc88d116cd15d617181e68a27144c2ba44fd89ae13f227dc5b50f990096321802487fb13ec1fe46998d4e178a09bc5e5026d042e200810a807f06ec01f42c181be0b02289c6390a2519ce26d8698886b10d433946e38caa3452100c6190401198606787da84630ecc11841378cc204da072c0e51615001e0c780068217063c085403f803a00fa187c30f0dc5084e26382128afb169c2be457989a215e2311c8d90c4521062678f92907f1a9c323483d89922a1a198c5b7029d07f60fe83d301a2048419847f38cba430c3f9483190422f8a415c4cf13dd20a6338867504c1095e12b8da28feb13543fa481d89922eb234bc4d31d7912f61378d5c8977145434b416b82d612f425d861122c512f60b584bc8da30c642db86d10c6d205e5868f0a9023196432a89b2901718a4520480982da3a6a401c4d309aa2eda20bc4d5099e26f2204c409082d200640089f10b4e27ca400c5ab0b5e2bea3ffc05900651fee2d58bee8ff31fe450285a914111fe62d585b1170918f62de863c8fef087446f47f589922eea237c61f0b7211ba3f9c4390a6d1fb636882608e37422c38d41199eea04623f4c4d3099e2a5a3f3c5d51df51f562858cb48f13219471a8be48e37080c141826089fb13f429247159b4e011a368cf0504c9177e28488e289e30a0c89944bf8b523a721bac2ad06e90eee26b868286eb13d467b40c39212030a198c75b081a07f621984d903f90c7665884be824b0ab45e58c791d0e0492164c6210cba10cc30942c78016099a162c4db122612dc04f843e85270984368826484f3008c81542759f8e021a0f2c43303c9098e0de8c78848f16c412341e58c4219740f2423b8ca642da119c6530caa2fba110c0ff05b906ce27083f08357142430941a98d16243c7b4419189a613545bd41619502009630b84ad004a28d407c81610322292c53d81a903fe1eec149877f0fb106a653b83230d52185c256816504f20eec2d685a70b5e2dfc8cd8a0706321d220c8c47902c303e451a8629052e1f243e387350e56292c19182a919b61f0446082c50f8a0bec0b08191035206ac26984cf171906ae0cc8629095a06cc77185a704421c54892915b027e12620d4c73505f612b45c7914b0b2a2e8a0c8c2970f921cd417d87c502ca057c15487c70e5618a419182c519b61f0420488c10332139428c8a7b0322135c69941918c5212b418e81b31dc6169c11084f10f121c6a012c02508f2297c0d68a7881f3032c5414025819608cc3ea862901f219143e487c70e6a1cac0d5813f04761f0416382a90f8a0bec7fb82c9058a06440dc82750352177c31486450f9212b400a81b31dc600948ca8262858f2c140d68b1a84772d3c0d68b9e8357126407cc7d50196) (q (ReplayFast.packedGroup 6 0x1e2058c91d106101e627882bd12a602c435485b3066607d41518089053a0e8c30f842b06760e2c1bd866d0d020d2405b827700f2166c01488250406205a05bcbf503ae02da199c6a90b66187c19991590c2a07e404086830982101c312849089e311fc05841f5862a31e45e591590c923a1c16b40b1857a0a7c4a982bd016207d42d9909b053a154c101803488570cec33f8553222a00d20fac42b0162254c4448601057a181c30f860d09e2183c1708cb10a6214cc171811b07460a8c044846702721caa058c64303ea02c424c46bb8bba2cd2058c6bb19420af405889528d7707d44a986430dd907d60fa8ca1057a254c14e82030d761a0416b877988c6392a35dc6ab067507d68418ca103ea0d7c21582bd12a60b8c19990b90746187c2d98909053a05d402282031186311c4b6442b857a254c63c880f1942210215ec581057907f60fe8724857b33ec0f3895305c610ac2d986a90d76213c42e89050cb61f9c31d88a911b61a0415e804512a6187c218913308c60b8430788890ef20dec28488dd11bd236e454863b0fce196c30f86a9086244cc46d84631ea22222482c84f10ba208448e8ce917c50af6340866d0c3e07f42198255057a15247cf48db88a602041cb485d8d524422427c47908551aee2d98ee5205910ae32189530856213c24c909b0b661aec7c6484f8c8610ac4a986ed85c61262215c5b308561aac4a9861f0aa6183c29989050dda0c64130914f0bc51bb64a9842b0aa6183c30086ed05b604e421585530c02254c30786ed05b604d442e472b80be00cc427872a8ddb1bb4215861f12a6154c307890505c6046c42e86010502435c281810e90bb1bb4215861f12a6154c30789050d56311c08d85530a6214cc46788ad0112017c01988db10a238d442e46ed8c3e1bb44a94905862a24144b2434185c60d024b2c31509ea2592215c5b3188e22b466a855b0a92254c623861f0b661bb40fc8ca106be10ac461848521722b1431386450f921db44e28e650d773ebc356442b92a6311c2d986ab119e187c37681f90c2a07d4320835f05c642e4040842b05960ab435d88c312db2b1431386450f921db44b6442b83f2184c21588c310062b1431386450f921db42238aa092db205c4e248c38c4a0a5c3e4876d11851bb6320890909ae13e418a86ec92cf0ab42ae4965855a2f2c4b1ce8715a908be720822e92bf0aa4180495d890a24f24a9c953002a33ec48e495392a6384c4aa495981de09a24a9c95312af33ec00a4955895a2f8a4a9c61708f2247432587c919d212b43d74951895a21924a4c5bb04d124c627b886483fb04040fe473d8c722ecc39e8822925b469c3e448979b72225c3d740dd84fa03721f0c4d507c1249e04d8a928f0f1e1c83b4925935a271c4e4898b00da26c2484c6a70775241e65390991855233e0558fab119d230e34b88c3141a1af450785a9144112462488be2920b1aac1dd48f78b5a16bc4c448f3931e16c44df43b989aa0ee2416ca270b4e288a412c825105923c648c83f291db2f8c474c1ad1421239e26d88d691ab177446a48df90a22f8a46cc9c101362642105c5431ca6082c73448d78cb63afa46ac0f10be91e763ce8832819f0c3406787be84af015412b421382ca084a468c65b20d20be2446c1d31119233e1d185e2919303440b748c3941a16c42d586bd1779230621c8dae90b30074052460390b2180a104d119225507160e28208917f28bc1e08a2a917b1a5c3138bb08d2f185c43286450a6b1a5c26985350f9122e611e8f1e9157029407688ac8823104445548b5812e02e416140799f3e11ec03c41fb89b211ec0fd48af8b5a1992456cfab0d3122ae5e785b1145922962d685af13f9228630c917c819f033c116830a86bb18441ae44458f8635d47d487990889216645088a517b12146717885910a122961b28369179922861b383691769216e42d821d117110a62d78428913f069c0d28b6a913725f40d68964877719741dd48978992133c5dc488d8c323582445c67309b6031c01948898b66154a443cbd706ca2f0a43cc36706d22eba438c5510b2521be1d88fc890d30a0c78748678a0613fc1724817902e453241ec867107a0ec41da902290cf407c73f83b32039213e28e914d07623b3c001817b1e25010e0218f48909737f41058dfe908b00bc1c94843a2ca1c42420c5b30a66154a40bc705041a205a41ece81075e3a0a40ece4f1fae0ecc7ed4775853a08b430d477380b60e4a3a5cfbd07663efa395c8d7119e22b4474884e849309246a747099c8a391c1d78e428deb1c2441945df81be06c2193c3270bbe1d2c73c435d8c1e0d72345c4d3022a0da43b988b68bbf44dc1d78e728577186415d459b8d66177a29ad1a7103913de26a883c894f134c2648a9488df436c2cd43fd855a19cc28442fb9b9e14d43ba428b8c761bd200ac845002908062c68742838b0a2c3494015802a28f42538015802a021a0d4c6450f92464c3ca8200802f19644404015802a071427b847f05f6005c24281a90c5219143e3872b0b0206b44fc8a2521be26320d4c6290c8a1f2439a86550b56383c5938880802f071442080150c5219143e484f705f61a2c23785b50fa61d1c3e3872b206e1cd432a81ad2296005c35381a907f9005e5298017156d11be005846f0b0218a432287c70e5606b45298ab121be) (ReplayFast.packedGroup 6 0xac48564435820210d21ebcf0d07ad15161b48a84888b11142f585ed0f361512355cfc31f8a0ecc38446958782021a33fc4d3127d0bee15682fa8c7b0d7c38546159c92021a306c2ef064d17961778c4e8b2f17fc71e44fb8a364612251c0311c9910ae0ef8016851f16bc446416582ca128a012c025002908de005863c82e7195c556402588560a3c2de802509c218848378173010e169c32a823709f50a3e0b980250c42021c2d38655046e13ec14783150e7a1502147c173010e169c32a85970c520a3a2cbc0870b4e05cc2cb85a58c8a3a7c3e445978caa08fc2cb89e289f72adc6e2823e82e711e4012c0870caa169c2d28025010e169c32a823709f617945508173094e21922f2c08709f6134c2d38f648ba316fc2374025804a021c2d386550b4b1fa4440828f851e28f2012cc47010e08dc29d8aa1090a2534240868b0049166e02287ae846f0a5c0438237063210ac2de84110f9d08de21582370c1a179429d85a50ba2166c71a85a7100220b451083231cb9183611b842b0c1a17965ef85e5052e1f2432986190fd21eba306c2970f921f1c32986190b4a17442f2914b0f5e20ac3dd84cf1435179629d82748ba30a5c3e487350ca618642d7919d010e01b451e45a5852e1f2432986190b4a27ec4fc85a72339169614b87c90ca618642d7919d14a508de21585b509be16942df84290d5a12d41618237052e1f2439a86190a7617442f2871902ca1f1440045e5810e27840368a3a846f011c11b905f0bfa00c43ba45d1852e1f2439a86250d0a194c2e884c91dc638d42d389fa8ba327dc598887d1249169614b87c908de021a25ac4b510ee137c2da84290d5a0b0c1e682e48b3713242678a1e885710ac51b86290352073c322857b8f921e5427ec833010d13ee6238dc4885713542d681a9039e3c4219dcce910c906a619d803503522a2a19dc1a9006a13c4043865519b10af6005831a835303240d4825d99d225520d4c479035209740438a89052b19542d3828e84bb13ec14a82bd0cc6200c12e833a857b13ec0d482951526021c12e85a705790a56709829487b3026c39641a989aa005c1ec80350b5a06a41b387b708f6384c1ec85ad0352021c32a88650c4e227421543d989aa005c01a83d90b5a38d453881a906ce03e424686b487b316b47098e3507b206a227dc017002906a630b81a90bce179442444f18dba2a2a05ac0b50d5912fe26c857a820f083c08344b58d5613f2214c6a909f5105e32a84be822310d408841cb89a2072a162c0b9058908ae8c3822a881309fc20443bf81ce2d7213bc29f0da1041e1ff8694802f33ec1df803509e2005c214851f096a041c13b841710221e144d24277896a147c6748d450b3609da2cbc21d14a509de3c289e6820f147c4548b350c760c5445d8c791796068408385f522ea23e40b886790fa9005e1df80350852116c674859704ee265400b89928b2f10a41df8ce909e2116c19985970b37074c788459793aa18a44328f110cb2074c4eb44f1877e00d421484f10a3e1b0425a89510c4e2ae2278c429077e116c01a86c113ca2a2c51f8a550b62005a22dd1af062a1a842e5804b05ca0cf2214c3bf1ebe00d432184810b250f661b58aa0877f0f6401a8abf077e0c6432587cf0852021a1ecc3bf08b60f62248cf6b22a5116e14b87cf010e0c64214c5b708231aa414f8f6b0fc90f962df87d687b300d454586dd21f10efe01a83d9077e26ac2cb8137152627b4208861709aa418c6cc882f1dba2b121dfc3d9077e10a423c83e4877f27742d683be87cb0f941ec442b951a0dac54d43d9806a2afc01a89e50c4a194c1ec891510c910a614b87c90ca633a477143e58666384c71a43d98b622a2a1dfce3509aa27721dcc7010fc10cce2d785ad13b90a0643c888684ef23dc47941fba3523c320ebc45b08520efa038ce35157d00d62c0807104ee00d423c81d708fe02c40fd86170c96225c3e441fb8c2e192c49683e4816307ec28585d080e309dc23f81d70666075c01a89530c7609dc23c869d0b4a10c430f864311d2002c17982df03ee2344130403584ee075c23c847f12fe254c13b847f00e214cc2d981d70162002c38d864305e600d2058c95303ae0a5c3e4807104ee163423c86410c86185c1ec83b9050211fc058842b03fa118c2e843b98fb61242140c38b052e1f2432086170d6604e4229845505020ee4215c42b0922198c44b44918ca623b21dcc65302da229c27288ed0e060ee2215c65309aa23b21ecc2970f92185c5a88e3516aa280c8d389fc81630bcc062407192a609dc2c684790b66075c32185530df20e2c1bd83d911c60abc28487db08fe0bcc03880b087b3199c483847f1ded0b7e31d83170e2e367a13bc4f105be190c13b42df85be002c2dd909b09e21c6c32181d705e6254c2cd8071801616ec2e480910f960f64306807108561242306c00b0e3600d22cdc61f001616ec48489530a87190429ac2ad0f0d13c616f89532136002c2dd83638e3633dc1ba860f06c6172466a80708923187c03880570dad10ae1b18cd486671b7453042df85be16cc30f81d70666247419dc6170c9614d415e4333921213e464f804706350b7e48e8f1512a90af65188be284ef163424c420b8a86082c72241f59c12153c16f41d78b1a01e205bc38b06f6166a03cc581057a0a7c15e89530d76))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0034037806e3e54026806582f63b82026c06b000200dc3ad8f9502f23cb40818838806f3f6c0358fdd0802000405e810d02de3f4c18482ad03363f2c01b8ee101d603b47278fcd0cfa146c19786ff0bbe04fc0c9403780023f4c08680bd02de0c241298fcb00d63f740cd8fdb0802035c01b8fcd01de393c28d806300ca2bfc0598fd6806f000408680bd02de0c247e5808f1fa6094c0358fdd03363f6c06b828d047200dc727851b00fa0cbc0bf81b11e5a04fc0268be8806f3f6c0358fdd0802000430786050c22042c06b8d211a4601cc031803718de0f547328fd907ba07047ea407d80d63f747ed810b077101ae7ed807d1faa03640358e4f22f61b0c87d849d0209036606c806b80d6041622f8fd680d701f47ea80eb00d63b8206cc463068d01f67ed807d08060ffc1338fde80fb3f4c08580d7031a01f472780ef1f9a09c422f84631fae3d9c0a8813f17f101f67ed800f88be01f47eb4007801e3e52000c0071fae0364770810500023f54035c0691fb60ffc1ee806b1fa50276093842080d703bc7e6808b02163f6c06b8271031a03f2000c105000201441e2806b07b63f641a683d1071e3e5422a81791e5901ae08280ef1f9a03647708fdb000e3f5c1ff810b01ae01ac7d691bb013901ae08280010216030405e80b91a42348c1e2805108c2118c22c8fe9069e0b7403586130a9a032c604839106b211e4088847d0a2e05b40b04105800e3f5c0828000824f1d9489e849c820b393c03e8fda81b33f6c00080071fae03ac727807d88c60b047b3400788be00060008fdb0a363f72000cfdd00023f5c0038ee1011601a47ed810b077e036472780ef00f903660c78fdb0802042c06b80c101661d943c1842107b60f747ec8fd5036a3e3a059c07302163f6c89e915f01b204fc1a381471e5a03fc24e83291fa9001e0008fd71fba3f6c200810b01ae109c0348fdb0802042c3b28763227a02cc4098006816703b403ec1951f9900067ed8fdd080200047ec835301663b8407580ed1c9e3f34139826d024e3f7c7e58765081e457c05083e908363f54732807c81673f747ed840101661b543b4812681673f740008fd906a602e40598e4f01de3f34139826d1fbe3f2c20783db20f202740bf84db1f5a3cb408281bd0ffd02ce7ec80b31fb6100408580d703ce1b0c36687810ed20fd20f3c0730216088c06c419584e23f4a000cfdb1fba10040328ee101d6049c7278fdb0216035c11180630eca1d8c8af8007000201ea093c10b1fb6035c21340659fb63f74200810b01ae022c2338f6700ca06643c886510ec6126c21083db209e3f62085c37f075a3f6c060812701a615ac233845f032a364c7b38fdd01de03ac127855700ca3f3477082f70d9e1e04003810b04da1a142798fca824f0dfc0608d211a463f7c22085ff1faa317409385550ade119c7b381e71f9a03b4770817f1e5a11547ba8cae83cf01947ee8fdf01ae0a340f38fd319d6232c20445ff88823f747ed840301ae0ed472780ef01d63f3477083dd05ee146c6f1444188be0dfe1d68fdb103a3f5c1d78fd501de3f340348fdb07fe03ac770808b06fe1b3c0728fd286ff014417b83db1fb20d340bf838f08aa3cb217bc09d02fe3eb4796815722dd099e0698fd68447119c1a3420182f63e520dcc17f1e5906567278fdb103a0ed462e8fd48327393c1a3814716563cb20bbc7e701a903de32e8e9281bb1ee411140a981ee29d2020cce1214a10fa009c66b0b7602a4009855119e5004e32f80a91c1219b432e860b0c0e17fc30483db0b7608d4334837f06f21d44374870d0e22019c00986ef044601040d187b90e821d3c0ca80dc8027197400940a98c0e3524336865d0b7602a41338dcd0027004c04040a98cd616ec2a883fb130616ec3358551046a0fc422081770402197483c913b0dd21c4c39187410f4e445c38883ff03721b9c17b8193015111062dd880282ef05dc220874e9007260c7b5457d885a15f2400c5e90fc519a630f85530cd2184a3fdc58b01951eee30b858d0b021eec3fc91ac87a312cc1e8423d847a22e23f2d01b1cfa0ecc80b459f8b3e2afa3ebc7fb14591ede3db8c4e842f0c8c10b47c58c3229ea3ddc645052e189c5d447b799f60baa3cdd0a114bd1e1e0ed81d900651e1649389ec8627128418941c18c260704086877c8eeb037c03f473d91a6142c7104671906a15c443441318ce204c2395c85314d11c5e02e8057212d131e2ed908e85f7197c45d82fa882f131c20b45d18d4e16d42e885e28e17444487d8405129e2402383c2850bc51c062db87008e07006c42247019232256404446dda20e2c02110d14d0dba0ecc28e41018202045c284822085630ac484946ed9e863cfc1d78f408dcb216c48d424794160a4412346dd8e0e3b5478c46d18b76422c1019115017e1fb202fc05f0aa51ad630f83790712152428480330dae2cfc35a46c18b7614cc0ec85528bd719042f541ab8c76196c30f854903551aee15686d6807f16cc88a803f04051ad6158896084272aac4f58a9114b6021c7f582128c6b24cc4ba811b081602ac372444f8a5a1b8a02fc05f0d650dee1bc83890a1106ae1c5844f06f606aa16fc89d05bd111605080f085af18641b48444818718d430e80c305ad08f6001823d04823cca2f6ce671251041e7908dfd1e4e3ca40838f1c8bd7) (ReplayFast.packedGroup 6 0x1426d85b50082011c1e78475024e206c77f816080b745244c9400589b6001479a81110082011c1e78475021605ec189805b0e0900160208047030a118c00241858082044402383cf08ea340a002c10b0b6a0444887804109b6011c1e78475024e206c0c28c53000a0afc701815d1269061608585b50222443c02084db008e0f3c23a8127103605ec1898053000a0afc7328e0302ba248a020c10b008205ee2da84db116905be2f6894482c346140d6872a8083136c3ea85b509b60fdc0858111058603b42f181570ada010425b90a5058901062da84db07ee0fc402b811102160b0c07685e302ae15b4020816d0ad2197425881610cf60c1422e41619c0e1a0a0abc5b507ee0b0c0a8c0ed213104f65ba8b6f030a0f02093c67b0bfa41c2088c13d060619ec088804712b6042c32e812708f6054440786e120d1054632e83cd12b611ec075889908e2184c0f684f2824f0444023850d0b6a04f433d8111008e256c08583cf079a1fbc04a865d045a007483481270d1e38a2093c0d50b6a136c093413d8cba136c2da8111022e1a0c2fe830c824f178c07686eb1e69045e2598046822316d426d865d02221a0c18390be822316d448985fb0216136c25b85b505860fc405f80c101da027c2da85e30c4208b401883930b0e142c279410b8b6a136c32e8317095e04440b5810b0d06008c08b826904c2028435785e2822f04442da84db062e19740858683022e094448941178bfa3bd2085c4db062e04440b5869d0d4e031c08580a3022e05b4093813d076e1b640a8839f0f0d054632e84db062e1a9c34e81270cde0444063810b02d612bc09e83b70db2028c7f481e282832de40d68bea827b136c0888cb6824f044426d869d0d4e031c085831702d602841138cb701a9045e18b8ce10c2211cc21f4111895e0c5c2da84db0cba12cc7128683079a12bc04b81110a1a0eda088c111079e12bc259809709b60c5c2da8117210200cc3be80a31e69045e18b82691052028c114803282230f3c18b802d00360c3a085c5b51225035e17780d6820b105c04340d9820a133c06c8942820b04144a585a71c6a02d44a64105820a185400585ec820b19fc267848f1285036623c867e816b196c06c808701fe16fc05a85911276162c4a281011d26002c2f686f482070ab435f410189c2136c26f893f128215f44a140b581b203fc2e689471296189c05a40ff8d3a03ae2da85e2816b02d43f380d90b6a2034025846b129603ac32287c9188e250c30b80870e8a24a400580a104ca0bcc16f81f481d7311c05a851f128e189c04386450f92250c30b874519f624a205ac0d901d6252c01289450b0203fc4a3893512420bbc0f78007220e02d207fc0eb002a252a075c9350b0a251c31780d90b16248436e894503de14a400382e901d616fc2af808708de1e82075c5b50d5903662ee8b01017a24d44a58025128a1604490883505de251c06bc1ef000d02f62ee8efa8167021c43e8920813b160c4a2893f0d36162449d8369233e07cc4a0407d809a167449b806b843638aa032c58b1289013618f87c0806f137c0d440118816010c11e8a16801f002c4a440098f1a27040f78af2800f3f64000c037009a3f6c0008fdd0a36100407383db001e171a000c105009a3f6c1ed80111faa001c7ca808d03120024000826b1fa6094c1388fcd049a21641164009875e0ffc0348f38800f01940048fdb00223f541d783ff01ce025c0038001033e035413584631ece062c0a84065809a3f6c0088fd5075e0ffc07383db1fba146c04e4009809a3f6c0088fd5075e0ffc07383db00123cb4003840d079a3f7428d842102f21d8c7ca870b1d0e3d9a026cfdb00223f5400387cb1c9e45ec361800f80223f5487d9111093a3f5c22f8fdd00123cb40038467001d0046032800100220132032c3e9006f3b84008c0090371003e5848f668013002424282aa8013002424480110235002600480111c59002601b8fd5002212640ab8e4f001e00dc7ea80091fb5003e01e80df000e01ec36687691fb6003c3f08fdc806f00dc0088cae809b3354770403781fe3d9c0088703006e3f5c026849902ae393c1608fda809b348469186330a923dd201bc05b002234846918b07195e040c01b852f1c4500de6c98fd8802311ec7ed801108fe00da008c47f1fb611547ea80090886001c00089692192393c01e917b0d861b14888874d0eaa0db41b88fd7002214ec065845f12d6119c7ee84eb22b63d9a004c001075e0ed47eb80091c9d00de22a8fd5000e0f747708f9b1c9e0ed449d4007827e00040038e4f006e3d9c0a08ad71e5900de0038e4f027e3f6c00081eb1faa119c1e4916f03023f5c7cd8fad1f9a3b8412081f0800f01cc0a38f2d068e03fc09f80071f2a045c0298064800f01cc00381471e5a0d1c07f813f033a04f2003c073068e001c7708037055a05ec6588f94806f001c7708073068e04fc8108200800f01cc0a38f2d00a60d1c07f813f022d000605c80bd000218140038ee101d6393c01b813f028e064c7968053020100de0038ee101d6393c0768fcd00d63f747ed810b009a3f2c01b82511cca1dd40c386cc809b018c047826d077d00de0038ee101d6393c03180ed1f9a01ac7ee818f1fb6146c20080010c1e181430880d7017e34841158f951fa6023419786fa800f05fc7968037017a)) (q (ReplayFast.packedGroup 6 0x45c02fc58d0b02364c23c858b00220064052861f0d4e14642ee8b2f00f2104c292846508ce007c1ab866b0d02121408c808923a639dc04080ab01be02e406780a91fc6051402f40cf9c32017c7fe40b99f063c0c0a3805e815306640a280a88157401474a8fed1f16062c10480a9841e201c6fd40899926020420090051d2a3fb480c8f7b0b85020674b902f204e3d5c1da80a880f316040b1909b1f5d00fe242803e80bf45ec1da8c36807f16342c584790022029402f803f0c820bbc73a8f77028a405449d91370aa20d2401a8088807f11e42c5858d00be006423b8e05014a187c008873f07ae1a9c2928681023600fc01a840b1e9900fe2c5811b0b02154401f8f41064e02a201fc5b3087a046c21d82ef05e622a401f8787119e01e413180ce80f3043c28e405f855611e42c5858d00221cfc2c08019014a16cc30f86a71d0e020401a808905de0bcc03c8e55115233ec01f8fb7119e152402f408988163d02040c73f0c3e152c7db80791e8205e47d04079859a0bba004c01500122b0a008c4850021002600480068023163400c80a50b661a9c7cd858b0952022486081e12172231c2928ff90bc602fc00e803509ba0e8411680108057029c8d8840b05fe00a62d58e348033006401580a509ca16cc28080290b0201e443388ad0156020401a8ce507ce152c23c86d3090a0bfc3c280028103006403c886701021a9c340833c81030294272802b0b16006401480790c3e16cc40d821280f300ac2808019005216042c5807918420504040858d08be121417987e5150102062c68485095101e62d985810a0216344568079090a022203cc4790b161404052858100f200d408240798a0213fc05280190052160435385b30b16233c2c681f90a06073c23c8ce521761ff4085817107560882014c50109fe140c2d983b700521604456402989fe140c1db800b014a16cc35380d51bda1fb200cc0a51c4216cc30f86a70032002c040817a803302942c580190052077401a8892807f02e404a8277003200a40ee8079112500ae01f85bf0b661a9c2f185810b16163428080b900320214015802909ca02942d9861f0d4e03740ab8035234a4154005817b8a421a0a0abc917123e170448d403f8b7e055c0a0858b02f6160456180a51c4200fc22f80070ab2404a01fc581014a0a0c23c803e82f705ec2c59084830b0a0c01f417b90ce055a0a0c58d014a388404081410a0613fc1db4141814a00d43a9825702f616042a890bb20022b6c05286431c4242140a0417b8b02029401a90bb200205ec7108521014a00d42a8861f0b661d4c12b8335028105ee282850705c905b627b891d1c6905ae04385c11595055e35385bf0b66178a095c2ad2091029626f869f0149044605d905e814b112c26f85b30c3e1a9c0888581014a242434185970c12181c30580130cd204ac0ab40a58896160435384df0016055c2d9816b02a21034052801f018e361a0b5c6a7089616cc06383ca822304442a88766822305ac26f825b022105ae26f85b30c3e1a9c3418013022105063c683270ff21e5c71a8b888217163408581910f7504163f88105158504f618d8396824f000418d410595222b2c0828aaa822f16cc34c410b937612b45c38a0b169a026c1488c57048d031e26b84f90a49018600d802f19ca0aca000c1850cea0004156830d022e014e26d80c70b6a0fc2023c6412091000608580c709b616d4030812705860614353869d018e018400f86a30d5200545f8810b0cea014c3f887e9008e139423a830d0c1e000429187af0fd605ec0a08c2514dd049e04f8f34800316d42c080010aa501860638185027a0182029c4db018e1c9409380531e69049e06385b5027a06ca063c4db030a1a9c34e80c7024e0e1c1bb8675070a0df440484a10d4619bc3f98592827b0614353869d0cea064a093c12709b632d40c285b5024e244c02b867502d6188c187843908c241ca093c1850bb6049c1cc86a702161a743518675079e064c1c483810b26011c23a830d0c0a183c1ef857e824f061435387e906be042c35486a30cea16d426d85e102da007c1c4805d00ae0fdc0238475061a0ab400a812705d6462445f813d05223eca0b6c16d008e136c65a816d831206142f0810b0d4e1a7435486a30b6a06540b5c1850d3a1a9c26d8675021619bc0c7816b0cba16d416180c10b8a05b421c80bf0bb61a8c018839f06960dcc1a885930dc20bec70e419589b619d4337818f02d6197416180c10b8a05b421c87e9018e1284019853718ba188c32481bd20e6082c3208015158626e44e9899113a2270c4d783210d4906260c2810b0d4e136c34e80c70cea16d488783f70312011a0c9c047031f136c0638189879e11d40c3c4a10619061626d865d000a042c0ef8397030a1544671418589b6001408585b503be187c40d854b0b02162c4b38001802a206409382eb158605ec0f78000822316d42a885811e6a0154455400589b616d4002861f103604442c080150b162b0c17585b5024e05ec0f78449000d05ee00a8a44824f00544d44111800a0444156861f0a921572088c005073e16d426d90e90cba0e5c0858ce30aa621041e6804708ea18040d08111017e08b4681411181aa207c62a8d02808306b44ff40058cba044402083cf008e11d40028d03024e011c4ad85b50ce21c1a002c10b0222) (q (ReplayFast.packedGroup 6 0x212c108820f1e39040640a8e7881ef03dc49581ad125d03de0d281d081e70fb446b404180822a5a06ec4d10f5d036e2e5804b02ed03662d38f6281af04544ce40d198ee0d9c2a2401980321c52062c6010189033e5fc88f08167135405940c7890e1fea060c7db0fd102e6880865b1f56161c86040b5878e1d42059c5b107c502ae16584f48153000c53d40138cce004a052cbe715ed02762e080868103001467d805680bf078438040578102021c02f8ab114ce015c23f8f9680af29e43f48a970576015a040c05f0b0e2ac202fc065156a00542aa806500be2ad459d87cf0f462adc53380050102021c2e083a50b5201340f48a8914a600042a14081800a1554032805f156a2cec3e490db156e299c043852d0b821674026821b1c56294a032c5910b162abc043847d14f21fa415d8a9680bf01942c5808700ca2abc040805f152e122c34580108103019453384951f2d019655a86170c4e01943f486450f92020454480870caa16a43d740898b521682040c87b156a01943f486270c8a1f2401f8aaf0c3e00142db865b002a020407f800b009611ac050800f04ca07640ed854b0d76453a040c00510f60a84143407d810e19547464065956a185c85587c900ca2a248d3808680cb001434e865b046d01863a58e3e80af16045574005800a2ad402b85851561017e2c88a7880af015c002858b1569015e0438aaf230a015c724805f14a5015e4f1821d0a7614b40028ab51342461441b82430f3a1e4c53385bf0b821e7c55b8057166a28f2002c9e300fa2ac40308081155e16bc04380650caa1a743138fe510ca073c674800517910206030807d1562189c4f180870caa16ac040808910ca13045e481270ef50226043807d1562189c4f1809d0112350204ec45b00c1022686d852d0b56294c10e85a08103278c04385ab0caa01f455886270675018655b865313c6021c03085ab00be3d8a03ec89d0b0226844f18aaf156e189443e808680cb2abc043852b13c6294c10e85ab1cde1ea42d0406193c6021c529821d156e189403085a5155d01864f18ab7010e16ac14b87c921b6370202fcce900022f2202bce371429010e06d80348033000435b4011801202d449e8057128a00644a58011128613342c880431275015e49e8009000616044a18947099a162c2c6894b127600d4313841d143a139402f88a91032015a02fc00301e5015e49080d7126900ae3509108801300240158057128a000c04e806500af00644a5805f0032120c4a5402b8012253449e802b0b16018402b8946805700244a6807d127602040434009805624f403e8008805711f44a58019128a000c04e40098012253449d83db00562514044858b129502263218087129624ec00c89450006250c30b82970f921f443a2878f1252022404e893c811306b4168893909ce07fc4a04081929600644a28003127e250c329809d0111017e02f80811299022649e85a90395017e0328087016a24f42d487e9127e3b1432a836b00be45f44a340818b22021c4a1858b128a0224040409d9286021c04e8945014a01f424c40a5816a2534043847d0b02252c4a386170c4a19142e087c907ce1d142738929128206b40ff8938813b01f400c894b08fa022600c894b127603644a1893f0afa040407b89408103251403e802b127501f62c8894b003212f2015c93d099a14ec329802b00c3251400c85851295015e4a280191296164449d893f09a2163a00cc6430031004602b801080bf173404e405780ae24ec2c88057127624f44a58ed106d6123449f4057927a13bc3cc87cf090642ac4a5404386ce1a52017c4df07f100ae2348946803300ac4a68019128e17345bb802f007f1ac4043402f899e2b6c4a1402b929600644a380870b4e1954312871f0b0e24ec1b4893f08f208fc4a14019810e14ac2d3894b004a00ac49c90ab0f92436c017894d0032170403e402f810e14ac2d38627208a073c05a81a88057252c31380870a56169c01290452156073c3e490db0056253459a85bf0b3a086c63c89370f6218dc494402b929642ac3e490db010e14ac2d38627208a073c00c85c10fba167200cc94b0c4a02cc49440118b0a251a004c4791285000e00186a7018d000e04380a5001211e42c080030caa004432a87890b522f445438a851ca22572008c6631179000e05280090b02000c31386550f662a32001c0090c8a1f3c8d587c90eda19540528035039e000c23c85810b1a006434b85a90516266c5438a85146e1af454681ef14e60ec410a40098b16160423c8009014a1a1408240098b16029454880871f6a162c2d48581158614b40048479014a2efc5558a9f085a0d9456d84470b7e1dc2004c58b0b1a2a02001c479090a046c01f80810b1a162c242846708ca017c56d80a508f216040c28d930022000c00d802f210646841d580c1001237dc03080a90c1e4742004c2f30bd60022001c58d0b16121401f808100be11e400880a50006095c8d083a3006a015c6fb840b05e63534540400388f2162c00c803f01021a9c2c6848508ca017c56d8525098216046c98011014a06140448df7054600ac00180ab0086154401a8ac3150223640b58e108087000c021878502da2a42055c635006a15440b6804312ed02a67018635006a24ec2a88d4d02da0bfa044cd9305e60d84765817501a204ac62e80088103) (ReplayFast.packedGroup 6 0x33ec1758035000e02b6561808f935207bc522402b87ce02042738a65009a2942002c08713ce16ac0028003010e19544328f63101600ac56240058006133c002404f8b96187400588e7009d016634e86f08087010c001802b002a11fc23e809e80871604058805908a601641c280cd0b1615241c1858110e2010c2d9838b015a187c40d822f011d01662c080b1029e174c31c90250b1a421c0a68431000600ac2e985810b66187c2c580590aa600d4298847f15020eac463860c80b301640a8414d8862115c23e847f000602bc015814d050e0a8c1778336829f16cc0a78e150d3a1dac59a814d0b661a742e584bb05ca1ab20a8c65b06b5053e2ea88228287192c3e486170f5e38d40b941398b7241b2057c6a10c720c545d98541067e198428a81710f5a02ba097c221102e2662006c00d1839039600680e4804300340104027801a009a096c00d15f104260068cbe81fb003407e40f7801a450205fc0f7023e1f32027c69b009e1a6c31880bf0215013e1db85b701aa11142f180a1025e04b402782d481ff1a1423e8483152a032c1b487e90d29032e55680ff0212032c2c88aaa821316343fd8b9a81ff29dc07f858d02122a9467d814e8213000c24080ca81ff04e407f8a7702121634552410994a2196454385ad028604244984143950e16b437b88650b0e0bb207fc14301962a942c38aa721561f24043846f0b7e07dc07f41398272050e2c68a768273050c0658643027200520a1c143154a311c0a7c11f13c1050e2c68003169206b45ca4139862e367c156863b0b0e422c824410f89b61b7a06ed0bb19ca043a057ce8b21ad026e548809b13d5023e0438a9114b61fdc4f5408d8b560c92006c00d0272021c6848e6f0f510036006808d121a000c0d68902811b02bc09c808d0f52464c14b86451222189c0a8408d827200341968015015e050c441863f0caa185c046808f029e160448888e1052e16a43e485a10e6a1ddc29385ef1ad640fc45988f5055a0b2406e88ea829f04e4006832d002a02bc0a18883029e149c2f385f10c8a1f2439a87770b020034046808f12223e1c459800111ea33b437c88ea829f04e405781431106023c2d085ab0b02244442a8e0b02ee16d4006808d011e1cd43bb8d6b11660c5c00088f519da323c475814f11fd050e006808f1c3e244400181ad121502be43f8139001a0cb400a808b800600aa006c0af0272050c006886b02720a5c44a851f011502be00680af027105462c088828287009400688a30c52191409c40af8b02022e8558882801b21ac00687c921b621fc6848086801b06243e48191001a04e432187b6801b116c09c861f0b661aa447780bb001a022c01a82491a1a0a24356408b8d520c5432f877700021d240c2400d8b6614ec057800d011a022c0478f9d1dd6160488788cf1cc20f6c00083ed1fe605447438fef22263db41da836f02863cda05dc0bb003106465e58c79055a04e43548cfb0c92063c01a800112c5063e63c82492211062643187c90312000c3e48735010202340478301034e0a9c68f8010830b02340c241898e6a0234047885f12be218a0c2c87319da21d20bdca2909563b020bcc619115d05de59f88c4827304e42418890827304e4448413d8916004209cc0650b16133c0478df2825706b45a9411f8b5e047c0e981cf022206a45f186570cb2267c0008994823f16bc7888111899e0202082cb57035a2f1a081c32b14b503ce320813905c103b63558709076a21ba060c47f08f20302067c2af055a190400580db05f20a8414940c1810202f60d38010816f26e40d689ca813f227c44d40798a160c74871402b8d3a00ac2858ec08057015401580c10d3a196c03c800b07de06ac27140798056030402a8551006a16cc34e865b0c3e02f42f1858b0a923e7c05b8079013e15d45fc8f7f0816033a04fc04b0cb6187c02a85491f3e00ac3f380c10aa202dc84d822d0206027a067c1051351027e34e865b09c604f202ac09f00561cf40768efb0182162c067804b0a9604ac02a804f11a903b62988f70819f18ec2d985530c1e1f9c2c080cf09d20a2a067c20320b2210204fc69d08be3b02015c0c101b616042d985cb0d3a163401584ed0756364c018801f0a620fcc2a980a103b900ae06085810b16036c06780ed022216340158575093100ae30f804b018216042c580db019e03b434e85b30bc600ac04f865b057a0e5c07983eb023e0d74284411f8fce03042c0869d0b66012c06d80cf01da178c30f858b00560af4079811f0c7641220abc0870b56276a08fd05910823eba015c63b055a00ac82481c31f5d04462e5847f210e02c421a8d86819f030402585cb0d3a18ec30f80cf076e17748cf869102220fcc2a4837b08b236ba067c0c10096036c2e5863b0cb6187c0ab8389070a15241bd8f9f0aba39b408f817101e2033c0ad836082db0edc00741578b661f9c31d865b0c3e09141fd83f30d023c3405d82ad0a9e0992060c0c121b202442e5869d02ae2cd42ee812d0679055e4368141835a0202060d1b921b205042c585810182224a0a0c851001602f441d40c1818222c44328627110904ae32d861f1f3e18ec28480330c2606ec82482e108da22a2093c529051d035e0b78c77014e074c06b4119837e06f477a4117853e077a08ac8271c65043e1e98254821717d434941058e62)))) (q (q (ReplayFast.packedGroup 6 0x3614042857f1afa0a941d98c1e810b01d430f802303be33f415182870b3e117c6c486871aed01de07a802503a901d603a80230c3a0bac30f862103be33f48c4872b00b600fc2cf83211aed01d613c85f70bfa187403a8283209101d6011905520522c9403a848500ee187c0ef91c1010a31340ac817f18f90216242861f02c101de30f81df02c233f203ac61f03be19e430e82f3218e108c395807502dd0036006861f0c3a0f242c94067a31231f2016c67b0c3a04cc09d82ef0aed00360168085001a1874011861f03be108c1798067231101d60a281af19721de48c240678bee17f416c8014801b008c30f85fd0c3a0a8c0ef800d008a0a1c8c4809511fa1b9467a400d8c3a021430f802303be188400680112312303c0a38fa4801b008c016861d0c3e077c21583db001a303c6788d0f00c617742c980e31a2e0eb4680827d01950036011802d010a02d430f859f00ce00b400680230c3e0ae401685f70bfa1874170813b00ea164c23184811a6a13ec69c40758046187c215820d00ea0f9c272844b023e261203ac20d007609f4713870f22061d6436186790c3e187433b859321d20eb41728ca90bae0e9c6df400d8c3e008c21583db0c3a0032033c0230c3e10ac1ed861d005a01d4006cc1300ce17742c98c23186230e41d680e7073a09ec00640758046187c042816f08560f6c0168063019201dc03a820d0bba349469e8d3504fe032e0c6800c8193187c4d140b58c3a187c0ef82ef183e33f40039189041a00944d140a99b0a0ecc6be40858c3e18742448592805b008c042907b0506187c310820704060074016809d091204740548c0f183e05bc1678737180d02a624480230c4202a401f85dd016a02de30f82cf08c633f46c68d771b121a1c2cf40b5802205140a38c748153008c30f861d231200440a38c7c813b187c30e8592810b0e6c077801d010a122483e406b80d602d453e407d89ce1d5a035c06b19f6032a035c08700fa26643d0806b0192218451a407d8152162c53d8619016e01f2035c0c90c56032c05b80a90b1629ec3e28529013a021c2d386e300d6036204ec09d019103663cd823a81a3069c09e40cb8152162c05b84ad14f6266409389da819302a43fd8a82816f02a4269847d14e902d62c280a9950202d405b84ad010e02a429d80d901f102de54080b5095a198c32587c908f2452c53a40b58efe2a0405a8617095a192c3e481570f5d02d605a801314f502d65408617095a192c8c9877f01921ef2037c11b1f760344791403f988e01bc325803f0f9101be05a808b00dd02d662380451c7100fe3f4803e815b1fa45f14097894e166a048c6170b3501e60d481cf0c961f243ca84fd09e101be00a804599f601bc045806f012e024419f86390c3e172c03c9087094e01142c08c19101616fc32287cf0f4602d40568be2816b129c5f180ab000b021c002833913a902b64c280ab8b56021a052c65721f9025e0378003067e024402286f7123a2f8a048c06f0c721a8434988cd0c3e0c543c5406f81220cfc342806f075a032c32b86170c9633ec3e48081098609d43d74091890201be44e806e80f3196c0fd8d8680ab18e486680791fe2144c460402b89b210cc85d8ce501ba232425f40138156003e007800319f6162c009858101821fa43f88f5b10422cec3e487af00ae021c08985a902562a4c53085c10099003e007854b03b2076c30f865f016a162c0078cfb002a160456180130aa2076418b86d105d6023c0034013814a003c2a8800300aa02b40018cfb001e029405b80130aa2152c0ec81db0b02187c0608f9f0fd2222c0a1834300560a9c36b8091012e0fca015c64b0f921cd4043802b167217042ca8f8714ad02de0528013001e152c0ec81db0c3e02d618886ba815b162c67d80031eb502ae0078003014a154402a40a58b1633ec00785811032027e1758007002a02b2007c00319f616042c5809f001e00542dd831701561b0438d82eb000e029405b409f813e003c2dd83170156222430085810d821c6c0008534815716ec04f800f062e158c1bc8385071212840558df5061902ae04f83850b161634001849919f6027c00785bb062e158c1c48379094202d42a480010b1616040798e8702ba0bac35a822901560732079c09f001e16ec18b856307120de40c3400f813e004c2c685810b76187c00780f30202053401685331082053c2f08ca700160b1c897810f039205d40db86d3025d053e134825f0cea1a0411285e31d1e0fda0a6c0f300161722080c09f0b76138483640f3829a040404f80a301222224359860f0d8216042dd800b0e3603ca0a6c00b013e0fb4080809106f633ec2c580130b020e5c2f088292116011a080c58b001e33ec00a80f50b1a1d0c04f80130b76187c08085e104b21a0c1f582eb201104062c085bb0202422c41484488203162c67d801500060bac73280b6801f1a7404f85bb001618e42b1800f0142459c085400f8b76002c2b185cb0d3a003c0b685dd097502c6288828a813f02c401a858b0b0233ec00185bb0016030404f909b06c50336060855d09c502c62c58cfb05d602c2052cac3014a07bc0d68ae4816316ec2c0858d020202c40668db10e86003a080d08b050a20d441485e2819b163400180350b16160400380a51352001c56181ef15de2bcc20e81008163160436082050b16) (q (ReplayFast.packedGroup 6 0x16bc2d6903713c22a1c35384df005e29447ac8856806300c4008403b80062a9201cc479001100c601681a514c900260048aab093e2f240438a310c961f243d780390b4e004c552402d810e00b45558045155a33ec4f08031010218940018aa510fa267a017c00d005d00e604385ab13c100c60168aab008a2ab43128653010e08fc2d58cfb13c100b62418009891601940d3802d0d0a0022016caad01fe1132013cdf7053e02e43914023818200fa010c2b90029003603180270042008c0ad803100460084006861f0cf61874310867703c23e6c134840b005a019a018c0230042009c0ad80210cf219dc0f08083035100b6010862102aa046a011c023004f0f240104023804619e430f86210cee01ac6c280271afa034c2b58d7b1b26117c1f88d890a360a02013cd8500d6009c1d78d7a804f008433c861f0c4219dc028838d07260d343a183f6804719e433780231afa117c2924023801a00841e4806b1ab6361407485190c3e188403483ff075e35ec16983db084a1d8c0728d768043008401685fd0c3a008c023807a804700340108d5f005a34941378c2301c2032401383ad0c3e188419682990e4e457c2cc8c9700fe00e4680813f022a3232010c67b001a19bc19e80230042142c01d802d0bfa187402382eb1b01008e2fb802d004217f427485fd004619ec186800d0cde0cf4018403b8042003433786770bc610542df8023005a187c2fe867b0c3a188401f8d87061a128c0d1803b04c227344e891890de9008e01180210966067c04980270bee19bc240845119ce042a011cc2d00ee00b401e8023001a012433786770bc616fc11a80270042139423184890022016c039403d807a00840cf91c90042003433786770bc603c4357403d8042067c33c861f0bfa19ec2fd80630b7e0c2c01e807500421394006867b0cee303c130805a807b00f403bc3c3004d01d641382550db500f633d85fd005a0084031830b0b7e067c006803d1ada01d4698802d004e0eb401084e50c3e17dc2fe861d041e09bc2178599046a1b2c0ef872905320cb44d4805b002a400c211403d807200f40908c9080c7003433786770bc500c630f861d00ed00b60168027075a0084272800d0c3e19ec33786210cee178c2c381630b7e3ebc224908b04c20074018805b181e343c67c8d07207a33d467e806307fe09b41678cab1a02065c2b280fd227a0f6c1ca849d1a09016e30f861d0c42462401f805a80f70bac6bb405b87ce167a024c027075a01d42178d30804f009c0168c2900d6012461383af1861012604e861f0c420e34013805b00922fdc006866f007615b4075405b853630b2024c6210c3e0e341ed802717ee2fec0068c1b0cf619dc6078269098a09bc1368c130c92305a016c45f0041009e010845f00d6009c01683b5239d00b603d806a804f009c310861f1b760d3414d87730295009e03583b31b96187c310834d05361dcc20c40218042307c010805b180e119c6148069186230d420080490c3a054c0138c27093a44f417782cf016e308a013c02100b6301c0a986790cde187431083c30159008602d800d0cde19dc2f1861f0c3a18840318d6d010a00b405a8021075a0ecc1da8095071a034c1ed8dc31aca126420085191b2a009c212402180d60ef4035800d078600846be8d7b1ab60d1401e82310422083c67e8163000d0086006861d05de0b3c0658da51ac636cc6c88d2907fe09c40cd820f0041032e006803d0196370c6b28d951a5a10040cd8271041e04b2065c03d00c600341ff849d068a44f411880c9016e35c41078d3881930034692820f1abd02de006819b021203dc1388d1c816b00346b6861d1baa36142338dbf080a02d403583c305de36b41678c0d1b3634d489e8108816b19e4337861d0c420eb4056c525093100b6006866f0cee178c02d80850912119c0a9802c81531224035409588ce01ea042c5f70bf6332437982e700d6034c1da8cc0804f1d8c138802680f736946d683b3184d01d60068d6880b7048c006866f0cee178c30f85f70c3a17ec37982e70ad6164a024c00d1ada03a460d403b80760124607820f19e10126108873a8077003460d8cf9041a3472016c0a900d5008e0118c270092303a011c03d00763412006c00d0bf200b401184670bba168a011c02d004600342fe8cca805b00b402d8075027e18840a38145023631d203ac13f03021884603811b0e6d01ce09f861f0c42051c0a28c75022a32aa02dc02300ea187c167805b022e33f202dc02300ea00342b68b35039e0a7c05b402d804600b409a8010805b008c03a861f005a01cc03d805b183d01ee33c861f0c3a329c1e4829f0e86462479a842a80e7008c03a801105c6122467e8753183d00b603a802300e600b400882e302ba46dc67e402d804601d430f802d1972016e171829f02dd00b606f803b004601d415c832d0bfa1874310818b0252449483586fd0d92177c03d8519075a347c24c402380ea00342aa861f0bf21874011829d0546077c8c682870b0e177404282ef090a016c2d183a901aa00b4056859f0c3e18748c48653012902b66878cab1a02345c678840315f9025630f862104ea02b202dc07500d6187c0ef800d0bfa1874310911b11f60a942b9861b003a00c41c980ed107a462402d859f0646009452a4085801a161c03585dd00ea46342fc85f71b1a) (ReplayFast.packedGroup 6 0x1fc1d54005800e18c404f801f113a1644035858b0cb6193c19390c1003a006c002401f800e164404d86310b16227432d80670e060e4c00e82b7003e016a04fc48b000d026e23e8006800b007c002406183be01ac1258bf91c0605bc0304071a11a00aa01fc65b007e0712003c89d0d3a001c8838cac800f2274032807119f6001a038c89d00ca1a74043852d004a009c00b82a90c723c042df884d0de201c204bc89d013d001e1758006812b160403bc00100c6185202ec41d00d500ce00080770af2129200cc3170026211c41384a30232006401980a300ba0fca049c013000102160328007810a001a048c06d089d023e03680648003000455e40858002023a03cc001013501de000810480e30004081406d800205aa032c0011585018e000918880bf000480340578002223a029c001232d01360008602808f0004363403d8002102a01ac0010c9900c60008e0c805f0004449402d80022a42014c00114dd009e0008a5a804b0004522402380022a7a010c0011595005e00089ea802b00044d4400f8c760a2c0d0889d0d3a0ab432d831720ee004c03984b102f601dc0b84005856e00aa000c0c10002001400a40018002005467d864b0f8e40dc3e48777002e1fa401186430c2e33bc0438021001e00a43d789df05ea021c040891d0b1a0594004867308723b7c2c089e707561a242728d588043021c677875d13d9003e04380810d5233ec32587c90c2e1d144eb89df031e02ec73581a900a60022000c017002a008c0008057001e021c2d580928003005c12e80230c961f2430b802102861ebc00088208043044400bc003002b009401080150046005a012c021002a09d471a4021899e008423c8080802f192c8c980170466185c3eb87bc8043008c010802709a60092013c0171531009600b80708043005400b80ab13c900560118015002e2afa00ac015002e00942408020804b002c0168015004a0a7c1a084810b6e01d401a805f005e06a431b855b00d238240518843004d00962db8015005a009400b8a54804b1a9c00b802514d100be0e786a7052e1f3c8d580350c86128c017806901f6164c10c828d01d6173c6f7402f852e1f2400b87f500f20242016c0150d4e16dc14b9193002e0c5c01780750062002200ac08112ae008c00a802d0012197421c8cfb099e38d432180790ce600f40328047038e021429c403d8b6e002c42382af1c6a002c32e807909b60ff401e8717014604c2016ce5d1cd6005c0608cfb043d005614b9193062e0054156802d02fa0022016c015017a0ab418b865f06ea33dc21c8084802b0054321802d0bc9011605880d4806b01140d689970c961f24022861719f600d404340458102005c00189a2800b1634002404189c600f200bc041002e06a2020c1cf0af6192a01bc5bd04d219d425c40258c961f4c3a391bf121e013200bc64b0f9e005c2de8087006e10440128057052a021a012c037010e169c00b85bd09be01d40368024806f002c00b40258c961f2430b80c1012d005e04380410c961f243ca80450a7620cc2cf80410c961f243ca8833039e436c00b85b5004a047c8b9803700c60252012c625014a0104012864b0f92169c86d80a7062a0ab421b812513cd029e31280a50012192c3e485a70c2e1c644eb40a58082192c3e487951066073c00b85a70caa08fc04085d10bba12d2020c0410a32047c049409582922652020c53b010209d404a80410636192c3e480a70c2e0292053c65d00d102960528008812b192c3e487950352073c09b80a70b5a151c1b580951c263b8c4ef40a7804a06a40e781370c961f243ca853b066636644ee8a8d1dc618fc27b81e51c250106053853b008202fa053c479015a002426486570c961f240208ee30c961f2405389df0eda107a056c025055a010403285270002192c3e487950a7606a40e7853f114a06940eb409586ce12340354041890a025423f811f008102761fd910f064d025622186170c961f2404a81a9039e04dc1998e130f5d025604a864b0f921db400080091cc612040354095823e0204049c1ad13b100b6244802c810b159c2b8802a80df035c037400d801a033202ac00d00a901fe006835480f700342634077801a0ac203ac00d121101ce006864680db003441f4069801a059a033c00d1f010196006855c80c7003440d405b801a36ba028c00d066900fe00690ae807b0034341402b801a184a00fc01d003e14e2002c02d0b0200b4009802b007e000c30b8bc10c8a1f243e787a30102021c01a87451f0a001201ac745130900ae016803d00b600ac2708805222604e2015c02d007a010c01a85b3002a00ac2c08bc100a1016e00a802d007a010c2c08bc10b663eac214803500a200ae00684d9103600aa028c1f909ee101a01ec013005b0094010c02d004228fa016c06b001a009451f802d008a2afc14b87c90e6a00f421589e50b6a137c40d8a55009301b4043403d801a1aa40228025157e0a5c8c98a3f06320a7c2db83bb001200c401780eb07ca2952018c617151613c438e402d801a1aa40228abf052e1f1c81b8653010200b418c829f0b6e1244004865d03fe1a0c54c84db15160d942788182805b011455f80810ca618a413a823e80130024018802d092e2aaa01dc2d700d500e61b4806a805b002401d8039094e00b4532803f155a002432581430f8e))) (q (ReplayFast.packedGroup 5 0x92015c0070129007e01c8546802300a400881ad090a0202008c1a50021007600080190f861e6434685e70a79006e2428479090600f2004c00900c5004e3298c470041003e005800f005a050400b8007000a000c01080010ca605e439083d90029003e2258140801b1a9c075400b800a00260078027003616dc043806d00ca001c00e8009001a0074004801302d2008432980190fb21ccc3e1875f0f5e1fac040800b19f600a401080190ca6004c0b487bd0ede00040608023035e132c0548010801733ec0148021063e002c2db8013000200642f485f321460bf47c384e502be086c829875b005a014c0198eed07c1007600c80210ca633ec00981690f861e64014831f003a0204400807c803b004c00084790046161c45b806a8037021c0098001000e239200cc0870b56169c0498016801f021c32a83170cbe33ec0098029000205a42d3852b000e1f0c3d5800f0436022401680690281003e0028cfb02d2195400085a7000e1ef42958029004216dc18b830b054e0ab4012862d06421ed4007800900ea0502007c00500420c5c32f87e3085a02041988022800f001c23c8056801b002c03a400789a6008a002c0590d3a346c00c800f000a007432782f108fe001a002c6390036003400780051d121ae434e86930bb216fc44e8c47003e184415a803f005611f40218087006a2394000402b8d02003c006802b0b16164424580c703be30cc08d845f00c21bb404e806e8057003c44e8084800f021c62387e9001a001a00fc00f000a1a74349881f0cb61164015401b8032003c44e869d0cb612c40cf8639003600fc2c58096803b0064007858b05d50066006800f015e0012007c89d0116003c34e8f5d001a022c2c880630002021c00c863b113a1a7432d85bf00f61e7410d801d06363b0468181a10de2006a00ec591010e0034045800100c616fc3ce80190cb601ec18a805e8033003404584c10032164403b4007800e000200cc08b113a003e14584630b261f9c44e865b0c9e030a006c00d000a003c00c8560801f00340028073188e1a7406086f109c50036009889d188e003c0438655001a019400085a7003e00740188593006e010424981fc8083014c450401d8026000401784db003a3bec05085bf0c7a3cd201bc35f1141007e0098041188e00340008087006a39240e78efb0bba00dc050801e8083311c2db869d0cb603040058040801b164400780130b6e311c34e865b0182002c0258d7f108e033c02784e3001a467c7648054803f002c42380da803b18ec28787e70089006e0b887bf021a01c2003c0631c9100160038631113a196c2c885cb0036001422c88d28037) (q (ReplayFast.packedGroup 4 0x4400f80270042005c04086650e72012401282e30179000e2408003001633ec00081df00c6006c00385b509be002463f8051001a164c2b5856d0aaa041c0ad80828013056408d40078006002c67d81df00c6006c026838d1e4a45ac03c8ed88003001c0058cfb002200240098015039e003c2c0800080271fc40058cfb000a00640098064802b002c67d80090b1a077a009c08700be0242004c00500121fa40108653001633ec0098015002e00040938065003a161c0074013802a0014010865300120204017800b19f6005c3f487f1003216cc2c0806500261f7c3de80270ec21cbc10b80250b1a190424c8135018a0b6c2a9835f06f600b402e80b2803b002c67d80630b02019400280210ca6002400b87e90fe200643e187ab0026021c02f808c8027002c67d801080130014001800900363c8c242811a801f008c00c803a801700a40a0802900561fc40058007000a0084013831f0026000c00e84e5001d002e0058010805700a40a080230016001c1af87f10032000c000836b005a005c00a80130b6a416c33280990e421cb200fc0470023001401086530182008c00c87f1000e1f0c3cc80110056161c2c0800100c6007a015c005011d004600c800701821fc400280210ca61f643d2879f00220c54043802b002a019421b82ad0672) (ReplayFast.packedGroup 0 0x10906034404040018182002c67d80030fd200043f880050032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39016 : (runProg 6 (evenMask 217) (s39016,get4 s39016 0) p39016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h37 h64 h78 h84 h90 h95 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s39016 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3947,(R Z7712 u37 37),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),Z5240,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),Z5958,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4292 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6118,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6849 u95 95),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),(R Z5505 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2433 107),(R Z6366 u95 95),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3475,Z7046,Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4896,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1751,Z5657,Z1751,Z1751⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6546 u28 28) u37 37),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3750,Z7265,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R (R Z7776 u37 37) u95 95),(R u65 Z25 65)⟩,⟨Z1046,(R Z5288 u117 117),Z1046,Z1046⟩,⟨Z2052,(R Z5992 u28 28),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6757,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,Z4344,Z289,Z289⟩,⟨(R u120 Z1224 120),(R (R Z5381 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2316 u37 37),Z6158,(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨(R u126 Z3294 126),Z6884,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1560,Z5535,Z1560,Z1560⟩,⟨(R u108 Z2481 108),(R Z6410 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3534,Z7084,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨(R Z2744 u37 37),(R Z6598 u95 95),(R Z2744 u37 37),(R Z2744 u37 37)⟩,⟨Z3786,(R Z7355 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5322 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6031,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6797 u95 95),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4440,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1359,Z1359⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨Z3341,(R Z6912 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z4791 u26 26) u90 90),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1658 u80 80),Z5580,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2583 u52 52),Z6452,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3611,(R Z7130 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),(R Z5146 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1854 116),Z5731,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2836,(R Z6636 u104 104),Z2836,Z2836⟩,⟨Z3837,(R Z7532 u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4256 u26 26) u90 90),Z88,Z88⟩,⟨Z1124,(R (R Z5341 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6072,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6823 u37 37),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4531,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1393 u95 95),Z5438,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2391 126),(R Z6256 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z605 14),Z4832,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1718,(R Z5613 u117 117),Z1718,Z1718⟩,⟨(R Z2637 u52 52),(R Z6500 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3677,(R Z7205 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5200 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1949 u37 37),Z5821,(R Z1949 u37 37),(R Z1949 u37 37)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6713,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3877,Z7605,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3985 u26 26) u90 90),(R (R (R Z7735 u28 28) u37 37) u95 95),(R u1 Z12 1)⟩,⟨Z969,(R Z5254 u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),Z5964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2959 121),Z6741,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),(R (R Z5366 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6858 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4670,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z5514,Z1490,Z1490⟩,⟨(R u107 Z2438 107),Z6376,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5062 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1757,Z5662,Z1757,Z1757⟩,⟨(R u116 Z2700 116),(R Z6558 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3757,(R Z7273 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7809 u104 104),(R u65 Z29 65)⟩,⟨Z1054,(R Z5299 u117 117),Z1054,Z1054⟩,⟨(R Z2056 u56 56),Z6002,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3022 57),Z6763,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,Z4368,Z296,Z296⟩,⟨(R u57 Z1248 57),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2323,Z6172,Z2323,Z2323⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6889,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4768 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1578,Z5545,Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7090 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R u107 Z1808 107),Z5701,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2780 62),(R Z6606 u37 37),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3805,(R Z7377 u37 37),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5327 u26 26) u90 90),Z1103,Z1103⟩,⟨(R Z2159 u44 44),Z6038,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6803,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4456 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6214 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3355,Z6921,Z3355,Z3355⟩⟩,⟨⟨Z574,(R (R (R Z4795 u26 26) u90 90) u117 117),Z574,Z574⟩,⟨(R u1 Z1675 1),Z5590,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2589 116),Z6464,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3620,(R Z7146 u37 37),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z5171 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5737,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2848 u56 56),Z6652,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,(R Z7547 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4262 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R Z5346 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6080 u37 37),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3197 126),Z6832,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4564,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5444,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2409,(R Z6272 u37 37),Z2409,Z2409⟩,⟨Z3427,(R Z6972 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z638,Z4842,Z638,Z638⟩,⟨Z1726,(R Z5634 u117 117),Z1726,Z1726⟩,⟨(R u116 Z2644 116),(R Z6510 u37 37),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3696,Z7220,Z3696,Z3696⟩⟩,⟨⟨Z917,(R (R (R Z5204 u26 26) u90 90) u117 117),Z917,Z917⟩,⟨Z1957,Z5846,Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6718,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R Z7613 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R (R Z7743 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z982,Z5261,Z982,Z982⟩,⟨(R u71 Z2021 71),Z5976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z6747,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4307 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1193,(R (R Z5371 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u108 Z2281 108),Z6138,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3258,Z6866,Z3258,Z3258⟩⟩,⟨⟨Z436,Z4691,Z436,Z436⟩,⟨Z1498,Z5519,Z1498,Z1498⟩,⟨Z2443,(R Z6384 u104 104),Z2443,Z2443⟩,⟨Z3512,(R Z7059 u95 95),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R Z5071 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,Z5667,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6570 u95 95),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3763,Z7309,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4143 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),(R Z5309 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6010 u104 104),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3045 121),(R Z6769 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4392,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6184,Z2334,Z2334⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z523 107),Z4778,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5562 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6426 u37 37),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7102 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z783 16),(R Z5107 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u62 Z2792 62),(R Z6612 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3821,(R Z7496 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R (R Z5332 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u108 Z2166 108),Z6050,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,Z6810,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z331 71),Z4474,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1376,Z5423,Z1376,Z1376⟩,⟨(R u62 Z2365 62),Z6232,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z581 108),Z4800,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1695 65),Z5601,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2602 116),(R Z6474 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3644,Z7155,Z3644,Z3644⟩⟩,⟨⟨Z868,(R (R Z5188 u84 84) u117 117),Z868,Z868⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u120 Z2858 120),(R Z6670 u37 37),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3863,(R Z7583 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5351 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),Z6098,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3201 126),(R (R Z6839 u28 28) u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4588,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1445 u84 84),Z5453,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2423 u43 43),Z6350,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,(R (R Z6995 u28 28) u37 37),Z3446,Z3446⟩⟩,⟨⟨(R Z647 u78 78),Z4854,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1738,Z5642,Z1738,Z1738⟩,⟨(R u116 Z2648 116),Z6522,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3712,(R Z7243 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z930,Z5216,Z930,Z930⟩,⟨(R Z1971 u104 104),(R Z5871 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3886,(R Z7668 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4022,(R (R (R Z7754 u28 28) u37 37) u104 104),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5267,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2031,Z5984,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6753,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z247,Z4319,Z247,Z247⟩,⟨(R Z1207 u56 56),(R (R Z5376 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2294 108),(R Z6146 u37 37),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R Z3263 u95 95),(R Z6873 u37 37),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z488 u78 78),Z4707,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1541 126),Z5524,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6400,Z2454,Z2454⟩,⟨Z3524,(R Z7063 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5683 u117 117),Z1765,Z1765⟩,⟨Z2732,(R (R Z6580 u37 37) u95 95),Z2732,Z2732⟩,⟨Z3780,Z7332,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4151 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5317 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6026,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6774 u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4416,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R (R Z5403 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2344,(R Z6194 u28 28),Z2344,Z2344⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4786 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1654 u95 95),(R Z5568 u117 117),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R Z2556 u117 117),Z6438,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3596,Z7121,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1846 108),Z5725,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2815 126),Z6628,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3825,(R (R Z7522 u28 28) u95 95),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1116,Z1116⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6060,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6815,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4510,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u95 95),Z5429,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2380 126),Z6245,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z588 108),Z4814,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1703 65),Z5609,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6492,Z2632,Z2632⟩,⟨Z3651,(R Z7164 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z897,(R (R Z5195 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1923 u117 117),Z5777,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6686 u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3873,(R (R Z7591 u28 28) u37 37),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4286 u26 26) u90 90),Z162,Z162⟩,⟨(R u7 Z1145 7),(R (R Z5356 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6106,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3205 126),(R (R Z6843 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4636 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z5493,Z1464,Z1464⟩,⟨(R u107 Z2428 107),Z6358,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,(R Z7017 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4883,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,Z5652,Z1744,Z1744⟩,⟨Z2657,(R (R Z6536 u28 28) u95 95),Z2657,Z2657⟩,⟨Z3737,(R (R Z7252 u28 28) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z941,Z5228,Z941,Z941⟩,⟨Z1975,(R Z5930 u37 37),Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z6731,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3923,(R Z7698 u95 95),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R Z7713 u104 104),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z5243 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),Z5959,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z189,(R (R Z4295 u26 26) u90 90),Z189,Z189⟩,⟨(R u71 Z1161 71),(R (R Z5362 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6120,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3210 126),(R (R Z6851 u95 95) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4659 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1478,Z5508,Z1478,Z1478⟩,⟨(R u107 Z2434 107),(R Z6368 u95 95),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3489,(R Z7047 u37 37),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4900 u117 117),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1752,Z5658,Z1752,Z1752⟩,⟨(R u116 Z2694 116),(R (R Z6548 u28 28) u37 37),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3753,(R Z7266 u37 37),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4046,(R (R Z7777 u95 95) u104 104),(R u65 Z26 65)⟩,⟨Z1049,Z5292,Z1049,Z1049⟩,⟨(R Z2053 u56 56),(R Z5994 u95 95),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,(R Z6758 u37 37),Z3018,Z3018⟩⟩,⟨⟨Z292,Z4347,Z292,Z292⟩,⟨(R u120 Z1228 120),(R (R Z5390 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6885,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z493,(R Z4753 u84 84),Z493,Z493⟩,⟨Z1566,(R Z5538 u117 117),Z1566,Z1566⟩,⟨(R u108 Z2486 108),(R Z6412 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3545,(R Z7085 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R (R (R Z5082 u26 26) u84 84) u90 90),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R Z1790 u43 43),(R Z5694 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2745 u37 37),(R Z6600 u95 95),(R Z2745 u37 37),(R Z2745 u37 37)⟩,⟨Z3789,(R (R Z7356 u28 28) u37 37),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4176 u84 84) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,Z6032,Z2136,Z2136⟩,⟨Z3071,Z6798,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4444,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R (R Z5410 u26 26) u90 90),Z1361,Z1361⟩,⟨(R u62 Z2351 62),Z6206,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩,⟨⟨Z548,(R (R Z4792 u26 26) u90 90),Z548,Z548⟩,⟨Z1659,(R Z5583 u117 117),Z1659,Z1659⟩,⟨(R Z2584 u52 52),(R Z6454 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3613,(R (R Z7132 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z849 65),(R Z5155 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5732,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2837,Z6642,Z2837,Z2837⟩,⟨Z3839,Z7539,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4259 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R (R Z5342 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6074,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u62 Z3191 62),(R Z6824 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4540 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1426,(R Z5439 u117 117),Z1426,Z1426⟩,⟨(R Z2396 u78 78),(R Z6260 u95 95),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3422,Z6964,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z606 14),(R Z4834 u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1720,Z5616,Z1720,Z1720⟩,⟨(R u116 Z2640 116),Z6502,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,Z7208,Z3689,Z3689⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5201 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1950,Z5822,Z1950,Z1950⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6714,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨Z3878,(R Z7606 u37 37),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3986 u26 26) u90 90),(R (R (R Z7736 u28 28) u95 95) u104 104),(R u1 Z13 1)⟩,⟨Z971,Z5256,Z971,Z971⟩,⟨(R u71 Z2016 71),Z5966,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2960 121),(R Z6742 u37 37),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5367 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R Z3233 u64 64),Z6860,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4671,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u95 95),Z5515,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u107 Z2439 107),(R Z6378 u37 37),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5065 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1758,Z5664,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3759,(R (R Z7278 u37 37) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4131 u84 84),Z7816,(R u65 Z30 65)⟩,⟨Z1070,Z5301,Z1070,Z1070⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6765,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4371,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1253 57),(R (R Z5395 u26 26) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,Z6178,Z2325,Z2325⟩,⟨(R u126 Z3306 126),Z6890,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4771,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1579,Z5559,Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z6420,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7096,Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1814,(R Z5703 u117 117),Z1814,Z1814⟩,⟨(R u62 Z2781 62),(R Z6609 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3806,(R Z7378 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4200,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,(R (R Z5328 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2161,Z6040,Z2161,Z2161⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6806,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4467,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1369,(R (R Z5417 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u62 Z2360 62),(R Z6216 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3357,(R Z6922 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z575,(R (R Z4797 u26 26) u90 90),Z575,Z575⟩,⟨(R u65 Z1689 65),Z5592,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2590 116),Z6466,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3632,(R Z7147 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R Z5176 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1898,(R Z5739 u117 117),Z1898,Z1898⟩,⟨(R Z2850 u56 56),(R (R Z6654 u37 37) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3860,(R Z7568 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4263 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R Z5347 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u107 Z2226 107),(R Z6082 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3198 126),(R Z6834 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4567,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5447,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2411,(R Z6276 u104 104),Z2411,Z2411⟩,⟨Z3428,(R Z6976 u37 37),Z3428,Z3428⟩⟩,⟨⟨Z641,Z4848,Z641,Z641⟩,⟨Z1729,Z5636,Z1729,Z1729⟩,⟨(R u116 Z2645 116),(R Z6512 u37 37),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3707,(R Z7222 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z919,(R (R Z5206 u26 26) u90 90),Z919,Z919⟩,⟨Z1959,Z5852,Z1959,Z1959⟩,⟨(R u57 Z2942 57),Z6719,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3882,Z7615,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4006,(R (R Z7748 u28 28) u37 37),(R u1 Z17 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5262,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5978,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2964 121),Z6748,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1203,(R (R Z5372 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u108 Z2283 108),Z6140,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R Z3259 u95 95),Z6868,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z440,(R Z4694 u117 117),Z440,Z440⟩,⟨(R Z1499 u95 95),Z5520,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u107 Z2444 107),Z6390,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3519,Z7060,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6572 u95 95),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3775,Z7320,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4146 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),(R (R Z5314 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2115 121),(R Z6012 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6770 u95 95),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4399,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6186,Z2336,Z2336⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨(R u107 Z526 107),Z4782,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1643,Z5564,Z1643,Z1643⟩,⟨(R u121 Z2542 121),(R Z6428 u37 37),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7107,Z3589,Z3589⟩⟩,⟨⟨Z811,(R (R Z5111 u84 84) u117 117),Z811,Z811⟩,⟨Z1825,(R Z5713 u117 117),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6618,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3822,(R Z7512 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4224,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1110,(R (R Z5333 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u108 Z2173 108),Z6052,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6811,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1381,Z5425,Z1381,Z1381⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6238,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3375,(R Z6926 u37 37),Z3375,Z3375⟩⟩,⟨⟨(R u108 Z582 108),Z4801,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1698 65),Z5603,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z6476 u104 104),Z2611,Z2611⟩,⟨Z3645,Z7157,Z3645,Z3645⟩⟩,⟨⟨Z877,(R Z5192 u84 84),Z877,Z877⟩,⟨(R Z1920 u117 117),(R Z5749 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2859 120),(R Z6672 u37 37),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3864,(R (R Z7588 u28 28) u95 95),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4275 u26 26) u90 90),Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5352 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2233 107),Z6100,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),(R Z6840 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨(R (R Z1446 u84 84) u90 90),Z5462,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2425,Z6352,Z2425,Z2425⟩,⟨Z3447,(R (R Z6996 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z649 u78 78),(R Z4855 u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1739,Z5646,Z1739,Z1739⟩,⟨(R u116 Z2649 116),Z6524,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3713,(R (R Z7248 u28 28) u95 95),Z3713,Z3713⟩⟩,⟨⟨Z935,(R Z5218 u117 117),Z935,Z935⟩,⟨(R Z1972 u104 104),Z5890,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z6724,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3895,(R (R Z7673 u37 37) u104 104),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R (R Z7762 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z1023,Z5270,Z1023,Z1023⟩,⟨Z2035,Z5986,Z2035,Z2035⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u14 Z267 14),Z4320,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u120 Z1212 120),(R (R Z5377 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,(R Z6148 u37 37),Z2295,Z2295⟩,⟨(R u126 Z3291 126),(R Z6875 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4716 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5525,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u16 Z2463 16),Z6404,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3525,Z7065,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,Z5685,Z1768,Z1768⟩,⟨(R Z2740 u37 37),(R (R Z6582 u95 95) u104 104),(R Z2740 u37 37),(R Z2740 u37 37)⟩,⟨Z3782,(R Z7333 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4160 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1080,(R (R Z5319 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6028,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3057 121),Z6778,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4420,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1352,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨Z2345,(R Z6196 u28 28),Z2345,Z2345⟩,⟨Z3328,Z6900,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4787 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1655 u80 80) u95 95),Z5571,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨Z2560,Z6440,Z2560,Z2560⟩,⟨Z3606,(R Z7123 u104 104),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z840 65),(R Z5136 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1847 116),Z5726,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2816 126),(R Z6630 u37 37),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3830,(R Z7523 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R (R Z5338 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6062 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6817,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4516,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1390 u95 95),Z5430,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2382 126),Z6248,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3385,Z6952,Z3385,Z3385⟩⟩,⟨⟨(R u108 Z592 108),(R Z4822 u117 117),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u65 Z1704 65),Z5610,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2633,(R Z6494 u28 28),Z2633,Z2633⟩,⟨Z3658,(R Z7166 u104 104),Z3658,Z3658⟩⟩,⟨⟨Z909,(R (R Z5196 u26 26) u90 90),Z909,Z909⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6688 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3874,(R (R Z7592 u28 28) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4288 u26 26) u90 90),Z163,Z163⟩,⟨(R u7 Z1146 7),(R (R Z5357 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6108,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6845 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4646,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),(R Z5495 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2430,Z6360,Z2430,Z2430⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4885 u117 117),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,Z5653,Z1746,Z1746⟩,⟨Z2658,(R Z6538 u28 28),Z2658,Z2658⟩,⟨Z3738,(R Z7254 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z942,(R Z5231 u117 117),Z942,Z942⟩,⟨(R Z1976 u104 104),Z5954,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2952 121),Z6732,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3931,Z7705,Z3931,Z3931⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3978 u84 84),(R (R Z7718 u37 37) u104 104),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),Z5247,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5960,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2957 121),(R Z6739 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4296 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5363 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6122,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3211,(R Z6853 u95 95),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4660 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1479,Z5509,Z1479,Z1479⟩,⟨Z2435,Z6370,Z2435,Z2435⟩,⟨Z3498,(R Z7048 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1755,(R Z5659 u117 117),Z1755,Z1755⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6550 u28 28) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3754,(R Z7267 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4124 u84 84),(R Z7795 u95 95),(R u65 Z27 65)⟩,⟨Z1050,Z5293,Z1050,Z1050⟩,⟨(R Z2054 u56 56),(R Z5996 u95 95),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6759 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4350,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1229 u84 84),(R (R Z5391 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2319 u37 37),Z6166,(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u126 Z3303 126),Z6887,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,(R Z4755 u84 84),Z514,Z514⟩,⟨Z1574,Z5541,Z1574,Z1574⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6414 u95 95),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3546,Z7087,Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R Z1791 u43 43),Z5696,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2772,Z6602,Z2772,Z2772⟩,⟨Z3801,Z7370,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4182 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R Z5325 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2145,Z6034,Z2145,Z2145⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6799,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4450,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R Z5411 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z6208,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4793 u26 26) u90 90),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1663 1),Z5586,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z6456 u28 28),Z2585,Z2585⟩,⟨Z3616,(R Z7138 u95 95),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R Z5156 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1859 108),(R Z5734 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,Z6644,Z2839,Z2839⟩,⟨Z3854,(R Z7541 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4260 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5344 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6076,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6829 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4552,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨Z3424,(R Z6965 u37 37),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z609 14),Z4836,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1723,Z5625,Z1723,Z1723⟩,⟨(R u116 Z2642 116),Z6506,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3691,(R Z7210 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5202 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1955,(R Z5834 u117 117),Z1955,Z1955⟩,⟨(R u57 Z2938 57),Z6715,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3879,(R Z7607 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3988 u26 26) u90 90),(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨Z973,Z5258,Z973,Z973⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z6743 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5368 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u108 Z2279 108),(R Z6134 u95 95),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3234 u64 64),Z6862,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4679 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u95 95),Z5516,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u107 Z2440 107),(R Z6380 u37 37),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5066 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1759,Z5665,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6566 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3760,(R Z7280 u37 37),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4136 u84 84),(R Z7824 u104 104),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),Z5302,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6006 u37 37),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),Z6766,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4376,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1274 121),(R (R Z5396 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2330,Z6180,Z2330,Z2330⟩,⟨Z3317,(R Z6891 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z520,Z4773,Z520,Z520⟩,⟨Z1606,Z5560,Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6422,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5094 u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1818,Z5709,Z1818,Z1818⟩,⟨(R u62 Z2789 62),(R Z6610 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3808,(R Z7491 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,(R (R Z5329 u26 26) u90 90),Z1105,Z1105⟩,⟨(R Z2162 u44 44),Z6046,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6807,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4468,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u62 Z2362 62),Z6224,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3359,(R Z6923 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4798 u26 26) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1692 65),Z5596,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6468,Z2596,Z2596⟩,⟨Z3633,(R Z7152 u37 37),Z3633,Z3633⟩⟩,⟨⟨Z859,(R Z5181 u84 84),Z859,Z859⟩,⟨Z1899,Z5741,Z1899,Z1899⟩,⟨(R u120 Z2856 120),(R (R Z6656 u37 37) u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3861,(R Z7578 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4264 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2228 107),(R Z6084 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3199 126),Z6836,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1443 u90 90),Z5448,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2415,Z6284,Z2415,Z2415⟩,⟨Z3430,Z6985,Z3430,Z3430⟩⟩,⟨⟨Z644,Z4852,Z644,Z644⟩,⟨Z1734,Z5637,Z1734,Z1734⟩,⟨(R u116 Z2646 116),(R Z6514 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3708,(R Z7232 u37 37),Z3708,Z3708⟩⟩,⟨⟨Z922,(R (R Z5207 u26 26) u90 90),Z922,Z922⟩,⟨Z1968,(R Z5858 u117 117),Z1968,Z1968⟩,⟨(R u57 Z2943 57),Z6720,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3883,(R (R Z7618 u37 37) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R (R Z7749 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5264 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2965,Z6750,Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5374 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2284 108),Z6142,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3260 u95 95),(R (R Z6869 u37 37) u104 104),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u14 Z453 14),Z4702,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u126 Z1530 126),Z5521,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2446 107),Z6392,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3521,Z7061,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,Z5680,Z1763,Z1763⟩,⟨Z2723,(R Z6574 u95 95),Z2723,Z2723⟩,⟨Z3776,(R Z7322 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R Z4148 u84 84),Z35,Z35⟩,⟨Z1076,(R (R Z5315 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6018,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z6771,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4400,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),(R (R Z5401 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨Z3322,(R Z6895 u37 37),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4784 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1650,Z5565,Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R Z6430 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,Z7111,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z5114 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z5715,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6620,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3823,Z7515,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R (R Z5334 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u108 Z2177 108),Z6056,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6812 u37 37),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4498 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1387,Z5426,Z1387,Z1387⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6240,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3380,(R Z6927 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z586,Z4812,Z586,Z586⟩,⟨(R u65 Z1700 65),(R Z5604 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3647,(R (R Z7158 u37 37) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5193 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1921 u117 117),Z5766,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2860 120),(R Z6678 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3866,(R Z7589 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4283 u26 26) u90 90),Z158,Z158⟩,⟨(R u7 Z1141 7),(R (R Z5353 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2234 107),Z6102,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3203 126),(R Z6841 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z5487,Z1447,Z1447⟩,⟨(R Z2426 u43 43),Z6354,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3452,Z7009,Z3452,Z3452⟩⟩,⟨⟨(R Z650 u78 78),Z4857,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1741,(R Z5648 u117 117),Z1741,Z1741⟩,⟨Z2651,Z6532,Z2651,Z2651⟩,⟨Z3733,(R Z7249 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z938,Z5222,Z938,Z938⟩,⟨(R Z1973 u104 104),Z5898,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2948 57),(R Z6726 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z3903 u84 84),(R (R Z7688 u28 28) u95 95),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R Z7769 u95 95),(R u65 Z22 65)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨Z2041,Z5988,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6755 u95 95),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨(R u120 Z1217 120),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,(R Z6150 u104 104),Z2299,Z2299⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6877 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4720 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1554,Z5526,Z1554,Z1554⟩,⟨(R u16 Z2469 16),Z6406,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3528,Z7082,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1771,Z5688,Z1771,Z1771⟩,⟨Z2741,(R (R Z6584 u95 95) u104 104),Z2741,Z2741⟩,⟨Z3783,(R Z7337 u37 37),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z5320 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6029,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6793,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4422,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1355,(R (R Z5406 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2346,(R Z6198 u95 95),Z2346,Z2346⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩,⟨⟨Z540,(R (R Z4788 u26 26) u90 90),Z540,Z540⟩,⟨(R (R Z1656 u80 80) u95 95),Z5576,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R Z2581 u52 52),Z6446,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3609,(R (R Z7128 u28 28) u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R Z5141 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5728 u117 117),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 Z2818 126),(R Z6632 u37 37),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z7524 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4252,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5339 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6068 u95 95),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6821,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4524,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1391,Z5431,Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6252,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z6954 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z593 u80 80),Z4825,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1706,Z5611,Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R Z6496 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3674,(R Z7178 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5197 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6706,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3875,(R Z7594 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4290 u26 26) u90 90),Z164,Z164⟩,⟨(R u7 Z1148 7),(R (R Z5358 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6114,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6847 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4648,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),Z5498,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,(R Z6362 u28 28),Z2431,Z2431⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z657 14),Z4887,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1749,Z5655,Z1749,Z1749⟩,⟨Z2659,(R Z6542 u28 28),Z2659,Z2659⟩,⟨Z3739,(R Z7256 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z943,Z5236,Z943,Z943⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z6734,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3935,(R Z7706 u37 37),Z3935,Z3935⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3979 u84 84),(R (R Z7734 u28 28) u95 95),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),Z5251,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2958 121),Z6740,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z191 u84 84),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5365 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6124,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3231,(R Z6857 u37 37),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,Z5513,Z1481,Z1481⟩,⟨Z2437,Z6374,Z2437,Z2437⟩,⟨Z3500,Z7050,Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z5059 u84 84),Z705,Z705⟩,⟨Z1756,Z5661,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z6552 u28 28) u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3756,(R Z7272 u37 37),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7805 u37 37),(R u65 Z28 65)⟩,⟨Z1051,(R Z5294 u117 117),Z1051,Z1051⟩,⟨(R Z2055 u56 56),Z5998,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z6761,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4356 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1235,(R (R Z5392 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2320 u37 37),Z6168,(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6888,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4761 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1577,Z5544,Z1577,Z1577⟩,⟨Z2507,(R Z6416 u95 95),Z2507,Z2507⟩,⟨Z3547,Z7088,Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1796 107),(R Z5698 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2777 62),Z6604,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3803,(R Z7372 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4192 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R Z5326 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u44 44),Z6036,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6801 u104 104),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4452,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6212 u37 37),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4794 u26 26) u90 90),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1674 1),Z5588,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2586 u52 52),(R Z6460 u95 95),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3619,Z7145,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5168 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1860 116),Z5736,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2842,Z6650,Z2842,Z2842⟩,⟨Z3858,(R Z7546 u37 37),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4261 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z5345 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6078 u37 37),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3195 126),Z6831,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4560,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1430,Z5443,Z1430,Z1430⟩,⟨Z2404,Z6268,Z2404,Z2404⟩,⟨Z3425,(R Z6966 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z625,Z4837,Z625,Z625⟩,⟨Z1724,Z5632,Z1724,Z1724⟩,⟨(R u116 Z2643 116),Z6508,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3694,(R Z7217 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5203 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,Z5845,Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6717,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3880,(R Z7612 u37 37),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R (R Z7742 u28 28) u37 37),(R u1 Z15 1)⟩,⟨Z976,Z5260,Z976,Z976⟩,⟨(R u71 Z2019 71),Z5974,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6745,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1187,Z1187⟩,⟨(R u108 Z2280 108),(R Z6136 u95 95),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3254,(R Z6863 u37 37),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z431 65),(R Z4680 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u95 95),(R Z5517 u117 117),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2441,(R Z6382 u104 104),Z2441,Z2441⟩,⟨Z3506,(R Z7058 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5067 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,Z5666,Z1760,Z1760⟩,⟨(R u116 Z2706 116),(R Z6568 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3762,Z7308,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R (R Z7834 u37 37) u104 104),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),(R Z5308 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2093 57),(R Z6008 u37 37),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),Z6767,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4378,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),(R (R Z5397 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6182,Z2332,Z2332⟩,⟨Z3318,(R Z6892 u95 95),Z3318,Z3318⟩⟩,⟨⟨Z522,Z4777,Z522,Z522⟩,⟨(R u16 Z1614 16),Z5561,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2535 121),Z6424,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7100,Z3575,Z3575⟩⟩,⟨⟨(R u16 Z777 16),(R Z5100 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1819,Z5710,Z1819,Z1819⟩,⟨(R u62 Z2790 62),(R Z6611 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3818,Z7494,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4208,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1107,(R (R Z5330 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u108 Z2164 108),Z6048,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6808 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4472,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6230,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3372,Z6924,Z3372,Z3372⟩⟩,⟨⟨Z580,Z4799,Z580,Z580⟩,⟨(R u65 Z1694 65),Z5597,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2598 116),(R Z6472 u37 37),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3642,(R Z7153 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z864,(R Z5186 u84 84),Z864,Z864⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨(R u120 Z2857 120),(R Z6664 u37 37),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3862,Z7581,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4266 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5350 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2230 107),Z6090,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3200 126),Z6838,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4576 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5452,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2417,Z6292,Z2417,Z2417⟩,⟨Z3443,(R (R Z6992 u28 28) u95 95),Z3443,Z3443⟩⟩,⟨⟨(R Z646 u78 78),Z4853,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1735,Z5641,Z1735,Z1735⟩,⟨(R u116 Z2647 116),(R Z6516 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3710,(R Z7233 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z926,Z5215,Z926,Z926⟩,⟨Z1969,(R Z5859 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z6721 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3885,(R Z7661 u37 37),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R Z7753 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5266,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2024 u104 104),Z5982,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6751,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z5375 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2287 108),Z6144,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3261 u95 95),(R Z6871 u37 37),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4704,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5522,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2451,Z6398,Z2451,Z2451⟩,⟨Z3522,(R Z7062 u37 37),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1764,Z5681,Z1764,Z1764⟩,⟨Z2726,(R Z6576 u95 95),Z2726,Z2726⟩,⟨Z3778,Z7325,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R (R Z5316 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z6772,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4404,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1282 u90 90),(R (R Z5402 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,Z6192,Z2342,Z2342⟩,⟨Z3323,(R Z6896 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z531,(R (R Z4785 u26 26) u90 90),Z531,Z531⟩,⟨(R (R Z1653 u80 80) u95 95),Z5567,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u121 Z2548 121),(R Z6432 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R Z7112 u37 37),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z5120 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5716,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6626,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3824,(R Z7517 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R (R Z5335 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2187,Z6057,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6813 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z334,(R Z4500 u117 117),Z334,Z334⟩,⟨(R Z1388 u95 95),(R Z5427 u117 117),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6947,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z587 108),Z4813,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1701 65),Z5606,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6490,Z2629,Z2629⟩,⟨Z3649,(R Z7160 u37 37),Z3649,Z3649⟩⟩,⟨⟨Z887,(R (R Z5194 u26 26) u90 90),Z887,Z887⟩,⟨(R Z1922 u117 117),Z5768,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2877 u117 117),(R Z6680 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3868,(R Z7590 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4284 u26 26) u90 90),Z161,Z161⟩,⟨(R u7 Z1143 7),(R (R Z5355 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2241 107),Z6104,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3204 126),(R (R Z6842 u28 28) u37 37),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4630,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5492,Z1461,Z1461⟩,⟨(R Z2427 u43 43),Z6356,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3456,(R Z7011 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z651,Z4858,Z651,Z651⟩,⟨Z1743,(R Z5649 u117 117),Z1743,Z1743⟩,⟨Z2655,(R (R Z6534 u28 28) u95 95),Z2655,Z2655⟩,⟨Z3735,(R Z7250 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z940,Z5227,Z940,Z940⟩,⟨(R Z1974 u104 104),Z5922,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2949 121),Z6730,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3915,(R (R Z7692 u28 28) u104 104),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4034 u117 117),(R (R Z7771 u95 95) u104 104),(R u65 Z23 65)⟩,⟨Z1044,Z5285,Z1044,Z1044⟩,⟨Z2048,(R Z5990 u28 28),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6756,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z286,Z4340,Z286,Z286⟩,⟨(R u120 Z1223 120),(R (R Z5380 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2308,(R Z6152 u104 104),Z2308,Z2308⟩,⟨(R u126 Z3293 126),Z6882,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4732,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1557,Z5531,Z1557,Z1557⟩,⟨(R (R Z2475 u44 44) u64 64),Z6408,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3531,Z7083,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),Z5692,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2743 u37 37),(R Z6592 u95 95),(R Z2743 u37 37),(R Z2743 u37 37)⟩,⟨Z3784,(R (R Z7353 u28 28) u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1086,(R (R Z5321 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),(R Z6796 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4426,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5407 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2347,(R Z6200 u95 95),Z2347,Z2347⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩,⟨⟨Z546,(R (R Z4789 u26 26) u90 90),Z546,Z546⟩,⟨(R (R Z1657 u80 80) u95 95),(R Z5577 u117 117),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R Z2582 u52 52),Z6448,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3610,(R Z7129 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z845 65),(R Z5142 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1853 108),Z5730,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2825,(R Z6634 u104 104),Z2825,Z2825⟩,⟨Z3835,(R (R Z7526 u28 28) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4255 u26 26) u90 90),Z87,Z87⟩,⟨Z1123,(R (R Z5340 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6070,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6822,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4528,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1392 u95 95),Z5437,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2388 126),(R Z6254 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,Z6959,Z3388,Z3388⟩⟩,⟨⟨Z599,Z4827,Z599,Z599⟩,⟨Z1712,Z5612,Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z6498 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,(R Z7183 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5198 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1945 u37 37),(R Z5819 u117 117),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6708,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3876,(R Z7596 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4291 u26 26) u90 90),Z166,Z166⟩,⟨(R u7 Z1149 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6116,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3208 126),(R Z6848 u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),Z5502,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2432 107),(R Z6364 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3472,(R Z7043 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4888,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,Z5656,Z1750,Z1750⟩,⟨Z2665,(R Z6544 u28 28),Z2665,Z2665⟩,⟨Z3741,(R Z7258 u95 95),Z3741,Z3741⟩⟩,⟨⟨Z958,Z5237,Z958,Z958⟩,⟨(R u7 Z1984 7),Z5957,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),Z6735,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3943,(R Z7707 u104 104),Z3943,Z3943⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39016 ok39016)
