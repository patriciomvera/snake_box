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
private def s33453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026904286984699928) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 139650460008506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756131000460) (lf 137998105182220) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635))) (node (node (lf 900803498022609030) (lf 102263910383674) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449468971) (lf 7527136373262611120182) (lf 7449468971) (lf 7449468971)) (node (lf 1843413) (lf 1130494776941264932) (lf 1843413) (lf 1843413)) (node (lf 69826975227999) (lf 1071938082557263892) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14161207443) (lf 6863008534118911098904) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 8265123235300205346880) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 138001998348358) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 882806693175001126) (lf 3195173) (lf 3195173))) (node (node (lf 172045) (lf 100067101294636) (lf 172045) (lf 172045)) (node (lf 97926681115943860034904068) (lf 1144034160576118874) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2040039) (lf 675614716265152520) (lf 2040039) (lf 2040039)) (lf 3277151))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 138001058529300) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 828755799320117260) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 954875280517398604) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 9371927874227233570870) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 1103512761596231716) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 891813891356016662) (lf 17249067201) (lf 17249067201))) (node (node (lf 30238650343447) (lf 9371846792941266337816) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565801365676) (lf 9150503904843137646664) (lf 105565801365676) (lf 105565801365676)) (node (lf 1859683) (lf 1103490773510832196) (lf 1859683) (lf 1859683)) (node (lf 3522861) (lf 7305793455477668479024) (lf 3522861) (lf 3522861))) (node (node (lf 14966579355) (lf 7084387488397454164012) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 666607519896076296) (lf 1630279) (lf 1630279)) (node (lf 7315742821) (lf 828753600028393480) (lf 7315742821) (lf 7315742821)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 14227947604) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1103473178237517846) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 6272586620770541846548) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695903) (lf 1035951068658057312) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 8265042167208377647162) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 1103512761730449446) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 6494019610548032061466) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 918828887084204072) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557171377) (lf 1026930673317609544) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382180388) (lf 138003608223824) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309887)) (node (node (lf 6644129827) (lf 9150503889449974857772) (lf 6644129827) (lf 6644129827)) (node (lf 13490512069) (lf 134699301715976) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 882806691161735176) (lf 69826438324303) (lf 69826438324303)) (lf 3252619))) (node (node (node (lf 1122439) (lf 864791193341919286) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 136354743648356) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002017000365523092) (lf 1103512760656707606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105595) (lf 747678907372978196) (lf 2105595) (lf 2105595))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685277846) (lf 9371954898024021098554) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 3959644179) (lf 17046683688) (lf 3959644179) (lf 3959644179)) (node (lf 13356277955) (lf 9150593979034708475980) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 6493920521460625080328) (lf 16040911075) (lf 16040911075)) (lf 3342667)) (node (node (lf 125905692565667) (lf 116560447045686) (lf 125905692565667) (lf 125905692565667)) (node (lf 1486246157188972620) (lf 1103466580496564236) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 140753462198448) (lf 5682263784414951669772) (lf 140753462198448) (lf 140753462198448)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 1143997877296545816) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 119859653066816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 693631312589963276) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 981890281211904064) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 7527172402059630149686) (lf 11879702699) (lf 11879702699)) (node (lf 1843401) (lf 1130500274499485732) (lf 1843401) (lf 1843401)) (node (lf 14093884496544902529118) (lf 693636811356061718) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 7084387477402337886232) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1008911876761583680) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202699612367) (lf 138003608961118) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 1071957877524906022) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 112161729380396) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 137999045009434) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 6272586614173472079880) (lf 1876169) (lf 1876169)) (lf 3440993))) (node (node (node (lf 1597603) (lf 11543863340) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 116561923440716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 53331750395977) (lf 1130511268542185492) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 891813890684928012) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 1117004865827602439) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1035927976967716918) (lf 11879686289) (lf 11879686289)) (node (lf 6376087579) (lf 1130500274633703462) (lf 6376087579) (lf 6376087579)) (node (lf 2105537) (lf 891795194289569814) (lf 2105537) (lf 2105537))) (node (node (lf 10256632915856606773254) (lf 9150503878454858579992) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 8412670170690432434248) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 107760394567748) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 107764488110142) (lf 3309873) (lf 3309873))) (node (node (lf 532505) (lf 7822284272944942678060) (lf 532505) (lf 532505)) (node (lf 98531217785703672605851654) (lf 1103466580228128776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 747672310303211528) (lf 7315693613) (lf 7315693613)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 14228185172) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1103478675795738646) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 7305604288900155785236) (lf 2039993) (lf 2039993))) (node (node (lf 1140957193) (lf 125353654567012) (lf 1140957193) (lf 1140957193)) (node (lf 65425170161703) (lf 918836585679126586) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321741) (lf 134702523826218) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 765696604417376282) (lf 3260681) (lf 3260681))) (node (node (lf 101715094462613) (lf 12214255656) (lf 101715094462613) (lf 101715094462613)) (node (lf 140750441906360) (lf 1117002666804592712) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676933) (lf 5460866824533992112136) (lf 15906676933) (lf 15906676933)) (lf 3547567)) (node (node (lf 15235063971) (lf 8265123224305089069100) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1130512367248523272) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538181550126) (lf 1071957875511640072) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3449251))) (node (node (node (lf 1122313) (lf 1008906381418037302) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1827015) (lf 765696606900404250) (lf 1827015) (lf 1827015)) (node (lf 2105589) (lf 792714903646765076) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719513) (lf 7822320312737077985344) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451407) (lf 1103489672657010736) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 891813892295540772) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1008911876090232872) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 9371981929517390020684) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015)) (lf 3211601)) (node (node (lf 1026915284114751620) (lf 12214681654) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6241787981) (lf 1103473177566429196) (lf 6241787981) (lf 6241787981)) (node (lf 974899) (lf 6493920523659648335884) (lf 974899) (lf 974899)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 102263909990440) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 12885770304) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1130488178797658132) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 6272631652368769122316) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112709673787525) (lf 105562445267008) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 1646745) (lf 137999715647524) (lf 1646745) (lf 1646745)) (node (lf 140204310388959) (lf 828753600967917590) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83572884127876) (lf 8412580072309605793816) (lf 83572884127876) (lf 83572884127876)) (node (lf 1126003273486450858) (lf 1144019866924957760) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9371954918371161129118) (lf 138001863180350) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162411) (lf 891803991053746214) (lf 3162411) (lf 3162411))) (node (node (lf 778271) (lf 125355869110316) (lf 778271) (lf 778271)) (node (lf 125907840311429) (lf 16845283390) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030211084331) (lf 6125057697579801018376) (lf 61030211084331) (lf 61030211084331)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 900814492802809900) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 126457528238156) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502292496) (lf 81372115501076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130743) (lf 891789697402585100) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 116557561544788) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 7379562422871689527354) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 137999849865254) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 891795194960723990) (lf 3195139) (lf 3195139))) (node (node (lf 10671562903) (lf 8412724187497681911832) (lf 10671562903) (lf 10671562903)) (node (lf 69823216672799) (lf 8265123239698251857992) (lf 69823216672799) (lf 69823216672799)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 107764488208452) (lf 3522871) (lf 3522871))) (node (node (lf 794689) (lf 8265042159511796252716) (lf 794689) (lf 794689)) (node (lf 15503843527) (lf 1103473177297993736) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 765686708812726280) (lf 1941677) (lf 1941677)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 139652607492186) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308438262509879364) (lf 134700241240086) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007707) (lf 6493992585651732906004) (lf 1007707) (lf 1007707))) (node (node (lf 139273) (lf 139647305891946) (lf 139273) (lf 139273)) (node (lf 11437512780695877238806) (lf 8265123232001670463546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761933) (lf 1130511270018580522) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 101165405175834) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 13690830888) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 954875278302806092) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 6272523563778688778248) (lf 61029808365607) (lf 61029808365607)) (lf 3227975)) (node (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 13490495625) (lf 1130525561388253192) (lf 13490495625) (lf 13490495625)) (node (lf 17114718415) (lf 999873890375680008) (lf 17114718415) (lf 17114718415)) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 900822189384204346) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 7084387493895012302902) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1630359) (lf 138001058578458) (lf 1630359) (lf 1630359)) (node (lf 2007277) (lf 101165002522644) (lf 2007277) (lf 2007277))) (node (node (lf 3422773267) (lf 116558433779736) (lf 3422773267) (lf 3422773267)) (node (lf 136352328261814) (lf 9371846814931498893376) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357932668928030) (lf 138000521101360) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277083) (lf 882795692287361060) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 1008918473160097832) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505150531) (lf 9150611997831264501844) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 5682272789415183171592) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)) (node (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 1130500272888872972) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 7305577262904345001996) (lf 679987) (lf 679987)) (lf 10201653272)))) (node (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 116561655005256) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1130494775867523092) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 6272640659568023879692) (lf 2040053) (lf 2040053))) (node (node (lf 918813498284261508) (lf 918844284475113544) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605737) (lf 9150503894947532996662) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101239449) (lf 134701180911652) (lf 15101239449) (lf 15101239449)) (node (lf 1153061709118554334) (lf 7305703369191469744150) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 116558232961156) (lf 7527172385566955733016) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 8265060189303468556360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348688) (lf 16844980286) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309867) (lf 891806190077001770) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 139649520484396) (lf 4228112407) (lf 4228112407)) (node (lf 8412634141899923931268) (lf 1103458883646619656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 7305649318299359805448) (lf 7449960491) (lf 7449960491)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 1116987274916986924) (lf 4630618117) (lf 4630618117)) (node (lf 837764100167843978) (lf 119860995244116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1130534358286712852) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 675621313334919188) (lf 2023655) (lf 2023655))) (node (node (lf 1302663) (lf 1035947770391609434) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 864793390150582330) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241050) (lf 134701315129382) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3318163) (lf 7305649328194964455450) (lf 3318163) (lf 3318163))) (node (node (lf 12282224791) (lf 1116976278525526040) (lf 12282224791) (lf 12282224791)) (node (lf 96114251522628260181950494) (lf 9371927884122838220872) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13134604257418382426148) (lf 1130525565549002822) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522875) (lf 130854232637520) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 1103478674856214536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 792708306576998408) (lf 1957999) (lf 1957999)) (lf 3359091))) (node (node (node (lf 73735) (lf 1138794) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 136354475212896) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916741) (lf 1130512368188047382) (lf 14295916741) (lf 14295916741)) (node (lf 2056379) (lf 738671708118220820) (lf 2056379) (lf 2056379))) (node (node (lf 663569) (lf 1008889885857480728) (lf 663569) (lf 663569)) (node (lf 135802102669479) (lf 9150566947541339553850) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 138000118448170) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535))) (node (node (lf 12416393353) (lf 15301640232) (lf 12416393353) (lf 12416393353)) (node (lf 5570617411) (lf 8412697194487219961932) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 5534689829625983565832) (lf 65427854647335) (lf 65427854647335)) (lf 3490121)) (node (node (lf 55528088969251) (lf 1144008871808679980) (lf 55528088969251) (lf 55528088969251)) (node (lf 7181393999) (lf 1103463281961631756) (lf 7181393999) (lf 7181393999)) (node (lf 2105583) (lf 999873890375827464) (lf 2105583) (lf 2105583)) (lf 3416479))) (node (node (node (lf 684626317392527492) (lf 1008908577555300359) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 8486340043499488362550) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 137999044706330) (lf 16577716423) (lf 16577716423)) (node (lf 1941693) (lf 891794095449096212) (lf 1941693) (lf 1941693))) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261784) (lf 9150503900445091135552) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 16443179070) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 828759099599880230) (lf 3178785) (lf 3178785))) (node (node (lf 8043618172539877081226) (lf 1144034160575987752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042054213) (lf 9150593986731289870426) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 828744803935240200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359067)) (node (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 1130511268005314572) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 5682272791614206427148) (lf 2007251) (lf 2007251)) (lf 918817895927611416))))) (node (node (node (node (node (lf 286725) (lf 1035911486239457304) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137707148) (lf 1103503963892465676) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 1116994971498381370) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8043645207327418089526) (lf 4228243495) (lf 4228243495)) (node (lf 1745097) (lf 1103475378200330276) (lf 1745097) (lf 1745097)) (node (lf 69826975227967) (lf 6272586621870053474326) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12013756563) (lf 7084369463003828371480) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 9150566950839874437184) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14967070927) (lf 16443179088) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 761877) (lf 102266124582956) (lf 761877) (lf 761877)) (node (lf 112713432342723) (lf 9150621011627589025888) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 8191029983444245594120) (lf 1892553) (lf 1892553)) (lf 3318163))) (node (node (node (lf 1597579) (lf 126453166161960) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 13422641224) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040845519) (lf 134700107022356) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7305703363693911605260) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 981896878281670732) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 9150593966940080570422) (lf 11879702701) (lf 11879702701)) (node (lf 6376104027) (lf 1130534359360454692) (lf 6376104027) (lf 6376104027)) (node (lf 2105593) (lf 101165136740374) (lf 2105593) (lf 2105593))) (node (node (lf 84022336846697872777953286) (lf 8412634115505134338072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 9371864833728054919240) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 882802289357127728) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 8264979109117012951084) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 1130484879457419272) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742797) (lf 747672309095251976) (lf 7315742797) (lf 7315742797)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 12886040640) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1794259) (lf 1130494776001740822) (lf 1794259) (lf 1794259)) (node (lf 206716307161204) (lf 828747003763834900) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 123154631311456) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 900822187169611834) (lf 34638307680295) (lf 34638307680295)) (node (lf 6241869901) (lf 1130534359494672422) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 828755800259641370) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 1008900880973791272) (lf 1677910025) (lf 1677910025)) (node (lf 141300197695665) (lf 9150611991234194735176) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789637) (lf 134706147213392) (lf 15369789637) (lf 15369789637)) (lf 3350935)) (node (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 137997836599304) (lf 13490512069) (lf 13490512069)) (node (lf 69826438291535) (lf 891813890416492552) (lf 69826438291535) (lf 69826438291535)) (lf 3375481))) (node (node (node (lf 1237127) (lf 918834388870463542) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 139653278580836) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827027) (lf 1130534358420930582) (lf 1827027) (lf 1827027)) (node (lf 2056429) (lf 6494019607249497178132) (lf 2056429) (lf 2056429))) (node (node (lf 96766755176584) (lf 8412490000317058220056) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076626847213796245654) (lf 1035930175990972474) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 138001058758704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 792723699739787300) (lf 3162391) (lf 3162391))) (node (node (lf 6107127827) (lf 981886979388424232) (lf 6107127827) (lf 6107127827)) (node (lf 14161584323) (lf 1026932872340865100) (lf 14161584323) (lf 14161584323)) (node (lf 15504007335) (lf 828743704423596040) (lf 15504007335) (lf 15504007335)) (lf 3457357)) (node (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486246157188972610) (lf 1130488178260787212) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1007735) (lf 6051198665889813790732) (lf 1007735) (lf 1007735)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 94567328481320) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 123158187999296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 663631) (lf 1103464382010146836) (lf 663631) (lf 663631)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 24740152582149) (lf 1008911878976176192) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 7822320307239519846454) (lf 11879702695) (lf 11879702695)) (node (lf 2040033) (lf 134702523777060) (lf 2040033) (lf 2040033)) (node (lf 14093884496544902529086) (lf 828752501456273430) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704425491) (lf 7379535382582227583000) (lf 5704425491) (lf 5704425491)) (node (lf 103916399648923) (lf 9150593972437638709312) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612319) (lf 134706147819630) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 891803990382592038) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 116559775957036) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 137999716098084) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040009) (lf 828747002958528520) (lf 2040009) (lf 2040009)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 819749699509993516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783114616866) (lf 119860458373196) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 53331750363153) (lf 1103490770289606676) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 101164465651724) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1144026464867303500) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 9371981917422762115126) (lf 12953460881) (lf 12953460881)) (node (lf 6107586587) (lf 134702523793446) (lf 6107586587) (lf 6107586587)) (node (lf 17248821441) (lf 82468741300246) (lf 17248821441) (lf 17248821441))) (node (node (lf 87421443301523) (lf 9371864807339775852568) (lf 87421443301523) (lf 87421443301523)) (node (lf 69823216705591) (lf 8486457146985404858440) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 108863999754302) (lf 3359031) (lf 3359031))) (node (node (lf 794649) (lf 8265006130714777223212) (lf 794649) (lf 794649)) (node (lf 12027736546106405347334) (lf 1130488177992351752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315497005) (lf 8191102041038283653128) (lf 7315497005) (lf 7315497005)) (lf 3211631))) (node (node (node (lf 11074117765) (lf 14630871130) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 126458467762266) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 1130500273559961622) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 693635711844433940) (lf 2056315) (lf 2056315))) (node (node (lf 139277) (lf 1117019160485757030) (lf 139277) (lf 139277)) (node (lf 65424633159703) (lf 9371864826031473524794) (lf 65424633159703) (lf 65424633159703)) (node (lf 794717) (lf 138001058709546) (lf 794717) (lf 794717)) (node (lf 3293449) (lf 7305703371390492999706) (lf 3293449) (lf 3293449))) (node (node (lf 10268893333) (lf 12482723880) (lf 10268893333) (lf 10268893333)) (node (lf 140750441906352) (lf 8043735291414593568844) (lf 140750441906352) (lf 140750441906352)) (node (lf 15369543845) (lf 5534653800828964536328) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 11476983971) (lf 8486484153190006341676) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 134699301863432) (lf 13490512009) (lf 13490512009)) (node (lf 17114718439) (lf 882780298319216648) (lf 17114718439) (lf 17114718439)) (lf 3473785))) (node (node (node (lf 40133852209157) (lf 1035927978913873974) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707655931444491223180) (lf 16643981418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 2023647) (lf 1130496975293464602) (lf 2023647) (lf 2023647)) (node (lf 2105581) (lf 101165002375188) (lf 2105581) (lf 2105581))) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 8043681241621995257920) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451359) (lf 1103490772168654896) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 101166076264484) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426501148690) (lf 1116998268757737512) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1017928977795809475) (lf 1117004865827848268) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 16577781927) (lf 666607517010395144) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 125355399856260) (lf 136351656640566) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315529805) (lf 1130494775330652172) (lf 7315529805) (lf 7315529805)) (node (lf 1007715) (lf 828743704692031500) (lf 1007715) (lf 1007715)) (lf 100064886702087)))) (node (node (node (node (lf 1204357) (lf 109960223064104) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 136352327729216) (lf 22542605918217) (lf 22542605918217)) (node (lf 647239) (lf 1103472078591655956) (lf 647239) (lf 647239)) (node (lf 991349) (lf 7231862344203410636812) (lf 991349) (lf 991349))) (node (node (lf 112711552868493) (lf 1116998269764829248) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 9371846809433940754486) (lf 16040452263) (lf 16040452263)) (node (lf 2039961) (lf 1103489671851704356) (lf 2039961) (lf 2039961)) (node (lf 9445881521099734106334) (lf 7305658333195195957270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 954846693886673028) (lf 864774698452910104) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126003273486450842) (lf 9372062987713613070400) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843297) (lf 134703462531134) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 8191246172719034187814) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 138001863581764) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930565173291) (lf 828752500516749320) (lf 59930565173291) (lf 59930565173291)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 13691076684) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396644407632502259728) (lf 137998642053140) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783975) (lf 5682272796012252938260) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 1144030862913814612) (lf 1302667) (lf 1302667)) (node (lf 3959840803) (lf 8043645209526441345082) (lf 3959840803) (lf 3959840803)) (node (lf 1126021967399051474) (lf 1103489671985922086) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3227907) (lf 999881586957221910) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 1008889886529028120) (lf 12282175639) (lf 12282175639)) (node (lf 96111964126363120197550110) (lf 8412697192288196706376) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1035953273856082082) (lf 134703462613062) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 108863999836230) (lf 3359035) (lf 3359035))) (node (node (lf 6510092313) (lf 900814490588217388) (lf 6510092313) (lf 6510092313)) (node (lf 8486430125394151096454) (lf 1130494775062216712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 828759097586614280) (lf 15906676941) (lf 15906676941)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 15436177510) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 137998776123414) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007675) (lf 828752501322055700) (lf 1007675) (lf 1007675))) (node (node (lf 3288473609) (lf 1144050654123114616) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 8412697184591615311930) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 1103490771766001706) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 14227767336) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 7231754255613330292744) (lf 56631493189671) (lf 56631493189671)) (lf 3260743)) (node (node (lf 15235113123) (lf 1008900881645305900) (lf 15235113123) (lf 15235113123)) (node (lf 1646729) (lf 1103512759717183496) (lf 1646729) (lf 1646729)) (node (lf 17114718383) (lf 882780299124572168) (lf 17114718383) (lf 17114718383)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 918836587625283642) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 7379535399074901999670) (lf 1433647) (lf 1433647)) (node (lf 2023575) (lf 137999044558874) (lf 2023575) (lf 2023575)) (node (lf 2007261) (lf 891794094777942036) (lf 2007261) (lf 2007261))) (node (node (lf 5570256915) (lf 119856968712216) (lf 5570256915) (lf 5570256915)) (node (lf 1116998273120780440) (lf 8265060184905422045248) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913288357382577569822) (lf 1103503966308384816) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3293467) (lf 891802891542118436) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 1026932871938015272) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55531042021443) (lf 9371972926716181774420) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805726941351) (lf 6051207670890045292552) (lf 135805726941351) (lf 135805726941351)) (lf 3424597)) (node (node (lf 30239321546787) (lf 112162668904506) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315496973) (lf 134702523580428) (lf 7315496973) (lf 7315496973)) (node (lf 111830139851395718072385586) (lf 666609716033650700) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 10201686040)))) (node (node (node (node (lf 1335431) (lf 119856096297000) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 119860189937736) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 1103475377126588436) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 828753600296828940) (lf 2007269) (lf 2007269))) (node (node (lf 7527046280383705464964) (lf 981894679258415176) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 9371864823832450269238) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711852185) (lf 137999715794980) (lf 16711852185) (lf 16711852185)) (node (lf 17249067257) (lf 792716003158392854) (lf 17249067257) (lf 17249067257))) (node (node (lf 116558434312324) (lf 8043681219631762702360) (lf 116558434312324) (lf 116558434312324)) (node (lf 12953559227) (lf 8412634141893413404744) (lf 12953559227) (lf 12953559227)) (node (lf 15101321437) (lf 138003608223806) (lf 15101321437) (lf 15101321437)) (node (lf 3326251) (lf 882806693846089776) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 8264961094718503436332) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 1130480481410842632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181459499) (lf 738665111048454152) (lf 7181459499) (lf 7181459499)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 1144008872681259052) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 123159530176596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5704933395) (lf 1130488178931875862) (lf 5704933395) (lf 5704933395)) (node (lf 16577781943) (lf 8191029990041315360788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 119856096428122) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 9150449853951027707962) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 137999850012710) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 1143997876692402200) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1581121) (lf 8486511190180933402696) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 1103512763877933126) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3162431) (lf 891820483057057854) (lf 3162431) (lf 3162431))) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324327) (lf 8191147077034557440008) (lf 69826438324327) (lf 69826438324327)) (lf 3391859))) (node (node (node (lf 188423) (lf 16644137080) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 139653010145376) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916693) (lf 134700241387542) (lf 14295916693) (lf 14295916693)) (node (lf 1007725) (lf 6494001592850987663380) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 94568200896536) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 9371927876426256826426) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 1130525563669954602) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303))) (node (node (lf 828746454143238280) (lf 15435874344) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6644359235) (lf 981896876067078220) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 5682263782215928414216) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3195211)) (node (node (lf 55528357437477) (lf 105565330604086) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181393987) (lf 1130484879725854732) (lf 7181393987) (lf 7181393987)) (node (lf 1958065) (lf 1071931485487497224) (lf 1958065) (lf 1958065)) (lf 3441021))) (node (node (node (lf 7379382255801213173892) (lf 1026922978950807610) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 837769593363054646) (lf 7449485359) (lf 7449485359)) (node (lf 14966907031) (lf 1130525562596212762) (lf 14966907031) (lf 14966907031)) (node (lf 1810621) (lf 8191246162823429537812) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 10201415704) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 8265096213702441074752) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 16845832254) (lf 17114603743) (lf 17114603743)) (node (lf 3244321) (lf 7305703377987562766374) (lf 3244321) (lf 3244321))) (node (node (lf 221205) (lf 1117015860944044072) (lf 221205) (lf 221205)) (node (lf 55531042086981) (lf 9371954915616207143002) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 675614715057192968) (lf 1892581) (lf 1892581)) (lf 3391835)) (node (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 1103490769752735756) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7305586270103599759372) (lf 2007219) (lf 2007219)) (lf 954846692946640920))))) (node (node (node (node (node (lf 548869) (lf 83571944275992) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 1130525561656688652) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056419) (lf 6493947545257412608012) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 1144016569262653498) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 864791191127326774) (lf 7449468967) (lf 7449468967)) (node (lf 2040021) (lf 1130496975964553252) (lf 2040021) (lf 2040021)) (node (lf 69826975096895) (lf 828747003898052630) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161240211) (lf 7379517368183718068248) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 9371927879724791709760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587355) (lf 16845832272) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 101166210482214) (lf 3211559) (lf 3211559))) (node (node (lf 761869) (lf 105564659515436) (lf 761869) (lf 761869)) (node (lf 117111747289283) (lf 1144039658134257764) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999689) (lf 8781325793804024987656) (lf 16711999689) (lf 16711999689)) (lf 3342687))) (node (node (node (lf 1335443) (lf 9329000488) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 136352864600136) (lf 58827831877675) (lf 58827831877675)) (node (lf 130856783569094) (lf 137998641905684) (lf 130856783569094) (lf 130856783569094)) (node (lf 8121147447) (lf 101164465504268) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 1008918476045942860) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 9371954895824997842998) (lf 12953460911) (lf 12953460911)) (node (lf 6241869851) (lf 1130496976098770982) (lf 6241869851) (lf 6241869851)) (node (lf 17249018049) (lf 999900282413105174) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256524826167014998022) (lf 8486421091800106762264) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244527) (lf 8043735289215570313288) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 107759991914564) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 891809488611885104) (lf 3211569) (lf 3211569))) (node (node (lf 122056462254230) (lf 837764095804915756) (lf 122056462254230) (lf 122056462254230)) (node (lf 56630151028807) (lf 1103464381204840456) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742765) (lf 7231871349203642138632) (lf 7315742765) (lf 7315742765)) (lf 3441003))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1103475377260806166) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 693635710636474388) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7600842271574581133446) (lf 1117015861950873696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 9371846811632964010042) (lf 30239992635415) (lf 30239992635415)) (node (lf 761947) (lf 1103478677137915946) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 765696603209416730) (lf 3211529) (lf 3211529))) (node (node (lf 1677893641) (lf 1026915279751708712) (lf 1677893641) (lf 1677893641)) (node (lf 106115490054320) (lf 1035937872572366920) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789605) (lf 138004682096720) (lf 15369789605) (lf 15369789605)) (lf 3440961)) (node (node (lf 11476967587) (lf 8265096202707324796972) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 1103489669972656136) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 101164197216264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3408249))) (node (node (node (lf 1368199) (lf 954863185889493046) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 15435907174) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728711) (lf 1130493676758532122) (lf 1728711) (lf 1728711)) (node (lf 2056413) (lf 7305676346494193844244) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 9150359763266782461976) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 1144016568390074426) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825498701903) (lf 134701986070576) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 101166076117028) (lf 3211543) (lf 3211543))) (node (node (lf 6107389979) (lf 102261695397928) (lf 6107389979) (lf 6107389979)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 16577847527) (lf 666607515802435592) (lf 16577847527) (lf 16577847527)) (lf 3490125)) (node (node (lf 94569074278532) (lf 125356540198966) (lf 94569074278532) (lf 94569074278532)) (node (lf 1679437) (lf 1103472078054785036) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 6124985642184786214924) (lf 974947) (lf 974947)) (lf 3383707)))) (node (node (node (node (lf 9518817198302440767492) (lf 1105960) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035927981531652230) (lf 125357211287616) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1130485979774369812) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 5167751181) (lf 1035933476472012864) (lf 5167751181) (lf 5167751181)) (node (lf 16040468655) (lf 8265042165009354391606) (lf 16040468655) (lf 16040468655)) (node (lf 1843353) (lf 138001058660388) (lf 1843353) (lf 1843353)) (node (lf 14093884496544902398014) (lf 7305649325995941199894) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5704458261) (lf 837753100688637976) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 9371954901322555981888) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587343) (lf 138004682702958) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 7305793449980110340134) (lf 3326247) (lf 3326247))) (node (node (lf 253975) (lf 119858310889516) (lf 253975) (lf 253975)) (node (lf 125908377247941) (lf 138000118751274) (lf 125908377247941) (lf 125908377247941)) (node (lf 136354878750920) (lf 7231817306008113594376) (lf 136354878750920) (lf 136354878750920)) (lf 3514795))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 1089541) (lf 1089541)) (node (lf 10994736881380318609451) (lf 123158993305676) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 101553310987325458780586000) (lf 81371712847892) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 7305793435686459179020) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302673) (lf 981901276328181844) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 1144014369366818870) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961242) (lf 138001058676774) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 7305793441184017317910) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 9150566928849641881624) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705583) (lf 954873079279550536) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 12348686398) (lf 3408183) (lf 3408183))) (node (node (lf 532497) (lf 864785693569187884) (lf 532497) (lf 532497)) (node (lf 12027736546106338197510) (lf 1103472077786349576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941733) (lf 8781397851398063046664) (lf 1941733) (lf 1941733)) (lf 3244399))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 14630600794) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 134702523662358) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 6125057704176870785044) (lf 1040507) (lf 1040507))) (node (node (lf 3288473613) (lf 1117019160754192486) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 8265096210403906191418) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 138000118300714) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 101165405028378) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 12885426216) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441873584) (lf 8265096220299510841420) (lf 140750441873584) (lf 140750441873584)) (node (lf 9003074083391570215076) (lf 5682227753418909384712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 12013854883) (lf 981879283881033772) (lf 12013854883) (lf 12013854883)) (node (lf 1646789) (lf 137997836746760) (lf 1646789) (lf 1646789)) (node (lf 16040911055) (lf 891787497708175368) (lf 16040911055) (lf 16040911055)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 100064887128118) (lf 22541666230281) (lf 22541666230281)) (node (lf 8707709976289488486540) (lf 17046683754) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1826967) (lf 1130500273828397082) (lf 1826967) (lf 1826967)) (node (lf 2105565) (lf 882806691967041556) (lf 2105565) (lf 2105565))) (node (node (lf 3422740499) (lf 109961363914776) (lf 3422740499) (lf 3422740499)) (node (lf 136901614297241) (lf 8412616123096857378880) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913153249393756454942) (lf 1130512369932877872) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326231) (lf 891802890870964260) (lf 3326231) (lf 3326231))) (node (node (lf 120409073901723) (lf 981894675969933352) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1144026463994724428) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8191020976244990836744) (lf 15503777959) (lf 15503777959)) (lf 3342673)) (node (node (lf 1026915284114751620) (lf 139650191573046) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436448781) (lf 1130496974353940492) (lf 5436448781) (lf 5436448781)) (node (lf 1007699) (lf 666609714825691148) (lf 1007699) (lf 1007699)) (lf 83571943735320)))) (node (node (node (node (lf 1335429) (lf 112159246352424) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 139650862661696) (lf 26940786663433) (lf 26940786663433)) (node (lf 778319) (lf 1130493676355878932) (lf 778319) (lf 778319)) (node (lf 958565) (lf 7305649320498383061004) (lf 958565) (lf 958565))) (node (node (lf 112711552835717) (lf 1144019867529101376) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 8486421108292781178934) (lf 1450033) (lf 1450033)) (node (lf 15101239497) (lf 1103490771363348516) (lf 15101239497) (lf 15101239497)) (node (lf 1153061709118619886) (lf 747680006884605974) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 116558434312338) (lf 9150449835259330035736) (lf 116558434312338) (lf 116558434312338)) (node (lf 1126003273486385306) (lf 7822338331533634011208) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510338129) (lf 138001997414462) (lf 6510338129) (lf 6510338129)) (node (lf 3244331) (lf 999890383050244134) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 11543593004) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167502018) (lf 138001997799494) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742763) (lf 738665109840494600) (lf 7315742763) (lf 7315742763)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 136353133035596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396644407632368042000) (lf 1130525562193559572) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089207) (lf 828744804740546580) (lf 2089207) (lf 2089207))) (node (node (lf 1433739) (lf 1008926172627337306) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 8265006138411358617658) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675162) (lf 1103490771497566246) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3252619) (lf 6272631660065350516762) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 9150593950447406153752) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608856825886) (lf 981894677043822664) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1876069) (lf 138001997496390) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 1071965575314260038) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207314849808) (lf 9150485875051465343020) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1646665) (lf 1103475376321282056) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7231916385199915925512) (lf 15906676909) (lf 15906676909)) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 868359) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511147) (lf 126458870415456) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726246480931749908) (lf 1103489670912180246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 7231862348601457147924) (lf 2089211) (lf 2089211))) (node (node (lf 5435957257) (lf 10200875032) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 8486484160886587736122) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 1130512369530224682) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 882790194729222170) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 14630469672) (lf 10268876937) (lf 10268876937)) (node (lf 565315) (lf 9371900864724097204300) (lf 565315) (lf 565315)) (node (lf 65428391780391) (lf 7305541231908302716936) (lf 65428391780391) (lf 65428391780391)) (lf 3293511)) (node (node (lf 8338730055520019054755) (lf 1026915280154820652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537475) (lf 1130534357481406472) (lf 6107537475) (lf 6107537475)) (node (lf 1144045712428351662) (lf 8781532959386884407304) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 918836587893719098) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 7527109351664846848054) (lf 3288719403) (lf 3288719403)) (node (lf 14967005383) (lf 1103490770692259866) (lf 14967005383) (lf 14967005383)) (node (lf 2007229) (lf 7305793440084505690132) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 8486421113790339317824) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 1130525564072607792) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 981886983952621706) (lf 1117004865827602472) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 46734412161093) (lf 8486511200076538052698) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 6124994647185017716744) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 56628540153895) (lf 119859250413626) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 137998105034764) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 8191020978444014092300) (lf 2023669) (lf 2023669)) (lf 864774700399067160)))) (node (node (node (node (lf 1597575) (lf 123154362794024) (lf 1597575) (lf 1597575)) (node (lf 1333091880732508168) (lf 123158724870216) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449862223) (lf 1130496974890811412) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7305658327697637818380) (lf 2007253) (lf 2007253))) (node (node (lf 918828891648401546) (lf 109960491778120) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215841098488869093392) (lf 8265123229802647207990) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950489) (lf 1103503965503078436) (lf 16711950489) (lf 16711950489)) (node (lf 2105599) (lf 101165136592918) (lf 2105599) (lf 2105599))) (node (node (lf 1237015) (lf 8265042148516679974936) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 8486421118188385828936) (lf 12685107373) (lf 12685107373)) (node (lf 17248821471) (lf 134706147213374) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 101166881570864) (lf 3391789) (lf 3391789))) (node (node (lf 6375858207) (lf 8412535047308448284716) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 666607519493423112) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 109412288176133265261609002) (lf 6272640657369000624136) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408231))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 1103472078725873686) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 6051225691885624573972) (lf 2023607) (lf 2023607))) (node (node (lf 1695879) (lf 1144034161180262490) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 7527172404258653405242) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1103503965637296166) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 828753601236353050) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 11543085096) (lf 1253401) (lf 1253401)) (node (lf 4362592305) (lf 1008916274808094792) (lf 4362592305) (lf 4362592305)) (node (lf 13134604253569890156580) (lf 1130534361642156102) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 107757508788286) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 134702523547656) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 8781442887394336833544) (lf 61030076833871) (lf 61030076833871)) (lf 3424627))) (node (node (node (lf 319495) (lf 837769590141796359) (lf 319495) (lf 319495)) (node (lf 103915728511141) (lf 126459138850916) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832804037) (lf 137998776270870) (lf 14832804037) (lf 14832804037)) (node (lf 893021) (lf 828753600833699860) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 7084324427007554584600) (lf 9731940489) (lf 9731940489)) (node (lf 828762948696850582) (lf 8486511182484352008250) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832804045) (lf 1103512761998884906) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 747687703466000420) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 868392) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 8412724216084984234060) (lf 680003) (lf 680003)) (node (lf 13208400242012121219110) (lf 6051198663690790535176) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244363)) (node (node (lf 10773096719422698307588) (lf 109963377180726) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1486237360290627650) (lf 1103464381473275916) (lf 1486237360290627650) (lf 1486237360290627650)) (node (lf 1941681) (lf 8781650052977196253192) (lf 1941681) (lf 1941681)) (lf 3473789))) (node (node (node (lf 900799099506311300) (lf 1035930178205564986) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150422830154240180278) (lf 3154468903) (lf 3154468903)) (node (lf 16577716375) (lf 1130534358689366042) (lf 16577716375) (lf 16577716375)) (node (lf 9445858999802391134396) (lf 8781541973183208931348) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 8412670166292385923136) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321375) (lf 134703329247300) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 792724799251415078) (lf 3277089) (lf 3277089))) (node (node (lf 221197) (lf 1117018059967332392) (lf 221197) (lf 221197)) (node (lf 97926090784102505085681668) (lf 1035947768177016922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 7231799291609604079624) (lf 16711999717) (lf 16711999717)) (lf 3440987)) (node (node (lf 88858040197222780681601030) (lf 12483117114) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129757137707204) (lf 1130512367516958732) (lf 129757137707204) (lf 129757137707204)) (node (lf 2056439) (lf 675616915288408076) (lf 2056439) (lf 2056439)) (lf 981868290710913048))))) (node (node (node (node (node (lf 286739) (lf 1116976279532273688) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 116561118134336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097415308) (lf 1103512759985618956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056403) (lf 828747003226963980) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 918839886160166976) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 9150449851752004452406) (lf 7449600047) (lf 7449600047)) (node (lf 1745049) (lf 1103478676735262756) (lf 1745049) (lf 1745049)) (node (lf 69826438225983) (lf 7305604289999667413014) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 9371765728147973521432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 8412724209487914467392) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14967070879) (lf 134705074077790) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 999900283486847014) (lf 3227943) (lf 3227943))) (node (node (lf 1279072873453092876) (lf 109962706092076) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 125907840311491) (lf 137998105485324) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 6125012661583527231496) (lf 2040037) (lf 2040037)) (lf 3408225))) (node (node (node (lf 1597587) (lf 136348502523944) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412361) (lf 1103489670777962516) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 882806691430170636) (lf 8523800679) (lf 8523800679))) (node (node (lf 9961593105864873607174) (lf 112159515033676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12953460909) (lf 1026920777712959542) (lf 12953460909) (lf 12953460909)) (node (lf 6376087635) (lf 1103478676869480486) (lf 6376087635) (lf 6376087635)) (node (lf 2105569) (lf 1071957876451164182) (lf 2105569) (lf 2105569))) (node (node (lf 10256632915856673923078) (lf 918817893981454360) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956091) (lf 8265096218100487585864) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181492323) (lf 134703328395332) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 999895880608383024) (lf 3244337) (lf 3244337))) (node (node (lf 532511) (lf 7527136367765052981292) (lf 532511) (lf 532511)) (node (lf 12027628456416746422278) (lf 1130485978969063432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315693645) (lf 7305658325498614562824) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 13691347020) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 123159932829786) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728659) (lf 1130496975025029142) (lf 1728659) (lf 1728659)) (node (lf 25233924212) (lf 7231817312605183361044) (lf 25233924212) (lf 25233924212))) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8486421110491804434490) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321749) (lf 1130500274902138922) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 7305676349792728727578) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 1116987273641295912) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620096901296) (lf 9371981927318366765128) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 125909316706469) (lf 1130534363252768862) (lf 125909316706469) (lf 125909316706469)) (lf 3522881)) (node (node (lf 12013838499) (lf 954857686116761644) (lf 12013838499) (lf 12013838499)) (node (lf 1646791) (lf 1103490769484300296) (lf 1646791) (lf 1646791)) (node (lf 13503584176538449985582) (lf 999900281473581064) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3424633))) (node (node (node (lf 1630343) (lf 981884783653765174) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728663) (lf 1130494776270176282) (lf 1728663) (lf 1728663)) (node (lf 2056381) (lf 7305703368091958116372) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9372062984415078187066) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701855) (lf 138000520953904) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 882806693040783396) (lf 3227927) (lf 3227927))) (node (node (lf 50029859659795) (lf 1144016568389681192) (lf 50029859659795) (lf 50029859659795)) (node (lf 14161600707) (lf 9371972922318135263308) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (lf 3178833)) (node (node (lf 125355869642914) (lf 126456051843126) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436448837) (lf 1130493675819008012) (lf 5436448837) (lf 5436448837)) (node (lf 974931) (lf 6272559594774731063308) (lf 974931) (lf 974931)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 1138728) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 126456722931776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1103466581033435156) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 693631313797922828) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270329483268) (lf 1035933476740448320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 2040009) (lf 134701180764196) (lf 2040009) (lf 2040009)) (node (lf 14093884496544365527102) (lf 738672807629848598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5704425477) (lf 9371783742546483036184) (lf 5704425477) (lf 5704425477)) (node (lf 102816351084699) (lf 1116998268758081600) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587295) (lf 134703328297022) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 882796791798988838) (lf 3457321) (lf 3457321))) (node (node (lf 516127) (lf 123156845821996) (lf 516127) (lf 516127)) (node (lf 117111747289221) (lf 138000521404464) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 7305604282303086018568) (lf 7449976939) (lf 7449976939)) (lf 3375461))) (node (node (node (lf 872488965) (lf 864785695783780396) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318601250) (lf 125358016593996) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12396576851988690042896) (lf 134700107169812) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040055) (lf 882782498147827724) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 9372062982216054931510) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 134701314981926) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 882787995705966614) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 9371927857734559154200) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 9150539933640156676168) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 891820490707484740) (lf 3424567) (lf 3424567))) (node (node (lf 794641) (lf 7527172396562072010796) (lf 794641) (lf 794641)) (node (lf 13893181639) (lf 1130493675550572552) (lf 13893181639) (lf 13893181639)) (node (lf 1941709) (lf 7305676339897124077576) (lf 1941709) (lf 1941709)) (lf 3260783))) (node (node (node (lf 11074183301) (lf 15033524320) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 136354072559706) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 46734814781461) (lf 138001058545686) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 6272631656766815633428) (lf 1007723) (lf 1007723))) (node (node (lf 5435957261) (lf 136348770959466) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 8412670162993851039802) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761941) (lf 1103489672254357546) (lf 761941) (lf 761941)) (node (lf 3178765) (lf 891813891624452122) (lf 3178765) (lf 3178765))) (node (node (lf 10268893321) (lf 13422362664) (lf 10268893321) (lf 10268893321)) (node (lf 1153027620096901296) (lf 8486457149184428113996) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 15235080355) (lf 8412724198492798189612) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103503963624030216) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 74772159905800) (lf 16040911023) (lf 16040911023)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 1144014370239397942) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2023623) (lf 134702523695130) (lf 2023623) (lf 2023623)) (node (lf 2105533) (lf 891813891221798932) (lf 2105533) (lf 2105533))) (node (node (lf 5570224147) (lf 112160387203096) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897432) (lf 9150485886046581620800) (lf 105565532897432) (lf 105565532897432)) (node (lf 105785658228184424664121374) (lf 134701986218032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195163) (lf 7305793448880598712356) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 1117002666804314152) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734143692867) (lf 8412724220483030745172) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407143526599) (lf 8781316786604770230280) (lf 131407143526599) (lf 131407143526599)) (lf 3375445)) (node (node (lf 125355869642884) (lf 105565599039546) (lf 125355869642884) (lf 125355869642884)) (node (lf 7315497029) (lf 792710508083281932) (lf 7315497029) (lf 7315497029)) (node (lf 811091) (lf 7231790286609372577804) (lf 811091) (lf 811091)) (lf 10200743943)))) (node (node (node (node (lf 1597573) (lf 112159514787880) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 909391) (lf 1103473178103300116) (lf 909391) (lf 909391)) (node (lf 958549) (lf 738667310071709708) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 1144019867797536832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 918834386655871030) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950549) (lf 1130512369127571492) (lf 16711950549) (lf 16711950549)) (node (lf 1153061709118619870) (lf 765694405394120726) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 954846693886673028) (lf 9371810764144247308312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 8043699260418551283784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321745) (lf 16442327102) (lf 6510321745) (lf 6510321745)) (node (lf 3260715) (lf 7305703380186586021930) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 7822338331541218279556) (lf 138003608412254) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449960547) (lf 7231862342004387381256) (lf 7449960547) (lf 7449960547)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 2483134469) (lf 2483134469)) (node (lf 837765199746654346) (lf 139651667968076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1728595) (lf 1103512760522489876) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 7305586274501646270484) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695883) (lf 1035947770123173978) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 8486367067296275890234) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967399051418) (lf 1130512369261789222) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3260675) (lf 6493992588950267789338) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 9371954879332323426328) (lf 12282159251) (lf 12282159251)) (node (lf 96114251527134608588390430) (lf 9150566955237920948296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13134604257418382426180) (lf 1103503967784779846) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473723) (lf 122058139484240) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 7822338316140471222316) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1130496974085505032) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906480301) (lf 7305703361494888349704) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 1105927) (lf 1106026) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 15033253984) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308438262509764628) (lf 1103490770423824406) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056411) (lf 7305649324896429572116) (lf 2056411) (lf 2056411))) (node (node (lf 401425) (lf 864774695634141208) (lf 401425) (lf 401425)) (node (lf 101717107859607) (lf 981886980462428218) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 134701583564842) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 891797393983979546) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 15033172008) (lf 12416393365) (lf 12416393365)) (node (lf 581699) (lf 8265123241897275113548) (lf 581699) (lf 581699)) (node (lf 61029808136231) (lf 630578719991365640) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 7181393997) (lf 666609718516678668) (lf 7181393997) (lf 7181393997)) (node (lf 1958125) (lf 8781541966586139164680) (lf 1958125) (lf 1958125)) (lf 3391869))) (node (node (node (lf 79791760605869320014209030) (lf 981886982677020730) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288719399) (lf 8043618185729653817398) (lf 3288719399) (lf 3288719399)) (node (lf 14967005335) (lf 1130512368456482842) (lf 14967005335) (lf 14967005335)) (node (lf 1941725) (lf 882786896194338836) (lf 1941725) (lf 1941725))) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 918839884214009920) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202833862875) (lf 1130534360165761072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 7305676356389798494246) (lf 3522845) (lf 3522845))) (node (node (lf 981886983751221386) (lf 1144030862041055272) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55530505183301) (lf 1008926170412744794) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 6493929528659879837704) (lf 135805189808295) (lf 135805189808295)) (lf 3539285)) (node (node (lf 56628003266595) (lf 123157785346106) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114897932) (lf 1103489670241091596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007267) (lf 8781316788803793485836) (lf 2007267) (lf 2007267)) (lf 900803497418096664)))) (node (node (node (node (lf 1204363) (lf 125353386082344) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 125357748158536) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972615) (lf 134702523645972) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 747674509326467084) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 1144024265575612488) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 8486484158687564480566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867118911640) (lf 1130525563267301412) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249067233) (lf 882806692101259286) (lf 17249067233) (lf 17249067233))) (node (node (lf 30238247673875) (lf 900803495471939608) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559213) (lf 918844282260521032) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 138004682096702) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457325) (lf 891809487940730928) (lf 3457325) (lf 3457325))) (node (node (lf 10671579287) (lf 819749697295401004) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167501956) (lf 1103463281693196296) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1941613) (lf 6494001586253917896712) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 12483387450) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1130493676490096662) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 6125012668180596998164) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 1144034161448697946) (lf 1433759) (lf 1433759)) (node (lf 837769598262853778) (lf 8043681238323460374586) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321755) (lf 1130525563401519142) (lf 6510321755) (lf 6510321755)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567))) (node (node (lf 1677910037) (lf 837764092583575592) (lf 1677910037) (lf 1677910037)) (node (lf 175926223028272) (lf 9371954905720602493000) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076771388835266596) (lf 134705073340496) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 108857020432446) (lf 3277119) (lf 3277119))) (node (node (lf 3422904355) (lf 918828889097732140) (lf 3422904355) (lf 3422904355)) (node (lf 1477224663142137864) (lf 138001058430984) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076833839) (lf 101164197068808) (lf 61030076833839) (lf 61030076833839)) (lf 3473779))) (node (node (node (lf 581639) (lf 837769595577647158) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 15301689444) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295802005) (lf 1130525562327777302) (lf 14295802005) (lf 14295802005)) (node (lf 1711434936395595868) (lf 7305658332095684329492) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 7527046284777389129752) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685277862) (lf 1008908578226700346) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008927827197329612) (lf 1130534359763107882) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293455) (lf 828759099465662500) (lf 3293455) (lf 3293455))) (node (node (lf 6107160603) (lf 16643981352) (lf 6107160603) (lf 6107160603)) (node (lf 811075) (lf 1008918473831350348) (lf 811075) (lf 811075)) (node (lf 13208400238163494748198) (lf 6124985639985762959368) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3293515)) (node (node (lf 88255274378863047984037892) (lf 112162400469046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1486246156383649858) (lf 1130485979237498892) (lf 1486246156383649858) (lf 1486246156383649858)) (node (lf 2105521) (lf 5534689831825006821388) (lf 2105521) (lf 2105521)) (lf 3506557))) (node (node (node (lf 900803497552822404) (lf 102261695397895) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228243499) (lf 7379562420672666271798) (lf 4228243499) (lf 4228243499)) (node (lf 1108007568218308758) (lf 1103473179177041956) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2089087) (lf 999880487445594132) (lf 2089087) (lf 2089087))) (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 954868681233039424) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 134703463465030) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326241) (lf 101166210334758) (lf 3326241) (lf 3326241))) (node (node (lf 761883) (lf 136347495776296) (lf 761883) (lf 761883)) (node (lf 97926681079912863791333380) (lf 9371981937213971415130) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023753) (lf 7305586267904576503816) (lf 15504023753) (lf 15504023753)) (lf 3162463)) (node (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120960037978252) (lf 134699570298892) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651)) (lf 1008889888475185176))))))
set_option maxRecDepth 524288 in
private def p33453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x415c635823d0dd209fc0dd87b120b12ab684590a318e20ba44ae8c67155a084c0a68baaa0b31c5c115429f8212417c06b908b214631c409e82c112ba05440ac8c3b20b22eac02d9057042e08543718c6518ce1f4402581c30e4631cc0f28279067a08f414f493b8106037c12f8fda8d771aec3b6490d927624341938912a147428c63890a78c920be2851d0a31756018485480e1214d42a633386610695429e1e98080a14b072c147823aa147051447d50a191f60434520509f8516081a321c643213b197c3e287d90fad426e3db870ea13315b423f5091802605da845c9e92122422c32a832b14d9425e32482f4a03b02b405c901ca12b199c330909382920d2283cc61320f13eee1458fbaa12319644fe508b8cb227f484589e8a11f18843214fdd9fba1c52846c56d04191dee3ec877aa11742248468a6b0c96423c7ce908b0fcd423e32b8a4d09c6122c52b508d8c52192c30986430f8a422e3ec873520d1422632a8a6ca10f405c38a50858f921f1a841c6df014d420663981ef18a541fe62781ef18e141f6309862120f3191421c84c10f8a114c3b8c7d90ee13d9611d8ccc950b0cec32c8a8520f23d92588c659162141ee32a8659134a276419389ac96232a1455c4aad98ce31cc30485fd0cb230ec17382c714f62a1632a8a8506460cac5884a858caa2ab41938a84a0f30ca453d50779f920ca41505075882e347a839c0850cb208e411b8025017e3eb20f7c19f03dd41c6042906f8cae1964835506d810a195c32c8031184a41ae07b8176a0d30ac419583048fc71f943f18fa0a0cf16646354f599eb22eaa832c27504ee329203fc04300fd418e2ba847ea0c303748034fbd815a02cc7de505fa0be2f6c0bd8be2a0bf06040be8c1080ff018432a807900fe02c42c185d4a0bb19542ea84092021416e33185e0a0b306340c58c3aa0af048c07580e71821170e02e86dd0e12029c2e18202a0ab08ac829c0a71fce1c4a388c7d10e21414606e80789efb01147be504f8f821c1a826cc47183a2edc825c141024541261088215175d411e0a68078a08b05ec60e46c78f821b1a820c05d042a4102821c05b02491ad602d86b48e671f943995041806201c2368c7d30da13d5e7e1829c8d8317cc32f8f570f711a36360868ca07f184c3608fa0a07b34d423d8d40a0771f4c389502980ba40a281cc6d70fa21b3a81bc04d013540d606682490539401e04190068d5f00bc35c807503fe1b0c00586af0e9a0ea2807c7570d77029c35d86e08d731c0c38586af0d721b0c3aa900ea0671b6c053500fa01e01d2818c7c10ea140be38587830ea940b602e805f196d40ae0db823aa05306f40ff50278aae40961ab83aca047009411d41ef810a07ba810c0710002048a80fc6630cc21782392c6d10fa61c9280ec04300f1406e0be8bf0a03340540535013a026029a80bc7c10dcd405637387c10db5404e36e8f6f02451ad605386db0d6a1b9c0945011814e1b7c14f87298d721ca2807c005075140362dd8992a017020c7de50098fa21b8a803c041012d3f8602d8fe0a00b016c01980d10286400e0388fc1814e3f0436146f18f621bc2800c659039608ea7ffc54f07593ff60208ffb87a601f27e9cfd30e0515fe0e1807d041215fc0f54ff98d5e1b8c0924ff78fa21c0a7fac06100f13fce3e986ee9fe3071411d4fef8fa21d327f6c0a70db63fae35a8751074d3fa605386ef1fcf1f4c36c4fe59f821be27dfcfbf02fa020c6044fe3815a0ab27f0c0eb1fbf029c36d8fdd8d6a1b9c0924fdb8096025a7ecc6e90f621c227ebc12300e23f563718fd38fa21b0a7e8c0d91a893f3e35c870a8f471f643d14fc78e16029c35c86de83df196432b8fc683cf079c00a81ee9f9b196432b8fcb810a05d27e4c1bd03f93f1e07e81789f8b0a6c7e1c0a70e463f063e886d69f7f05ec0be8c3918123ef602480969f77070c1034fb980c201fa7dbc45f022d3ed61dd8d449f6718847d2868a9f63005c01481e49f5f1a2c360c7e30d821f563ea865e9f5b196432b8fab810a05e27a5c6211e953ea634e85cb0d291cc631e82e902660adc17046bf8d7e1cc27d3c1cd039e18427d2c7e30d821f0c3204fa38c4619027d0c6211f351af63e386bd0e8a0cfa7cfc1c900553e76314868c8e571f943954f9b8c9a1a327ccc5af0cf91dce3e487729f2f195431686948f7b1dbc3bcc7e50ef11df625685f30efa1f243de4f958cb20c4c18a82bb04693e4e7c686109f230aac15280c49f1f175c33e4f8d804a009c2994f8b83a60a4411a4f89851e08d27c3c4dd0b660e341fe4f858a321f1c3e487889f07004c01383969f0311ec23a81069eff018407080789efb01841e9807e9ef703d40884f79822200940f54f778e061f4439143178cb20c7418b4f758cb20c5a39dc7d10e753dce32a86a1063e19f27b8c7531edf1ec43744f6d8cbe1e4c3e487da8393071c0e486109ed7136c2014f69881610c23bfc7d10efd3d9e26d84069ecb195432c8ae49ec70184070807c9ec301847afc3d100f93d763a68f5b8fa21d9a7acc4a917a13d5e3f287d49eab0a4411b4f538c26190c29c8f518f8a1e463ec87908e3f197c38f87b70fb93d3e26d867c9e9b12fc2564f4b8c861a2c7a4c7c31e8f1f943f14f45820a05ca323c6130c8d3d0e30986250c893d0632982b106460c0a320c6130c81) (ReplayFast.packedGroup 6 0x1b6c3e086e720b1439e0d090e5818202fc32a8413082e34e46a390df8aea175283fd07f03422a9465f90b319b6057414f902b0b32351a83fcaa5017e02cc32b865920fe437686e8645194943765528415196203440ae829f0312030405f80590caa09fc05386db0f821d442cc8cc30baa153c8128567196d428e1438cdea1330cf4150507f858206840f780bf017217f43039099041941be28a8432a0db07bc5528c432166311c0ae829f20561664631502b818202fc32a8c1d8ad21752552c1ef0166195c32c8aa5183a41bc83f8bde9ef702fc05986591f9207f48158c46983b07bc5528c530506034402c90dd18952a960688aa51ef6057414f81a10312030405f805920da08541098c1d191141b67bd818920da0a0c0a18fd780b240843c1870b03fa001c0018fd6954b3dec0d08189017e02cc02c8659154a41b414180d12146050c81087830e163f240fe902b19b5408602c86cb0dd64082851caa520da0a0c0c4805921ce1ec436e90d4a0db3dec0c4805920da03440a190a300e12a960ae829f04262a9486f4c1d983a1ec487250d78cae195432c8aa1064e29da552c059042603440ae829f017e03040c481a11ef607bc30485fd03e20b9c86b8aa4a1cf3dec872c6e90312438e02c8143024d2a9633286550cc2438c33286550cc2327c2ed8ca3154a326a871d0af19b6176c66f8cd9154b147c3438515154943863d8873ea1af30743d886e920b3062405980590cae19640a1905902453dee0ae829f21ae0b1c7bd82150426339c86fd0df19213f960538fe50369437e8578ccd0bb6166468f50d783de016462980d10506435c67190dd842a07bc629833d0342317c20a818921b7029c86cc6d70fa21c8c15050d783de41bc5ef80b30cae196483fd07f02ed434e19d823d055941fe0f780f703023032837c1ef0342317c20a8c53050603440c48059014e1b5c3e886c320e23034018814500e2084c49d8c3e9ef70164163906d01a2050c03886c30fa21b8c7bd46458c8a08ea7bdc143031201647bd8ff1984a039c0924f7b816641ba671cce7058e312a60ec27d037a195436e8709014e080c2a785bd0baa10546a3421980de01b410c8215042630746468ce3215e332c13e8f7a9fcf00340538fe70d611c663c187189ef701640a18c4f20fe062c2368d0908e2340420c80a70db61f043a883ab0aae176c6864c1d8432084c10a8c1d04e60a0c13e8c89192242bc6664c898cb2322466380871fe1307609e863f0cce1984864821904263074648813d028a434c7bd8c24a1a7050c6294c1d828a18fc09e82f921a618fc036813d00b20bd430485fd05820b9c60e8f7b08da30d260ec1ef215e063c19d90d7183a3dee0278f7aa1af435c199833705fe1a1c2ed8c7ca15f071485750d38432084c036806f00b2050c0c790d3187d435e3a087830dbe435620a80a6a1a711b464f8471192e1064868c0a7219f1b6c3e08751219b0d5c1d350bd838a09b210cc21917d642f483890cb82fa319a864c34b05f11d5e3a18756a18f0b9c17a4219a17a41c463390c70432065465850c7a18232a413c8cb0a18309cc8548ca505024302854c0830cb2095c11b4219a17a41c46338cad027a18fc32a8659218e320485d82f9194a32c485482ff052a086450050c780da01bc02c82171952430c05386d70fa21d9c86180df0092020c65d842f218b0f9404c50c3882e43062ed8cc2a17f40e405350bd828a306285dc04b04b207140f250b98fa642de36c80a69eb7029c2198f5b0dad42d666382ff19cd42ce043870ea163037c15650af8cb2021c1298238a15b0a9c136509182fa2faa847c17d17bd422636386d2a0f703ac091505785fe08a23a2c0651f751916012817684330864176429f80fe0a7c3e3908b212207ac0f786090bfa415c05c80bf05ce15ec10442ed8c26423a14fc745171601fc0f7829f21120214845895d0cce18242fe866305da188417381f10e1e09a414a8645043308643e5429f8e8a01fc845895d215e0a7c85682e903de18242fe82e7192241ec0ba8c89053228420bac0850cae196414582ad015a05d2857c07f21161f1c0f2909183de18242fe81c305cd1f1e04286570cb242423a2d08905da184c4ae821700fe422c32c908f0f8e1f243a2829f215a0ba44fe8a11214b0c9c19f42ed80fe422c14f90ad05da29aa387c659214908663db870f043142b60f786090bfa0b82831d0630ba941660728176a0af3f3403f4c118fce1cd63ec8734921b405c37d429f80fe23ec0f78145028641c4606407fa1162574333866120ae31b482c807f175608546388c6705ae31cc1a58c3b0286243203fd05920ae0a7c60886610cc601840218079015e01fc2f05059853e30440ab8c70a0af0a7c608905700c2010c070815500f1415e5d59059211618242fe905718760b84174814311f542ae02781c3214f0a9c0f25057a0b20a7c608909501ea25748568c670426415a82cd08b20b204f485590ad0c1217f485382dea15b422c16b8c70a15741640a18c3a8dab1db43a186d4a1471b0c3e886e3024d416614f8c11211618242fe8c73121a055c0a582e0921b195432c890ca0af31940278110a0033194556c0df04be0ab214fc29f031e31ca14fc29f18da0424638908b21460ba482f893b18ca037c041813d058231cc55682d7051630ec80082ad00b6)) (q (ReplayFast.packedGroup 6 0x62406080bf017202cc02c8659047642a48578029036e2f8c632802f0426029c39e86d70a9e155c3e88c7721831b0c8604fc7883a03440c48059014e05fc36e87b10f02436c34384a91f8d436e05f8ccd21af42a4865c17d17e93f1e0c484f29ef7195c32a8ccd0d0e12a45bf417f81a210740c48059014e1b643e987130eb6107432b864b0caa19647bd8cb11eca2e44254859915ae08ac5c083e107c60c04340817e9ef7195c32a86590d0e0bfc2548ada98970b2416186c092cf166456b473d9f8e07fa0bfc5ab06ba0d7c0bf86c08b7b08040d18c430b7a085462585db154a30ec6298213187e42bc62382ff0e7a0a0c068818900b2259c671cc63045e2a1638987d30db2105c05349678346080462185bd042a312c2ed8c63042630fc85787038b32311a2dec2010346310c62986090bfa0b9c2de8a8515061cf414180d103120164381870b0f061b7c1ec80a68e070a0c32a865903fa0c8c19489668b7b08040d18c430e7a2a9461d8c530506034430485fd05ce062406080bf00b2195438181ff0a9e16f42ea8c4b18c6105c05386d90fa61c4c8658c4705fe2c462cc822e8b7b1cf40688c53031201643338661052a0d2c5888f7718c616f4861473d817e02cc32c81b7037a08ec623470380b208040d18c53188603447bd82830e061f44391873d0542338a39ec1a3040203445528c3b1886314c141818900b21c2c3c186df014e1c1c3e0873d0e2a432c62381bd05fe0cd411785c10bb6318a865caa5034630ec05f90a9211d3dee14181891ef61c2c3c186df014e102c62e4c8d999642bc64650c3850a016406990da9fb708fc5fa8fdb19213dde13b80c1017e19542ea854f03fe3ddc15050c187660ed403a50658fb23fe63dd85f2983306f417f8bf1847a08a2541c6570caa196486b832306522b6a371c6570caa19645418b0506562aca2e1c15702210a5e02c8213006601c2100c14301a22a940c480590b86306482c820118e6339c83d86e302fa1f448008bf50d8601cc49d8033192108060c485c31832416414b814301a202fc05980590cce198432c82831fae084c7fc823717e241ec373817d0f82080439e834b06660bfc5f6893b19092fc655280bf0166196411b829f17e231b27fccc190b86199c33082011fbb0a9c1a54c198b862a9414b814301a2062405f805918ce32c483d8ff90dce2fac0bd87c118321cf47de9065194a09fc640c2ff0665170e08e8aa50c1217f41738297028603440c480bf00b2170c6338cb101d63fe45f5817b18323ef411e9065194a09fc17f90c1127632040dd8fdd045143066588ca504fe08f4656818900b2199c3308ca906960bc48608cc3082e4042860c0c1017e19542c085d4a0cb08f402c90a904b232a46408279042e00cc14d807120431b1c3934ff9954a432a2e1c2c701a204740c480ad016601648008d191ff200b4017803317ea324404b893b047a338c10a827708163f1214bc14301a204740c48059052e170c16390011a323fe4017803317ea324449d8ce3042a09dc2058fc100ed3fe65528c7301d6050c068818900b201cc7fc86c29ecb02fc0598659036e06f47b25001823a2a940d28d19077633de2348d148b87196432a8297028632c41918329195a243c5528c6702f6055c60c42978676050c0688aa5031201641008c6720f61b8c37487d10f621b0c36e85c3014e0a5c640803300e2085c65490c121210a5e06880ad0166016414b8071005a00bc5f5893b012e32a412c9064852f2a946338297195224ec84845c399620cf48618ca884032a940c490590b8631b414f820118ca42bc5f8c5db0e13419c63e4201828603445528189018202fc02c8655042606e47eb9021050a1e0c63e870b0401170e0c490592002050c068805920f61b8c37487d10f621b0c36e87090b862fc467b802f042601c282cc14301a2085413b8fd68b8701640a1818920f61ba43d887090dc61f44361900101a2030405f865520b2170c7eb8071050a000c01990630403080483fc54f0ba9170e0688059042641fc2e182850bb6418a83fc0bf016619640db823b20db05f45f645c38dba06240538709018202fc32b86550cb2080c2a785d520c616f42e18b8102ca2b92831ccdf215e328a82cc0590286062483d86e90f621c5c38486dd01a2030405680bf0caa06f413e80a70406153c15685d5047a08ac11485bd05fe347a800c14301a2062405680bf00b2400483d86e30dd21f443d886c30dba1c2438b9059042a084c67b90a9055a2ab411e8c85037a09f42ed822b014e080c2de8ca299ef062406080bf0caa32240de827d014e080c20b854f0baa33da82cc14301a2062406080bf00b219547eb807104ee09f414280030066322410090a90a9e175466f5001828603445528189017e40047eb827704fa31b48548c6aa0032a9405f8215042640046364aa5817e02cc32b865903422a9482c90dd197d416682c8415216606840f7818900b241fc66680d120c641b40535063a166030405f85fd0caa181c143906319bd41b6836814321cd41fe836814301a241fc8368189017e02e405980590cae19640bb802501ca048c37487b10dba1d4c053827f0502082468f854f0aea409468a50e984fe09d467350e7a0fe41b40c480590db61f043738126a0b342cc83f906d0342062402c8d1b19b6034413f90e7014e) (ReplayFast.packedGroup 6 0xbfc56d8ad70b8230fa0d2cc0d0b7a02fc060817f17f2069487281a3156a06240568059014e1b5c36c87d10fa61b0c37787130eb63efc82280eb02d60bfc800814307c60014039504598a643b41f14c0d8b7a02fc060817f17f2069487281a32166303484641a582fe069405f80c117f243920d2c5bd02fe3ef455a8aa52166062402c80a70dba1ec43c086d90fa61d6c38986ef034a062405680b3160a3efc822817b02fa30945fa8599009243141f050458cae19644b3c2ff12cd3efe68f8fbf05fe08f40b5800704512c1632b8655199a411466d8cdf0d0e13bc0d881ab160a425449746e18dc2029a877c4c505fe192c32a86590b3212a425590ed15ca08b411783df172e1a0c87750eb8952317a872d0e504fe0a0468a90df1a3d43968598ccd19aa437c8514ab5956a16f420b8c3f8816351261ac7c10d65303620b8cde956b05fc85985bd156a2fc68518c3e956b30d40c48059014e1b6436d87d30f821c4c373816302ca068c55a817f216606240bd817d220e30345ef893b17e142360bf90b30312016405386db0f821b9c5fc80bf01723354623814320f60b048464c3582fe30d47dec41521c930d60bf90b31852434c13f82ff0312016405386d90fa61c4c2de84a91a8e05ec0be8c35180a16647de823d0459434e2548d1a985312a466d4bf997f230a261fcccd0502347a5fccbf921ea16f455a817f2166062402c8ccd1a3e0a040bd817d014e30945fa86d912763ef43e98c91047a1c4c87544f38d0e13ca5fccbf9185316f487e4bf9954a05fc85990f5031201642de90a3014e1b643e987130dde2ad405680bf017202cc61f8bf920be411417f90d302d6001c0748229185208f4026809697f330fc0bf90b321ea062402c85bd2146029c36c87d30e261bbc05680b322060bfc0b5817d0012001c5fc8229047a025c88083bb1801440e0bf90b321ea062402c85bd2146029c36b87d10ece1b0c55a80ad016633641dd817d17da24ec0248099190a0f94019842d035601ca61fc6650cc2441428f81a3187e058c0bf90b321ea062402c85bd2146029c36d87c10dce442261fc6610cca441428f81a302fe42cc2de90a321ea062402c80a70db21f4c3898165156a1b6c3e0910302fa058c3738c3ea20b05fc85985bd214643d40c48059014e1b643e9871302ca2ad436d87c1220605f40b186e7220a068c61f910982f6441c6064c3f82fe42cc0c4910717e3311c5ef8c3f1f7a06ec5f8510780b2050c09251058b7a2a940b281a502f605f488286550cb230cc61c8c350a2a1a1c570510581ea052c0888bf982fe42cc2de90a321ea2ad40c480ad017e02e4028804917da434c5fc510382fe2a9405f80b9038624ec104905f009e15ec0f5510182fe42cc87a818900b216f485180a70dba1ec439f86db0f821d4455a80ad017e02e41d4854f21ff083415682c106760cca869c059014e1b743d8873f0db61f043a886d90fa61c4c1dc83530752153c104820d036e0b0411490d3066543f60bf90b3154a43ee384829e87c716641f150a384fe428a87cc5fd0c0e11fa87bc17d180943d62de841b081a3512879c76b0f821d441ab83a89eb714547ad50f18d8e1daa877c1c1037e16ac36050df8caa437a876c27f05fe0024005816b07b608ba875c17f2166333486ec1bb21b3166411550c3882e104c69e50979a36068c629502b8dae029a4d0c33d05fe268255ac5bd203d1aee2bd81e68b7b40ac0bf4201a1d209e4666417f954a062405f80b300b2199c33286610cb216f410086bb18ce32c465f841501a205fc1a58ca9067a404411e8237194a147c65d82ff0a2a2ad20bfc5db02fd1aee05f817f0b7a02cc02c8659212e1aec06890d90bb633d419e8f77036e06f486150d98d7605fc2de82150bb633d2861c23b19b51aee06890c3212e08040c48059082a1aec053833d21b1436e2b38ceca18705fc10a85db01a21aec2078cf08d7708040c480590d76430a86bc5db18d9430e0608655017e05fc2ea85db0ace33b46788515077610ca860c2ff15a1425e10080c1017e19540bf85d50a9e16f40c480591eca346c06884150e7a08542ed8ce6840302fc1009097050609dc13e9081199a435c6735097817e2a946338cb104fe09e46528ca9215242420bfc17f1a1b343414282871961343666182831a3d05fe06885bd031202fc05980590cb205fc6618d1f1a8e105405386d70db61f443e086c30e0e430466f823b036e07146518213052e07f409e82c1212e3432860caa518fa062402c8415014e1b643e98713015a0bfc0de8c89845208f47df417f81a216f4552817f197e346c63d8c8919b60bfc20b8c8919b606f40c48059014e1b647e3c7d30e262c42644c189018202fc05c80b300b2196411d8029036e071464f82130066105c39e80a70a9e155c36b8d390fa243020bfc0d10cce195c32a86611f8e0d2c0bf90c3191232c486d8ca8991302fc87590dd042a084c64450eb8cc2199c1a580bf0cae19540dc8f651912436e343833d21b5437620e818900b2029c36d87c10e0e1b5c3e887230cc2199c1a581fd0582437405f80b30cb23334673823721cf08f414e50dd8d0e43742548a82a1bb195c32a90db89522c12861c41d154a0624861417f9f8e1074552818902fe430e6338c7318da085419e90c29f8f10740688aa51f8e0a7c6339067154a))) (q (q (ReplayFast.packedGroup 6 0x29c36d87c10ea20eec8665037959640dc0af84230bfa107c302857902c6347c32c8599212a2b8a81bc16302be108c68f8acb0502102402c8169014e1b6c3e087511962155c8464acb82be108c33086630bc2058c81b816302be108c68f841f0c0a17f42bc8165158e2b2c88dc24b19992b2e0b18bf4958f1994331808907da100c32a865915922b2c2dd8ac6a2330b1c88bc59914f5445620f8d3482c703440b1511380ca0a2c0624b979a8a16645cb510f99be092c60441bf8dde1c4c3ad81be972f0e8430285fd0cb22e5c65d5101877a10b286fc29321bd058e0af910f02c52ae62348d3483830cf455c416382c609fc0ca8059014e1b643e986ef0e261d6c0df81c102be08e48849101183b195460e510988d234f2880c65702be19540bf82390a22144c0b1827f032a016405386d90fa61c4c36b87d10ece0bfc2708be7037a08bc1eb8b871ed2436e81e8c5c9f6b01642a7873d042a436a5c3c195220108e620f84231a7907060b1827f032a016405386d90fa61d6c38986ef047206fe17f827f032a192c32a865909561294876859907be08bc440822d15ca0f942d581bb038206fc11e8683011a1b045c38b8b0096027a11cc23902c609fc0ca8059014e1b6c3e087510db21f4c38986ef21da444c1498fb5074d08e6884816304fe065402c80a70db61f043a886d90fa61c4c37786d70fa21c8c8768239197633c410a9098a227058c13f819500b2029c36d87c10ea21b643e987130dde057c876823921f944260b1827f032a016405386db0f821d4436c87d30e261bbc0af90ed047243f41468d44a1fb016432a870f075a153c2ea8d448e1f108c6a2423980b208e20b1c15f181a058c23490c282c71c3c143819502be016405386db0f821d440b190b30aa2409e2348cd48aa342cc1ab805919b208e61dd83a682c71c3c143819502be409c0b1855102be065411c8be788d232da11cc28700b2029c5f380bb08d2021c36d87c10e0e1b5c3e887230d860a1c0bf80590cb233b410a90fd047a08e401281b7038a07f464b82c1058e0a5c62c813d027543f6143829c97cf021c32c8237047a11a436b87d10e460a1c676821505391546143819500b2029c36d87c10ea20d5c2a883a7077632ea2a8c35700b2029c36d87c10ea215420b1c08700b2029c0af8659051242bc1258237047608f40db816308d21b643e986b10dae1f443678059192e2ff401990fc82c7016405386d90fa61ac45f3803306ae058a5f3c6d90fa61ac402c8be706ae00bc0b15027850e065402c80a70db61f043a88ca5204e335423d9108a04f0164813470f82be303430485fd0cb2337c043870f1986444c86183d908f60b9c63182c702ca29ea889ccdf010e1c3c6618d0d032a016405386db0f821d448898d3d08f64404631511386ae3ed402c83a6a2231b6c3e087070dae1f443618cdf010e1c3c6618d0d02fe016432c90630512084c0dc8297047607f409e801b004a0b04163813b18c5303632a8423181a30761498c1c981b176c8858c0d221f11a48864fd7858e3f5a886c413081634d2885c279050632a2606c5db0846065402c8655014e1b6c3e087510e0e30348858cd522060a4483f510b8846065423d9105194a44268808c46a20b195414885670ba9440e02c8659196e33546768087052208ec10a81b703fd303632a842300b20d5c1d683a70a9e0eec60685d4a20303ac877c2c70d69057e254815f01aa3502854ccbf1a8e18142fe86591a722e5e2bc85558aae2b8a125c2892151057e2548d1b02be12a46a3841700b2065414380a70db21f4c37787130eb6092c85990ef19b5092e0af84a91a8e105c0ca8059050e029c36c87d30e2632fc1258cdb0b320bfc0de822e849712a465f815f1a8e105c0ca8059050e029c25284ab220233d410a824a8aa3155c1d6424b810e0a1c05386db0f821c1c5cb864b0cb23d5c11e8239036e071439e81fd193e15542a882c304961b02880c0870db21f4c35886d70fa21b3c25480590cb20a2485482370476301411e81b7005e43f67ae83d502c543d62ab8cbaa18b035468c50958aae32c281bd0b319993d76017808e8dbf029c36f87830f661722625c6c70e292fe620680d50caa17542a7842f1eba34b20afc4a9094a12ac5cb816500b2192c6a080d50816057c139828d05260a4467a8cbf1a36336c10a81bd032a029c36c86db0fa61f0438987071eae08bc7e482430b36312a0afc4a91a82102c5fc815f19b640dc0ca8d1aa06f12a481b8d1aa11b102c80050378caa17542a7840b01aa016413f80a70db21b6c3e987c10dde1c4c3a890ed1a5a159c69c4d2d80b20eec1d4415f8952350406a817f00b21964043870f046e08ec65f823d003607140628c9f0552084c67a827702be3d5a5fcc4a91a822fe468d416382c600325fcc4a9084234e41dd80b1016e102c06a816500b206545fc8cdb04fe029c36b86d90fa21f4c3b38713085e0f941eb83e707da08b46968c05047a40da5fcc0590cb21c3c11d8cbf038a0a0c5fc8c9e956b2ad405350458fa21d9c21749a184822682800c05907760eaa61fc009074d30361488cd897f3029c1098033156b1b6c3638074954b42cc66c41a5a1be34d20bfc0d102fe2a9406080bf17f2069463b90df21f917066318d1f01d616f617f816a834b16f455a86570caa196460681a520ea) (ReplayFast.packedGroup 6 0x35141f5c4211a690fa60538acb0db10cb61808125051642cc0af80590bb62fc405386d90db61f4c3e0875b0ea2346419683eb0aa20d5c1ae90fc865b016409290b30602176c5f880a702be195c32a8659117a0bfc56d86871a890c060c5832d024a0fa41808c1d09de33dc68d44efa166057c32b865907c644244b3902687c7195c32c8cdb12ce351a180c059065a049414583e921ca029c36c87d30eb642cc0af86570c96195432c85db07c62e4466683011a3d0fa609290b302be01641dd85db17e2029c36c87d30eb60fa436d87c10ea21b643e986ef024a057c02c83a70aa200242de43eb82be351c1ae8cda87d333341ae8d1e87c71b743d8878109c2057c27790c486bf13841138f5a86bb0d5c1f1432d8e9a0cb40ca85cd083e3452196c74d024a42cc1968bf102be016432b864b0caa196405386d90fa61d6c3ae8b91199a345468f841f1a360c062cc90f515ae2e041f0835d06be0c0434083e907d61b023aec12521660cb45f88059014e1b743d887810e9a057c32b86591a6213cc4b38cdb083e33523a6c32d024a057c02c83bb139606540c98d1f18a60d5c87a875d0f821d443a649cb824a42cc1968bf102be016405386d90fa61d6c4e58d1f06ae43d24e5c12521660cb45f88059014e1b743d8873f0db61f043a886d90fa61c4c37780b1051601940af855105fe05ac00480071a5a08a42a7823d21fd154636d87c10ea215423a6c74d19f522f636e87b10f02057c27991108e9b0a2c03282d7041a153c1d5432d824a42cc0af80590cae192c32a8659084610842e6832d1a2a2e5466a8d3905fe09fc56b8adb014e16542cd86850db21f4c37787130eb605ac876874d07b917360ca81971a350cb602c85cd014e0cb445e827f19f522f609290b3065a332a113c6650cc2145428f82268b9b0eec0b1432d8842108c092828b00ca17f430385cd041a0b5c23f42278cae195432c8ad116f62ddc113832d199922e636d87c10ea2423245bcd1f1962195c30285fd0cb20e842ab8579116e22e45be8ad5018a0a2466682a3044a272a092c1251a32049445e8be70bb62ae420d8d4497cf176c20a84171a8d22f60ca812500b222f42ed8d0d014e1b6c3e087511a8a3fac5f388bd024a065402c85db1a1a029c36d87c10ea235147f584e1170e436a45ec19500b204942ed8d0d014e1b743d887811a8a35040ca815f09e51d3626880f301e21b02092c40b117a32c4092817f0cae19545fa85110a2633dc1dd874c97eb057c20f84231a2a347c2ab8357211a43d459cc74f15971f4c3ad48bd881604942ed8d0d08d222f2497c0870512031245ec19500b2029c36d87c10ea22b2c65b8b8708da31622e0cc3f02d504960af8059219e2fd420585c11a3632c468a819700ce176c6868d1f014e1b5c36c86db0fa21f4c3e086c30eb61b9c87a83510012002c68883b50766153c238873d18a601bc09245c1832a2fd4867815f02fe01642ed8d0d014e1b743d88781117a170465f8cc309df1a1c28a84ee8b83065402c80a70db21f4c3ad815f167224bc64683e3032a057c36c87d30dde11c42e04c8d8dba1ec43c086d90fa61d6c0ca815f21a24442497c3b500ce065402c80a70dba1ec43c086db0f821c1c36c87d30dde057c32b865506a2002400583b302d6153c17f82030e7a2e1c888832b00de084c279892f191a054462f4b398db21f4c3ad815f1a462ce41f190c49673195c03386d90fa61d6c0af817f0caa444464b8687167244741ee83c107ce3342691c6d70fa21d9c3618059000a348c03948bd8cae195432c8d391a7a1a1c56d88bd05fe335488ec2890cb2021c11b8c19855203125fad0cf02be016432b864b0caa02dc06184091832346c5c88d15032e10846868d1f014e1b5c36c87d10fa61b3c37787130eb643d4002800900160d741af816b17ea33341808599170208ac1f086810b56446e1f486c097eb1964125823717ea08f41f6808ea1eb0f8c1ee8ccd07da092c5fa4d1180b219943318351000a0d5403a8d11042632441e1854b00a624ec2018398a1a3325c34384ef08520f7264bccdb07ba092c1f68c049833433c02c815f183210240ca8d0d014e34c464b86dd0f621e04868819508122e1c279847118bd34c636c87d30e261bbc0ca911121da34c2868c195081232fc2798cc29a631b643e9875b081202c405b815f07ba0f941f383ed1a62302402680989a4706ac2194c9782be195c32a86591a7232dc69e868715b60bfc66a90af192e084c4bc4c19832a102406180b70cb2108465b8283014e1b5c36c87d10fa61b3c37787130eb630641ee800521da3354125823717fa08f40474c19850602c405b83e507ce0fb46918bfd0496013466a8c190135433e02c840d0776176c68690cf1a36065c86850cf8bb634341dd840d00b206548684beb994a092c5f550c58cc2199428f815f0cae19646a39111218314548604ac3a2362fd20b1c059219d057e0b190c51586057c0b18cf6a19b00141d34ac39586058c68c4ac38cae057c32a817f158640de2888513077610343a6c0590e9a43327f5c3570836016487a83ac8e9b1d343e8876708652b0e0b1815f083e34540b18ac31a312b2e1dd805921992b0e0b2903702c6057c2118d1f15960a041dd8409018602f402c83570b322b0c10481b7045e3fac38a4ac38cb20eec2c18ac2a12b)) (q (ReplayFast.packedGroup 6 0x25b2100d0e90402331a11cc179084608e40f785fd0c0e108423f423981e2108c2e0874d0842102402c8c6d18f231dc13c909482f303c414f85db02f2347c2cc81790d020a2466641798bb605fc0bc90b31f9a08e20bcc53b0bb605e40bf8fcd01e205fc63b823900ce447229dc17f0bb634347e6853a8d0b05fc7e6453b8742430c078805918fa319c11c855706ae42bc1d68c650eaa06e410987830e1607fa11cc0f121f505e62ed80f1047214ec2e086852166428c05e86af03de195c32c80b702fe05e401280e50812427c160874d0d6a3172357c0f118f11a1607882390a76170406180b70bb605fc32b86591a1a31e40f78179004a039407b823b0e9a22f229dc0c3016e03c414f817f0cae19643878c7902f21664012823b19b108e606180bd016e176c078817f0cae196429d82390b821a1485990a30d5e05e401282090ada1092342c0f10a7608e42e085db1a1a258a11cc0c3016e03c414f823908d21664342496381aa030c05b817f0cae196435781ef02f2009407280f7047622f620480f1053e016445e80a70db61f04373859900b2318c61c8963198522f6204805900d2329462382c7014e405482646af81aa102406180b701e20a7c02c865918fa419c857824b046e31945f1823d014e00cc1f69039011d14ee06180bd016e176c078829f02fe195c32c86af03de05e4012823b214614ec104854f12ce22f229dc659018602dc32b817f02f2009411d80f701ca07bc078829f0a76259e0cc87038e06318a29dd0a301aa1024078829f00b222f445c80a70db61f04373853b00b2155c6318c3912c70b1c82548bd81aa102419648b999be155c65246af81e20a7c63e86af2166419a357c0f118fa0a1c1dd80d508120a7c633855720ce03c402c90af049631945f182130d5d1eee1418ca48ebb437c7e68c768e9b03c40bf80d51f9a31e2371cfef0d851a06078817f0cae19646398ccd010a1a02342c0f102fe195c32c8c7719aa1a0681181788b8306640ce8c5f03de31ea2adc0a7208a1b5a196c0590603403c846415f9962347c32b86050bfa15e468a855716f903c606880f1065903ce19e8ab281e30c04079840901e2057c32b86090bfa196468c8c1d05fe32ec2ad841521b640f416382e714ed156e20980f28aa32a0c371430186020cb2277c33d0dc50c060798125199a10546068cda824b1024882910c81e70cb407884ef00b20c0409280f32166080405386d90fa61c4c3778aa51a3203c40af86570cb20bfc43b816b000e03a4114823d048208fc6198c011936307402780b1012d14ee2cc8cc281e703cc196c125203d058e02c80a70db61f0438386d70fa21c8c10a907681e703cc18080f102be195c32c8cbb02c63462079c30101e2196465d8cd91a320a0c0438291047608dc0ca81b7047a03ca180c0f1024a33c210cc0511f6d03c620580f082c7085419640f1824a198433180f10bc103ce02c80a70db61f04383815f042a3f140fe82c1150503c60b1812502be016432b864b0caa19642a88219216630741008423084217345ca8d391a2a335405382ff0db22b5c56d87d30b2a166c34286ef0e261d6c876816b07ba03cc078911a8433058c10c81950326173468a847b18a508660b185510b82049402c8655043234546589105042a09dc66681bd1f6a175405a80af1eae08f41208fda8433058c2a885b9024a057c02c86570c96195432c8279014e1b5c36c87d10fa61b0c377871306020bfc56b8adb043205ac1de800701e603c41148243047e1a0456a85270c4e156c3cd879d0fca1f643c787bb0a7617cc5698b8b0a962e4a340c5671f6a32da180c12500b2058c2a88279014e1b6c3e087070b821a0466a830100ce159c1da83bd07660d8466846818caa0a4488285d50a9e440a2e0c15f00b2196405b80c3084610842e68cb71a2a0a0c10a80a70dae1b6c3e887c10e461c1c7ab82a1047a2a0c11b82c11f9233522a8c5b9024a057c02c86570c96195432c8ce719da2e3c0ca8421220a437c66390b51952442c0de8ad715b63ed4053859b15aa1b6431387d30ab61bbc3ce816b0fb203cc0788ff882c70494330866302c617820d2c6870aae2dfa0b1c1a5183a05fc32b865502c640dc2e641638776049402c816321d2029c36b86d90db61f443e987c10d861bbc3a8855104320bfc6588215219a01d210cc15f00b2195c32c8abf02d6000403a80730b16086456c455180b2049487480a70db61f043a886d90fa61bbc110815f216a17020b1c12502c615448858277196115460b181a50776016432a80a706020a4483f88b88603016405386db0f821c1c36c87d30dde1b5c3e887230d86057c6528ccd042a01d4000800302d607f419182a082c704940b18ce6834b049433086630bc2108c2e6812500b206948749094834b0c0485983bb03490c0609286610cc6178421185cd06010cb617f89628603030c05b83bb024a016432c8301034a08ec0e281631962339c6488277042a00cc55a41638776049402c910b02c50c061dd812500b243a40b141a5824a01646638ccd04f2058e0b180a6824b0494859828b060210242058413034a41d420a815f15720f8a180c301065a13be0ca8d18865b0cb41808125051642cc0af83eb034a34642778cd90b7a35121f5d11507d633642a88d1907c616f632b86550cb20bfc3438ada8aa3) (q (ReplayFast.packedGroup 6 0x182432c81a505ce051c044824b078a0bf42538beb19760bfc2cc80d90e9a2b5a253c2c70aaa0bfc62342fd8cb20bf417f911687d703c45db82ff094d0f168618cc318c6351416380eb01b21ad20a3c5fd0c0a15e433286630806051c84886630cca100c38186e90d05051e32c8cc318c635146048147058e0fb417f8a74834b022c2ed80bf0166199c30485fd0cc219640d181a512da0f1411d83eb05be0d242a884a9049643da1e2c5c119b5051e0be910e811703c432c808b010e0a2411d814717561c3c04581470bb631f46338c730496199430486050bfa198c2bc8c770aae0f141738c3b058e100c34143c5828e03c45d586590116021c144823b07d631c20a3c6590116021c144823b01e20f145e1870f011608841e28ac3215e324401b8cb100ba176c83a8d1f0cb2021c144823b036e34541ab8557028e314c0758597801a1ac43e9874f2049051e2fe80f11786022c32c8087051208ec012801b049618240a343c58bb619640458087051208dc11e824b215e06542cb83c48e1f0384357c01b002a192e1e5807c8b2f022c0438659051208ec00d8597002a038406283af00f90f160788bd5082e2ecc02e83c487d703841f54597832a176c04586090bfa192c17386630cca092c20180870512196411b823d047617f43028579205a06dc11085970d5e1c0c0be8bea8e07198c33284030caa0b1c62e8bdf18b20fb4563855706562da2357c24b0442195434186e917d61abc65d46838cae1a0c54f46e98caa155c69a8bfd0d5f0fb454b85bb15351a0e55483d71529165e6318d45221e418c69e80eb0b2d192e2fe85db218640b432c808b010e0a2411d8025003608dc11e824b215e18241e2814781c20fac16f813b028e417a0d2c5fd0c0a15e407886570caa2ecc5ea8bc91eb206945e8459786ae00dc1f680cf011e003461a86d287d7006c00a9046878b03c45d98bcd175e2e6c141803707da033c0b4d0bf011d022e30285fd0cb2022c2ed8425032a064c2e68cb1199a347c629847b0b3215e468a815f0aae05a4571408b87d6176c21283c50b2e022c68f859908d2434c45b408b85fe18242fe82e7053e195c32c84a701c2022c3258ad70e0616641638cc28c970bfc25380e1011611a41edc4a921d60b1c65f408b85fe195c32c885d10be29dc53d83d90e0616641ed80eb198606f45c381290dd21ec435b8717001a08a4016808b047a025c6044597878a176c21285fd0c0a19642bc8967078a176c21282ff0c1217f41f582e7053e43e4253859701c2018432b86550a22123424480808aab19641638c5918c61c0c2aa459785fe195c32c859715ae29dc2cc864b1985165e17f84a7218640b42cb864b19861d7465d464ba05a06f41638c5d0e0603646714597816202f433286630cb229ec1eb8a7508060ff40208f5e894f03c432c8bb3174e44645ea43c58bb6109430485fd07d60b9c14f8ccd194a311c66f82c7082e0bf45c380f1176e038403086650cc633640678bed0082129c1fe83c500f9129e020808301c2026217eccdf171a195c30285fd0c96195432c8cd50af222e453c8a9f15562aa417e84ab094a1a0c2cb858f0d810fae25385db084a0fac357847b053e1c3c45ed0d31a3e166445bcd1b0cca195c330851f1a3214545bb470f884a1c3c17f83a1023a195c32c84170b3221fc56b84a9037e1f4c36c80a701b2436a387c47b0e1d1c266a386650cc21c22357c5fd0c0a15e435780e10cb2272c6588d151a3e22dc2ab85991179272e236896d85fe195432c870f0b322b9434390a88e1f19943308d4709521c2628f870f1a891096384807e87d717f42ed8605094e0fac23d857909c20a7c32c842512cf32c468a8d1f0aae16644b1c15f117b05945714425a05a1024058811d0cae196417f88bd084a2b5c2cc80d9014e1b643e986ef0e263efa45ecb9721b5109617f902d08121d7421247bb81b2029a212c4090162330c0de80d9014e1b643e9871319110fae21283a10cc2199428f8409053e0fac68d8cbf1a8e35041f1805d0ebb03643a6d0b9037d0fae32b84a907d61c3c68f85150b322dda387c6570cb24302385c51515a11abe07886570c0a17f432c8bb317862f5417f859915ae3d6423d85790aaa2f22342c0d91a311a0607880d91799170666f86050bfa33542bc88b91ef5129e2ed8cdf082e329402e8c6b053e129c053859b81b2336229dc14700f1129e66f8417194a017436d87c10ea2129c23d8cd506ae22e41d644a78dba1ec43c08cdf082e336c2548b0489470104828429f853e09fc13e8cb0853f1eec6664239895205fe28a84ec82f3108c60e41638812104c86f8d1481e303c40b1868518e5058e0bc901f01e205fc11c853b0eba14ec11c817902fe3f3488580f118ee319c23480f118ee441463581bd053e16542cd8c6d042a034c5c480590cae192c32a86590b8231ec20a873d014e058c36d87c10e0e3d5c7e482250c560b0c56d84a709461b0229dc17f1f9a08e460e817901e231b40bf86670cae18242fe86550cc2319c29d851108da122461d82e718f20d2c16383bb067a29fa29dc0f118ce085429d829118d606f4209827901a60a7c02c86570caa19642e080a70dae1b6c3e887c10e461d9c383829d054207f463c822506520eec21783d715b514ee1ab80f1053e195c32a85d50b0631e41dd8bf907ae) (ReplayFast.packedGroup 6 0x3ff4865408b8bb601fc113808b045a0bfc05080e121662fc414580650cae19647e8859915ae06fc3e987ab0b8a153c10480151ff508b6859859a811701fc859808b0bb6089c070819517e201941e282ff045a0f6c20f864b079615b400b83b287b7196486180a700be21fc2cc8d3c845b0bfc070828b00ca1b6436e87d30f621c4c39f83db055a08f41169057036e06ec1048717008a166465143db85fe03840ca828b00ca0cec1538c8121fe0b0438b8015213d0f168598bf10516019466f8cd9082e0f1466a870f0ada08221e2c0e100be0d5c05386db0f821d441d390b300ca0ed41db807d008e3342113c19521662fc407886570cb22f545db84170b320bfc56b887f037e1f4c36c8681014d022e03f90b30b9a022c6668d1b095222f468d84152166049468c86851a2a089c28a805f014e1b743d8878109d9022e2e6807f0516176c1e280e12166019404580450afd022e1ed80d90816022a1edcd410dd23362045c6610cca147c851865901160f6c6a38cdb05fe16640dd887f0947414c11743db8cc2199428f86570caa12a437485c119bd05fe33086650a3e196402f8cd51a7234d417f851510f1049621090de8117195c32c8c85193e0bfc254870a80ff04940458c73221631b43338661069605fc80f8c7318ce01fc30485fd07b6104c1ec8c770e0613ba1edc0d7031e017405386dd0f621cfc36b87d10e460cf432c9099202208f41ed8c6b010e3d521edc0f11756018403f8659044a09041998be303ea03743a68ab682ff022c0928c730cc2199c1a58c67221631b406b818f00ba31ec20a80a70dae1f4437c833d18f6035c0788bab00c201fc33286570cc2198c63c851f0a2a2c040da83d7027a2bcc2518402824b0494045901f19f632c41ed817e87c70a442ea43db88461984333834b01e22f0c030865507b602fc05685d50e9a432a1edc6570c1217f432a8511091a122c23682e705ed05fe0c58ce701ae017413b8d1b082a029c36e87b10f0212a40bf8d1882bf19540af83271535070625584a50d810496330808b024a416a0a3c0f10cb22f545db859905fe0702092c08b028e021c1488659047607140db801b002a195409280ad018217541ed871701e22ecc06b904900ba0cf47bb43db803600540788717177504963318667010e0a4432c82370476071413881b70036005411e910b032a03c409283db0846031406e859717750f6e33086670696442c0ca86650cae0bf42cb80dd018a108428f902d07b632ec1f18cbe87b7065488584a70db61f0438386610cce0d2c30485fd0aaa0b9c2a884a907b6327c10881fc8aab065488584a70dae1f44391875d09521554341475d993e035c10890988b2f03c45d980d72092017419e8fc485fb199432b86550cc2196467a84a90a3e33c428a8b0115a20c9c5bd41478caa051c06080bf0baa02b405c808b0cce18242fe866106961d740d182e705fa165c17f874d01e219645d98bbb174e0cf41638a708b2f068c885859685fb18242fe8147017202b40608655017e17543ae81a305f91d76330866701160d2c0d280f30e9b010438bc58300f91c26134809a8e0711ec17345bd8dba029a2aac14d20a103ce33386630cb209b483682ff203603cc25489a1180903ce32b865901e5069607886570cb22edc5dd8f5905fe03ca0a3c555194a0bfc0458ca9028e018433386570caa198432c834b034a0374020833d156612a42de8cbe8d07199c30485fd0cc20b7c1a385508aab022c0a380612216199c32b86550cc20d2c0d280dd008215542dec4230a221234244807a8aab037402e819507d60bfc0de84a70db21f4c3898229047a401a253c4a719e2350406b90d4894f102c3dd43eb8cc2199428f8657198e336c66c83e3867a12a428a8b00834b1984333808b0696199430485fd0cc6100c0d2846d05fb0b9c2aa41a58cca195c33086590a3e069417f90f709522b440d88ab2834b1984332851f198e2fb466d8cd907da0cf428a8af2828f442c0ca80f117662f345db8bbb00ba036c20580a70dba1ec439f82ff032a03c40d2833d19020b1c2368ba68117196404580b3017e06240a38c7318ce017414182fd084a31f4857824b046e105c6328be3047a00dc1f18169019e31e21f1c3ed18f10bf614a90d6828f022c17e814701e22f0c05680b907c6432a17ec147011602fc059865905fa092c11d870f094d0bf604586090bfa0bf417385db028e0fac05680b90aaa0f8e020864a878b03c45ea8f5917a216f45db824b07890bf604581a30bb634340a38189017e02cc32c868302720bf4387823a85fb196417e82ff0dd2351c1f18d41082e16640df80d90fa61b6443f80a68dd312a42de87088d071984332851f01e2195c32a8bd51eb22f445e685c18d0e14545bd459799b23294623840b01b22e1a2aac6650cc6100c83682ff02be423c1639090894f03c41e2c17d17350bf633086650a3e195c32a865919b230a466d8515153a2dec1958ad0834b1984332851f01e2195c32c8f5917a21c2c5e6415f8cae196453d8a7707ae29d20a3c08b205a176c86181471962347c68a8f6506ae155c0af8c5301d606942cc8ccd158642bc64880370b2d06962fe8cb10bb6347c68a85570c0a15e432c896282bf176c68f811d212e12a40af859902fa2b0a0a3c08b0bb634342fe86050af2430c81681890cae))))) (q (q (q (ReplayFast.packedGroup 6 0x13c7bc4175831a05d2325c0670c951c5e0c691068e27063482c470f881a34b2385c65320d11c263268fb28e0f19347ce407580b201d2038c05900e101ce02c807280ef016403b459d8c9e167229ec6150a7914fe30a853e83fb01740fe43a980be0ea21d3c05f074d0eb602f83ac8757017c1d5420380ba080a0ffc05d03fd04a602d8128824f016c093412380b6048a22bc61708ad115630b845488a7185c22946898c9a1a22181c653060512b632884ac8e0719447a643098ca60c22183c653060d0c16329830488a3185c228468b8c9a1a2a347c64d0d1d150630a85408a6f185429b45398c2a14e203fc06300fd1c063e4872e8dfb1f243c945c18fb2170237cc7d90e391bd63ec86f48aa31f042a846f78fa240aa29dc7d10a751bbe3e887a88dd31d243a346e78e921ce236ec7490e411b6e3a486f68db31e343c546d78f1a1dd2360c78d0ec91ade3c687588d671edc3d346b18f6e1e7a356c7b70ec51a663db87948aab1f942aa46978fca1e8234ac7e50f351a4e3a187b48d0b1d0c3c246838e861db2340c7830f65198e3d887808cbf1ec437e454d8fa61532322c7d30e9517f63e987008be71f8432f45cd8fbe197a2e0c7d70cbd166e3ee865e8b2f1f6c32f457f8f7e17ca2aac7b90be5003635b800c8aa31acc006454d8d62003229dc6ad001913be17f819504fe0cca25dc0dd00823fd225cc065213d12de32a8fa8896b021c7c544b3810e3e2204fc083013d026e041809a840f0194103420f80ca083a105c065041508260328208841b0194106423b810e08ea11ac087046908de04382368957195434c44a78caa1a52189c6590625129632a869288c3195434b44258cae12d21f5c657096d0f6e32b84b887b3195c25943b380ce0eca09dc063027501ee030807a8103018404040998106026204bc083012d0276041809c878b186c2a6435f8c3a118203ec06100f90c6632c8318862b196418a43118cb20c421a6c0851e8905ce042817282e302140b84177810a05da1a2c65709750cde0228f6285fb03c45e8429f81e22f22125c0f1174d08e60788ba2845b1a7c33e42278b6619f2100c0d3208107be18f8268837f16dc13441a584f2035c19e829a82ff065402e82c720f505e62888443097104963c18740819719b433d8346814f0d34337834481171d0c3b0407f808614ea03cc07919f601fc045807902be029c0ae86090bfa07bc170908b0cc2199c1a380850cae196409281770f8e01840128207015e3fea053c07f0f8e0184332866302fe02b403e83cf07f901e6045807f02ba03c405390b3040201e48408bc319ce016c0c6817901ae3094073813f02fe06847de8fde80f3022c05390b3040201fc03c80ca82ff3f3403f40cb83de03c45dd80d7174e016c0cc90711746039c09f8fcd034205fc5e840a7811601fc0f7815d01e2032c0539081178632c4673818d02f2035c13b8c2501ce04fc7e681a11a3605fe20a8fde814f01fc04581ef0c1217f417386610cce0d2c053807982b21f1c0308079015a3f320bcc0f702a640747d640a78aa2057484583d9221607bc065808501e2195c32c8bb31776035c5d382c70332029c36d87c10dce05d48358ba282eb039c09f81228117022c03f817519f603c45e187c700ca03840bf417581160a2c859806500fe07bc0ae86670c1217f4330866302f20d24170817521163eec84f820d04de069400a80250a9e037c03e8fad076a06841e4815d211615441ec81bf00b634146808d0901b243cc83741bf83de317462f8c5901b241bc02f90f282f3022c032807f02ba05e4845909f002a00947d680ad02fe069604590b301e22edc2ed859917a905e6045817901c201fc3e3806502ff056403c4179811601fc07885db17aa03c48598bb70b32105c13f81ef174e016c0c7828b179a1a0405386d90fa61c4c3ad817902ea08f4115800b03760f7c5d783ed155a2e6a0bcc6dd0f621cfc13f80f1031e0b0419d83370d0e2f440d08fcc82bf03c45df408b80fe022c04286570cb2057c0788bc30f8e0184070807902ba42040c681ef01960a7c68c86850816029c36d87c10dce33ec09e818d01e22f0c0a98ff0824b04942a8415f85121912045c07f03de18242fe82e70116018407087c71ff504961eb8c4f024a0b1c656412582be2a02065c05b00ba310a045c15d211607bc04280f10cae195432c8bb3174e0174141818f058e176c5ea84170b322edc83990af04960a2411d823d175e2e6c01280cb006e05a47d683d703422a843438bd080ff01fc859808b084a049463b841306ae05e48598c73031e049463b805f18d609fc63680d7014e1b6c3e08751067a0a4c032817f03863ffc104417f98da049463b805f052642cc6358c65047e15a482e4179811601fc85985db0849058e0e181478526028603285690411022e050807f0116407c0b1818b19ce035c8598201024a345402f80a70dba1ec43c08d19183a108c11c8d1a81e7070c0f540a18116407c03f81250526022c3308667069602840ca90b3040201943328663183a02dc058842301e60fac0bf82fd0082129c36c86db0fa61f0437787130ea243b40a3807d04120f440e183fd0e11051e859812502fe0654032854f028e0ed403e4147a21a0ea469c8d350952036c1af40a1a16603c45dd81a502f2051a045c08b00fe03c45e180e100ca) (ReplayFast.packedGroup 6 0x91411f8e0498ef059463b8c7910c131ee1a0823d002200840f28a7b02ca30a463b8c7985fe1cb263bcc3510a3225c425480f901e076c4284c73844a1e6a638c083080522ee45d8c6d844a2182635c08509ee0faa430c86102fa2184041808702f6379a614c083010e05f47084c0f810a19f42fc8c2907b6212c041808502ca2f840c08c0e98d3020c043808502ca023453d8e05047e380a633c08d03b637fa631c5a5114d314e21c8452912f021426a8896989f22dc4334bf99c6605f46ef4bf59c0609247604a7b8106021c0428dff1d6a090475b4897887e0f6a448c01100420792445c88b058e38cc0c08df8911f1a84230414b8296007c059888f027515862b08610911f124c42d488b8106021471f81811c011e6e3298087010a0c24634879a907b29ec137482f8b6209b239bc5a5044a0c242ce86b30e6d20ae2cd86990a6d052e627883f0166007c0a58bf5097a19b409d882f17f220f44458c67112220ac195883b111e2182448c08502ca318a415c6130ca620ac61985f30dce0c24447c22518c9222e33d866d069521860418087010a380c0c08e40905f313c41f814b17ea12f433686130ca6225c31a87d1094e12dc44585b910c20c8c448888f18a620ba430c1b110c1313e5fa814b107e313c6358897912e21bc1938860912f0c8c195889698d7020c0a586770cf6021c136866d18cf18d42ed84a698cb21b419588d098c7318c221846d0689318e45f832b10cd317e294861098bb09bc62cc011004207aa629c5270b4a089454eca9d0b39313e33d86770106021c8564c4b82ca22ea623c085187f110c28283449873194c2e04bfd9052169442c4bf98cf619b48494beb8ca62faa5fac0b3003e04ec041872d02922fd40428ecc8e5b020c0428bf917f9052e41f801f016604ec0a58151187e1cb241ec2b110791cb600f80b3027611cc0a5846d183a20fc08e88670e5a1aa415888890656118445f48898c4a30e2396c83f10ce1894158811d0106222419182cf17f20c1439a872c98871afc1674c3f82ca30ee04180851c0e06047214c39859e190435fc6bf0f9d30d600f8011023130ce2d2886c9853007c008861d0231309627184ac983b021460cc44307b53036017807321123d72445c88b064621a2604c18102f6383a1a7c31f054e0d3a602cae308a1300630986410f8a1e442e085eb0a712ff672281811c112fe60bd817d1bd92fd60be8e2497e30a3c0e5820897db0a2c5ef4beb8b4a08943ea873306052f9e334866103a707440e9861097c709d48414bdf8386082229dc05d037214ea3ecc3610fb12f5620b83570aae0eb25e8c55707552f3620a86f697930a0c0ce903283bb084c0dc81dc9787034c06a8ee2977f39c41de8e6c9777011403d47e38fc61f0a5dbcf510c812ece1f683e71bdd29de53b83a6975f1084252456f88d20da4252856f07652eae0278116974f03542058b9a974716642e34b9b80b63f7a5cbcc4b04512e56029854b03d52e4e029802a972314bc31d8610971f38ec2348e36971b06345c5d019024d1e1e26387870a312e262ce822106212e1e2408489072d026e06f809a96ff0ad41884b7d86563d0c7a48f9a96f7148c29c4b7789b219f208dc0f702e1045608d801302292c1636d8186873f16b433e4395872a005c1cf4ae58d4619f2571c6d70b992b6e3b887910a6e17bc2284ad9887e0d7a56ac38d06bd2b4e0998ad18c7a11fa563c63d05c12b0e1c683c4957f18f409982e08f131f1432047878f0e1e243b8908508a6179c3204ab98a5a14ac0154ab78bd21902559c43f07b12aa61518c18954b0c7433e4aa18ba6031254fc63508c12a76359859a953714142304a97a10a1e9254ac01303c92a0e33c867b07f92a0626b83da8aff1574358857e8dc7013404c433985fe0ce21d4c3a90dc601d2199c279067a0cca53dc61b03d500e606683f10072023a53cc03507720ea453bc6e300e529c60208098939700640b949a18a0625b622183d892cf067c07e8170880b16dc202496389620d32486c635094d22f607080471ec122e60cc82c7024522de22184d309ea0f6243fc0cf00720fd4047487987a601f242ec03300e91f96130867c86cf0da41b386108fc31d5c1d344a384fe0bfc251417f858e05fc7ec81fc8fbf174425247dd879201ea3edc6a906911f661e183b28faf103c37b47d3868219f23e8c6350d3e1f2627d84608f8f068c09d47c18bbe19f23dfc261012d1e2e021878a8f770a3415647b98822156a3dbc6a1094d1ed626e867c8f67192424f47b186a60e9a3d5c36307351ea62a286108f4f0f3c7dc47a1805207aa3cfcf6f0019099613282630cf91e6e39987d48ec71d8c36147958dee1b84361875700ea00141d34793921a410a3c6c2bd02211e2e0a98ff48f0b08f404d41ed839207b23c1c6c700e91e06210836107651dd607a813a84d7064c075904284cf09ac33c82668edb0d841e1839a8ecb152c1cd4763a0121c5a3b0c36107351d7680b904286c70d941b186108eb71a7c31a84fb09491d660218ff48ea3173436c85188e9b18f417342e58c7a0b7a16ec2dd0c060b923a5d02f07511d260cb8fe08e7b017439e468d8c9a1a32196c41306591ae602f86b88e8f0634802474381aa44023a0c40f20dd1cfe13c909889e71074279473985062e1a397c64d207d1c863268f4a8e3b)) (q (ReplayFast.packedGroup 6 0x2a02654c01900360afc18d82f0992f0bf464b4ca580ae328e163828317190bf605e80b900c2195432b851105f9325e1da854908ba117c64b83bb1946048424382f89947187433e80b90156018400c800f101e0c7c04b8171193f326c6a4817d1ab5326e0c0817b1a99325e1db83bb00c2370422f8c968a93007400785af0a920e6264bc427085631cc03280611b42204c03080631af2358c073818d1735204e14282771b92176c6d943a99912370a001c00b00060ea2090c649090a04823fbc3e50739088e2d48222824304842498c971026123c033801d001e1fdc1dd83bd0b0e0e6c7974121891e211464b8061003a003c24987fb0b0e0e6c0908800992f0064007813d0c92121408b8c729923019c64883bb077a39d2648c06700c235a41db8d6698e7018c0308c72991b12fc346412186f2370208fc121023e3f9a644c3bb077a3cba642c6c31fde0e9a640c01d001e15241cd4c7d8b6a19f20fdc2970d8607ec37b4a7986a629e263dc06700ca01846d38edb042e3bea63cc06500c236a476e82171df931de810829c98e7319c6b1806300c231ae09f8d7898cf050c0a28e3498cb0064007811698c7018c0308d83058e374262cc6d909961462627c0e71735312e0a181451c71204e324881298770c6c1a54835906a1fc2409c48f090a204a61ac06700c6018475081431b85204e033806500c20074007801b0b0e0e6c0f58f331e0a37147988eeb0772084c4094c33842a084c76f4c29842a1fb260ec06300c23a8c0a18dc4981f003c00d81ea907b19d441e4bf587a602023a9c6c90ea60eec1d3800500e50cce0c7833297d709dc39e46b98d7207fa468c60b0c1e0752464c31d0625230e0dc88bb850a07fa3c1c7830ed522ce02080dd00f51e9e02387a6916310841d948ad8ada2f7a3efc69d0fbd229e31b84a6896312c47d5487d9f4e081a3afc3df0b8a1a043af487b895205aa43ac05b0336420a436c27d040521a60cc812890cf135c4d0486581ba01f2431c22b0e36218634985c490bf0e4c02783c490a30c6c5bf484991ee043451e4835821a2122416c0650412008406248298f8a1e4429b477d898a194415881650ef9203e32c831b0cf918ce2e5863309491fae21e879f8c7a184230fc5a70c3d1e6e0218fb88e5b0de4356c5250a6d1a9631b888e8c3f0ddc29b444f8bde113c29f44b78b5602341eac59b0d5a0fda127c5a903b60a64128414b9dea1664784410f8c26132c321410b8e5a042c416885f029602d40088021040e204408781f510fa15ec43d81e903b63a2c42f82c71dc9043e41680830022021c0108ef51c3609041228ef91db217740f4854b08023c1478083e710e9042e085810f10b5091e31984b68447076c2a0410f890a1cb400f8011021e124c0898c3b02ca007c0088835090a124c08988ba821f1a943968c1d0cf60d22085c72d029620a430f824710d2093c6278865099e30cc3f586130ca6020c043808502ca17cc36d872f10c602341ea8e031bf2061c111810f02161e7c0ba472f89b62182127c89710ce059404380851d860894436424782961cb4414824f10a2184c05a8083010e008404284c502ca0ac43298ec31c0e3a1412385f30dce0c1416382071d79093e414861f0e5a093c309872f101e22bc3cd84d110c222823cdc2250b4a0ac45f5879b065605944598c6b1159203e11285a50562020c04384cf0f3605f4710472f8c3e213c45888290e5a093c0418085099e218445385ab011a381c6258c6b07d62344632872e849f1cb4414861f1186134c26d880f0562184c11285a5097a194c2f9879b0dba093c464480f9052187c39688c309b6134c4538c4b101d230e25e8bf509ae22d40b288c3056216946394bf58e5a22940468083010e02147108bf51c0d2ff636b8450960b16ac631472f89c21cba127c0cb011a0a54127461f8c3e20a2448c5c110df1f14323461f8996184c3298891186621b43ea85c1044a1a5c3e286410bca187c310859d10de16e43db48918c26194c7a187c517fa1702445ce4302fa37aa407c083010a381c1f68ed08f271e4c0da472d8e5a203a430c5af18e120fe31288378c26190a417c5a3106d203e40788289037020c0088087004207ac13748178106021c13682670b6a3162407c31f0106021c153882e8e5b1cb441f478b82fa378a396c083010e0214448872d101e1e2c4308c35112e137440d881702ca0234701478b804208f400881e5111602d401082070106021c582878b181e05f470c4c0f8106021c109817d1aa11e2e054878b10c12c160548011010e021475d82131b12162403e4a7b852a1782407c72d047a008400881e9101e222e043808518523ad2390c61306561c82396c8910296192442d80b50042081c11284bd0ca6184c4368a7b0e5a042461a84dd114e16ac0468b050be51cb6041808511161cb25fac22514f712f4329861310da312c31284d7114e16ac3214891829608f403c8011004207945fa889114f61aa460785ad101e30a253dc22510b123260b288a291232fd411e80110042224411288c918f2079453d48c9847a020c0088021010a0d0c60785af0b5a229c41281e918ce2322448cbf5016a0084103823d0106021c0428e031d063aec4488eb504923b041a18c0f1d8a16bc76482c707da218a5fac083010e02141a08c7b18ee2fd463cc083010a) (q (ReplayFast.packedGroup 6 0x23146b58c91081a0d6c06c82c51ade0b2c2a785db1ac201840328d5f103a1634108854b1ab90b2e16588c086b7018c0308d5903323592165c06106b22e840328d5f00c635645ce8b9f0472015c16282cb1ade0abc2b0435980c201946af828504ee35bc2ed8d60859740cc81883ad00120d6c1ac86b50596154a162c557050a40cc81883ad00120d6c1ac86b505960b142a9c6410aaa1f0a215c0610a2602f42158d6b0a2632ec05e842b00c2055c6e2453d8a4a168429c43bf8c8e201a08fc647077e1adc3e640ef8bba177c33e834105f103b613b8057216e420c5f5854d1f9e15642a980ed01de07f42aa811f0f861904403442b885614f4413c157197520561418fd690031aa4407442b817a10ac0338e78885702f41dc8e77085620544008c0f1cb120060328e61042604844008826902b01947308121071a152c72c8213100b209c40a864709923e12215c3b5077239dc0328e610242145c72c8213085514f605e8e71076a0484031853d027a30d41dc849f08be050c74f453d817a048429e88071003191c62c87cc8f0f3ccc3b2c3b91e6114f624381f68a2f007400787648857209c3c3881883ef00640078118817b0ed4090806700ca018c030801d001e10ac05e81f71b863c0c7508c890a2e39bc22f849f073604f42a5818d1dd20a5c3619009024e0b1c795451783ee019c05e80611b8632240318ea100ca3c0c215814101ce145c361900911723caa28bc06100ce370c0318ea10282019478182971dd20f762a58c0e85fb06040bd8e0c83ef0f741de80bd076a0484033806305fa145c0fb81431d590e7e30d839e8a2f0bf41ee80bd00c605140a18b8e85fb0f741de80bd084e10a421583b500ce0194031801d001e006c28b853d090e0bf41cd8c911d5a3c3407387170dca3dbc36886c9052e08047778f21100207a217ec805076a007400782fd072d20161de806700ca018c007801b19223ab478680e70e2e1b947b786d10d920a5c1008eef1e420794400c23d04be3d7471642fd8b66186c17e8121017602ac033806500c6150c2a588011d263c4c72f846b08c600c407386110e2e1b947b786d10d9201c463d880505d20ab411e85df1eba3874435c3f90fc9201600c801b057e019c032817b05e23afc1a1880f09ae272a400c54b00ce018c4008e8d052e1b0c75480571007063c14186f69003063403388010d860a5c6528eec9003019c8049043024e039c3fcc2c71ce514f61de80bd08520ed409088070ff2191c3e287cb0f861e443588f470a7a200424f87ed887a137456a453d8a7a200c40285b90b9620242afc6210d1114f631185230abe14f410987ec900b019c03286390af2148429b85a11009145e1ee83bd017a109c215812102ae201c32387c50ee20424033806500c6015c28b84570ff6117c7568f0d19463cea1f4c26105590f7605e806100ce109c21583e9027a055c6b4806100ce018c6bf818d01ce01941ee8da68feb05ec6c743e980c202f403380631afe06340328da7084e10ac65d8d6901ce04fc1eecb9b050a09dc6eb85db1b6d07de0ab845f093d02f62158429084e0eec0fb86a90bb2177c1da866b0cda1a7405e83dd07d221aa1eec4a100ca018c03080571aea36b46cf827b06ae0f74045818d0dc10fa6250806300c20fa44438d8487d3128400e800f0fea121c1cd857b031a0fa42ab81b111190fa603080571b7a09dc1ab83e907b91fd6090849f08be1fd2443c35717aa2ce41ee47f58a2e221c0d887f491270c9c7d0488780c206cc09f8893112a2e845ce8d6f0c420a142ab83570ebe163c321486b876e0eec2138429085604840308dc1196e121c1fe87f90366221a2e1c17907d515260bd8d70817b02f405c851100c201946d58ddd0aae019c0318c630a9211fc31e863910d51526033806500c61804305860f0af20b9c43541f7876e0eec21384290856048405c8061003207dc6e08cb70b86325c03080631afa01942a48da48b870064007843f09aa170c1af4cbb8032003c0884cb780c20edc03183bb1afa0ed424f813d02ae32440c680e720861b945658cb709420d5c1ee4cb780c2018c6be80651b4a02e400c8549192f05cc6c645498e72372a0fbc3bb084e10ac1da812100ca018c0308c97093e04f42a481f71b42371c6bc88130a0a272c6c58b8b83263f820fbcc97076a048421584270776152431a849f027a0074007839b0a86186c17e806500c601840ab8b8b08c6141430889cb03ee357c6ac8cb19ab61ce46b241f7803a003c1da839b0a960eec213842b00ca018c03081f71aea35cc01d81b9196e35c40748cb1050a09dc6c285db1aed272e05c89ca996f018c030818f1af532c602b90b70dc215343ab83a3195107de032806101ce063482186ed0eae32a41d181f71b2200ec0c680e720863dbc05c806500c2015c00c800d037636740bd8d87061e3eaa0fbc0e720863dbc0fb8b9a99530d5c1d641f78506018402b83a303ee003401d8d9497170194031806100ae12946d58d831ada176c0c680e71b76410c13b90188a93048424f813d00ca018c03085491b56360c6528dd08a93048400e800f0736150c30d83970a920bf405e80b908c611ac288861109ae19f405e80b90a22118c24f813d003a003c1cb8ca900ca018c03080571b4235e46df881303320b1c5c54ca999520ad405c801902e2) (ReplayFast.packedGroup 6 0xed403280e7031a07cc65a8e1d1e1a1ff43e08efb0816209c22d86b71db63c2c13c8746904f019c0328061053e1ff465a87c11df63bdc13a8ba683e701ac07380b9003215641de825b02e606040fc814500ce018414f83b503e638b45fd87fd0f82388c404c76304011f062ee87c08ffb007400784d70a3b11741cb426389ae100a0f9c0b9003205cc0fc855900ce018414f806b021202ac031800f0132025c26b85b703e6098c67f815b0ffa322433e88350a3a11641ec426389ae019c030829f076a098c3fd87d284c7019c030829f17421f4a0f9c229017200640b882fb081607ca114c06704ee0a0c78f41f38156003c04b823d031a039c0a280d10062019c02b86f7216e404c361903b00e2080435b81f308b608a478b425b82f60514068806700c20a7c055806500c6015c0078c7505fa3afc7678e871da602640c683f907f61f4c2058ecb040209dc7e041f98ab201ac0338061053e02ac0328063001e19e433786750cf607e428f87f902f6209c40482fd1d7e025c12d82631d9e1f4c7638eb908163a1c35b827d0e8d209e0338e310fea3b5a404c4f5139507e63fe880900d6019c17e88090cf619d433786790ab2019c030829f00d607e441380bd103a1adc1a183e8904f019c0bd8ed69013156403380650fea1fe47188e1d017a20244438e22901301940338e1d0cf619d433c8061053e02ec0558343103a0ab4109825d1c291ff62ac806b028a0424033806300c23ccc0ad80bd0ffd1fe60c0806a8feb02e40558019001e225404b47e5a02e039c0ba81f30aa10fa605d80ab07d11ade56a806718f6084c770455980c2019c03581810ab2355205ec51501791566030806700c635fc0c680e7027e410c37587290156003c04b823d0d6e15646d746b780c2019c0318d7f031a039c09f90430dca40ec0328da70172006413e81bd04520bec0b887f48ab302ac0078097047a019403380611b4e116c12b8d991b6e084413b80d70539116e055800f04b2025a162c1bd0a99099600e800f09b223020fcc00f003609940f241f78c160d7a035c1f700d6019c03082c500d607dc41381f8874b0edc6d443599aae0edc6a942cb9b6a0edc6dc42c59b8637041db8dc48473018c0308d7d076e36020fcc061192235aa0fbc1f9077a07dc0338f33104e39e2047c249011d07e6033806b03ee3cbc4138e7483ef0eec1dc806b00ce39dc0fb81570f0d07de16584e107760ee420c806b076a019c03280631e623abc6948d251e1e19240cd87fd093e116c23f863500ae03440a18807194a0b14404406b876a0074007806b072e121c00783b5003a01ac0fb8649072e116416584e100ce018c23f863d05e901ae0fb8019001e156403540ed80ca018406c8da880d70d64030823905961adc20c81f7076a1fec03280630ff2192471c8e61186230b40cd83a51be60fe41fd83570fa639a413b821501a6015c5ea9033027a01ac81880ed075a001c0fc86b48fa702ec0558343055a177c3f243a580c208e41da87fb07ca00bc06483a51cd217746078c5306870d0c3e94c5380ca398405d80ab00ae0ab42ed823d1d020a140b44c0f8172006426b817302fa392a1d2c0c9005e01947308057001e006c10a8277074a05a472c823d0a9607a23fcc0611ad50d6635b83bb05960f9420c87f900c20d640318d590336015c06c8431179a1d9a3fcc51505951ade16580670d6e39e428a806700c235a460780631c6e066c20780d500ca397c1da8057003a003c81986e1209e1a0c3fc839907ca10c23fcc54b1cae084c0dc87f903f930d63708683086130760dc81fc981f01940338e5f04ee0a1473385db1cf91ade35b81f683f708947a041f780ce01840fb845f1ac639bc1dd8e7083ef018416583b500ca018c02b8c0f083207dc6e28ea31e0a066c28b8eeb183a00cc10980d100e21b0c7f79009024e1c5c00481fb075907de6078061077607dc6b14c0f80ce07dc7374beb8c1e180c23f4bd581a6085413b86f717361b0c0008070858b0b143844ba19a662e761de8d20971f06f439e4b3984fa40a256ac295042a31ea3f1c7e305d9230626d8396912b0c740b843a584ee06e41248169011e0e94369904f03fd22361088bea8ff70074007861d0c360e6a215c4c118a50b2e21587fb05951ff62408c648d6f117c35b47fb890207da35bc15718c9156622f8157022515561098eea885710ac42642cb8ab20b2c03380611ad210ac35b842b0596019c73c8559090e019c0308d691922019472f83b50a2e155472b45598596019c0308d691cf20ef406a8c91185639ec0318e3700ca397c11c842b076a02ac00e800f0a3614740c681430ab2126428b8c810736395c33e8535006606e410982970d8a1b242fe865f03be06d411e833b0642025c6f8817d048a39241868e648ab301840338d6900c638dc73d81431cde192440384810ff613ec27a88090ffa0bb426087c50ee2115a2a9ce4902fa37c2165c2cb0856154c2ac4887842a20722acc3b90776156473b46b78ffe01bc40e45598ab20f7472c455980ca39842aac2131039154e1da82cb07720eec73f848100ca018c27a8e391cc239dc28b8e591396392c0688c4b01d60d6e3b182968597048421580611ada01840328d5f00c63564231846b059613d46b580d9081a272c65842cb80c22e840328d5f00c635645ce83b500ae)))) (q (q (ReplayFast.packedGroup 6 0x3e2ab88ba801b018c006874703e601ac05d83bb0306003c1da801d0a3a03b200ec3b50772047c0a280d10776018c030824b00ca015c0768e9507f61f4c74d841304ee080436186f7031e3aaa007c3b5028a03441dd803100c602ac032801d001e03b474a83990a6a152c747821303720a5c36285fd0302077c3c28dfc81770034035806300c208e4030800d00c601946ba8ba501d202ec125874703e60ed40768d810a3a103405e86490f8223146bb827704b6018403180651aea0ed400e800f0732152c6b982111039096e1f283fb0cfa036402b869d186a231c077c191031e1f8a074c747001a07cc03580e901dd08e60c08d4a81df0184006806300d61fe40778d4a81d319ec33a867900c60184125810900ca00c41dd80ed1d2a0f7474782131896034414b86c301d23a6c3e98183830237f2074cff700c6019474a81b904ee07fc1d181811bfa1fd474480e90a75047e03187fb18a903be3fa85488177003405d806300c207cc07680ef07ba35ca077c063001a018405d83b50e8e092c0f980ed0ff60994324848d01de35dc0328d750422203205dc3b503e6003407682650ff6018c030824b0e8e01ac08480bb00ca0074007801b00620eec74a86491896034408f84990736145c29a8e8f042606e414b86c50bfa06040ef8dfd047a096c74d823f046a3a5a08fc00d03e6018c1dd83b501da1fec030824b0e8e047c0778e9a823f003403181f3077601946148e9481db018c11c83b907763aba006c11f0e8e060c076864900d605040068109076a127c21e881306bd0b1626e835e830703b4006874700d60ed408f87b3021202e405580610032003c21e835f09ba13540b980991935047e0068481058903b6006874700d60db40768649027e201c08f87470c920034035813f01da0ed4033806306b21ffc24f83bf08b21f3436c81830a320bd42708ad086b3144c068806b0e8e1924006813f031a039c82190170df606d419d82f88597130421c8450858b20d403540f19f4a1a22076c00d00d60074007813f017a1ffc5c3800d00d603b41c6883481db01ac09f800d076a02f43ff801d001e12041cd403d83722232006c06b076a0184078800d01da022416287fd00790b1600680ed01120ed4243801d001e0e5c640840281db07cc035874701e20034162840d00f20ed43fd806500c20b2c0768d4f0a3a0d6412d8d9e86b30184032818d027a039c5cd82791b450b2e24681f300d61d1c078800d058a103409e80e700ae124c0c680d9017a410c462901719462e6c37d8277036a1af432342c5830201e41da87fb00c2355c28e82c504b636e2162c061082601946d4813d043d08a62fc85f508fd087e073818d0f0d07e60c68762807b272c64d400d83e603c40fc8061031a04f403580e700ae00346e98353007a087c162854d030236c40dc835908b6366a10fc6e5208500360f980f100c20034165813d00d6039c1db80bd043e0cf46e5421f81ae06343c9400d81e21d1c0f9806b001a01841a083e903020d62006c1f300c203c403585db0452106c0fc818d027a039c0068dd301b20a14030805720260b1c6e5400d83e60184078806b0e8e176c114841b03f2155c3248079052a04f407383b706a62f2c3e0821f0af600342ac8f71075900360f983b701e201846ec851b001a207440f880506f2137440c400d80d600f40f9835308360a140c680f1027a015c00687e5118a06bc81942299bb60edc6ea421f83e603c4035874703f219240c68061052a04f407380570836155c1428821119600346e980d91735003614285570836039c1a9803d0fca1eb42e482ed0f96426c10f81b9001a3dbc2ac88b90fc507e60328061074a3692078c1f307760ee4035803101e21d1c09e83b500ca1efc40a80d106b608a478781f900e2096c1ee8c78845303441da83b907761efc114880903f203c414b825b1dc520261da83b907761efc07880e707ba096c4048f2286b70ee41dd835b03020f74717435b81ce060406883bb00ca387c1ad8e16902b04f4409c1f3077601ac07383b51026117428e871701a200c40328f6f0d9206040388e1f0426145c70b481383e60eec1dc806b0172006440984d702e605ec76a481383e60ee41dd806b0156003c04c81811c5d1efe3fd8d268f0f09dc3b1c0d717351d7634e867c8e8f1d1c035810918e51d1e3a380611b8a07cc206806b00c635e4073818d01b21d7403080631af206340328da100ae204c81947478e8e034c0f983bb1e3a1d1c06481f3077601840af83b50156019c00787871a0638ac28e85dd0bbe1efc33e451d803a003c1fc851c8e8f07cc1dd806700ca1d1c3c38f05052e0f7477547478d8640240f983bb00d601940318ea31e0a039c45c8f2c8d6f063407390428ab3066c821429b8332205212dc5dd0fa508a60738808817b144c05e41f981ce1d8a0f9c55900d6051406880b90156019c03280630032003c0c0817b03e63c447588e311dae063404b8171047a0bec0fc893b04ae3bcc78c8297037209f45cb41f980c6019c75880651e223c9411482151fae3cfa0f9c06b030207e42ac814501a2019c030829f015601940318057001e0ef40f98c571d2637ec7568099012e0fe411e87c11d3208a42058201042a1b0c36586f70e52069c14d41f3803202e40358559077a096c0b9818103f205140338061053e) (ReplayFast.packedGroup 6 0x36ee27d86329b731b542184d879b0e1f526dbc4e1122136d61bc8b2084470ddc1114daf86f636ba6d8c5d3094d36be1bc8b169aaf355c188452f8a4e1672132c52f04c90e161c2835e9b5b17c425646ff8d061bfa680c5250b4234026d5c5af080d36a634e84a69b4f1a7445346fd8dfa367a6d2c69d1f31368e2d78a709b3f14942ce4d118c9e34426cec1db11a936561bc82ca937f07d42ae49bd937a26fa625c615189536460248116896b196425a4cc78b7213846634d8f8b721e1a6c6c6131029362e22286109b130db41fe4d878ef212b26c2c6510c9e2d6a6c1c5c10fce1a3a6c0c1c51ab535fe1748abe9adf13842304b518c6a223a4e3cf850c8126de4db85ab0b46271a4dbcb510b4a26da651cca31ade26526bec4390e0535ee099874c9aef0054014839698bf179c6024c258c36317a5c0c64f17012d7e21c8c2493772d7c2d185a513752d7e5af85ab13a535d63118a689ae735941884aab8c4218943118aaa9ae319443278a4c9adf16ac5194d6d899212fc5154d6b86260c540438d649acf021404383149acb0aec15e802a9ab30c5418980870c0635626adc289046935663508f95062a355e14884a6896b0c4425a86108ebb186c2d6875c93b327642d185a5138527664ec85ab16d92e2629385bb171135560e481e4970319343288b809a0b19446824cc78d36331a6a9c5b11549351632c8d4496f3132c2628b789aa328b42618a469a9f184c4484d4d899613145234d4b8c3a16bc26e88009a8f10a428c4c2d8c2630b26a2c2b50fd5350634e846096d318843118b689a7b281469cc1b1145934d62658a589a630c745bf4b6189a2132c5b04d2d899634b2579c4cb09a22bca696c4d116b934a626584d1145934962688a2e9a47135421f8053009e0d7a460c8c10469347e2d285c090f716c443d4d1b9f0a0bb268cc2b506312ede2d08bb70d5934562d485c097fb0de4356879797fa1e5a688cf6d0d5934361038578918314b44604d0986f21142344c5bb0c4e1a22682c439180934060ed8f5299f7136c4884cf7804a08d267ac10d11fd2f261768bc899e3160c5134c7398e61e5a676c0150971339e29186231ea5338e2d085a51321279e31189e699bf161c5354c5f8c7a317a602c6171809336e08a8c1299b33d0c4f44c7998f2285266ac1b119a306a447a4ccda01a2662665c4cf0c2e2052663c62d0949326e2678c9a998716e42f04cbf8c9e20da321c6130c8526f62d089bc996f284c658c1b114b132960d8898e994716942d18988993713445144b638636275615a8312937f27542d485a7137d27564ea85ab16c526f62d285a31379325e1e28589072d324626784cb09a22d3253dc5b914f53206025809898f713445a84c798b76283a63ac31d062131ce36b8456907b2b6c41e401d8b4e0072632c63708c12b8e571845698c706c45084b97972e29b262cc5a10b81314e0b982bd0621312e32785250b4230c67b68538985b168440a4c298bf60c42552c65915491e9632a87a4926306c40d489308f4b18d430846fd8f4a1bf43564c118c2618545304c0f8d3a2a7a44fc00d113d2f460138017022d2f267d18a68974f0be4645468b8c520ca434548c58c7215e2446c31f1189209e34d88268fd322343f44ba1833e03f40b94b97865227a25c6c49302292e1e0378d6e96fb2efc6b14ae5888e1842570c447026e2b4256ec60b026e041a56ac447020d2a5e27187e294e3186457249cb821a41e24b1c01703d52446353851e919728340d88a52918f06c452b48c58d523f72460c1c5078922ee1c8889583c60f12446d08505d9221e3098617148521ee153825a90db16ec432c57b14a9211602d8b8c907b1f14176483583562442417c00d108920a60e5828f0475209e3168460904303dc08c481f95ba16ec570481d8522178240cc32b0e16304434548158c9a190e31086429027188431289ec901b29842d08a6a9013168450648078ca6193c4fe48058c9a193c536475f882e1d7a25bc4d1096d15be237856e8fff18a45be44a3832a128a3fec67110791d4e06a87528ff7036c150451d80ba2f2219cc27f067105fe141817e865b0354196408f8c1a147201bc037011d065e0cb887a8e5b168439647eb8c3a1faa0eec03303b91fe620d8bd08feb09fc82b474181b21d0239fc0d70e7d0d76209835c89e7067427943bf80a60efa076c0df01d90d3e354834e82eb016c0ba47e581c2192a3e9c0c91eb91f0635088a687d306841f441838ac6060a3dfc5ab105d18ce34e86328f67010443247938342258a3c3c69b1f2d000e2ab80028f0b108c14880c48ec7070c1034747856a0b7a35ec1db0b522dea35cc28b04191566012801303d5152631a87b68a63009432c83191f4e110c0b9451d86260c6418e84b48a2f070c10544b3952e1902258c0d30005069611f81a48007000c35c4499837a21b222dc69f08c10fee027811887d3041425843dd81ba29c21dfc2530a9607140f443a5887e10921d1c1a102350d6e067841102d10d66308836304cb14c401540f18c4203c212dc6a90bc1092e2b388b08473072c259420183a608ea0f9c0170221060e2ff85f70c0a182c7d3811f85160822076c25701d3013404b40bd81d6064c7f340bb86a6103443f86d320620e9a055c04707a201ea035c0e117e9015e2d38536803b188c29188290c81)) (q (ReplayFast.packedGroup 6 0x6045cc8257176a0a0486e4f5f9fea38f27aec6d5085d3b8e5f88bed04dd38f630c82f917791ff601480170ff938ce0268ee29c0719cc30d861d1747100c1ca4b9b97ee1f4e1f687d292d3187409e811505f2051460f490385022e8a200cb9b0802240600483a691b3240448148d791ae06ac0d4896891af23640d888d698db040c0b84c33865230ca5a7c0e1116b056404048af81c22296023807c914703840404315899e13445a74085810e021418a83190cf6183c1ed480b901631b4412488188720434229484b844a020c0438085011a380c1eb81651101211e425884707ae2162450c4cf09a2132c450872f115d21de328865310ed170e2e188a5097e228a2e1c4c3099222d205bc657016e02cc04285c298d309fc53b4245848a090472848bf863638ca1fbc08d07ed22ae0a18e9c8f171e2c71e4885a0623a3a2a9c2b51c650c5e0438085056a0c5a17ec2fd0aa520ee44288bf115631a441d4f59810e021468c4f5588be0e6a7a6c087010a3d327a8c087010a0c7418a4f4d86360c521a2c44306893d2e0148027057d29c62d88a709e8b193c2d184d10b812b3626584cf15993aa6013844915023aa41ec4afb89962bea116c65504592c0626584c516013cbe18e8d6b046635ca6b5c02b02de35aa44ac5b507262252792c0df01313c8e28284aa9e43132c2e04f1f86f61ab278bcf1714853c661dd8c949e2f0dec51a4f1398b6315c62a80d514f13c462fd86750042021c00880831c661ff40854f0f81aa034c6774f0d94c2257c0ed89969e17255c52981db131d1e8602987a107351f960c08bf283ff19d433883cb0fca1ecc136400b801607fa77ec09304e13bee291882a9def03543a94d118b423442776c50d0fbd3b8e30d861d0ec11fee06d87fa9dc318ec17349bf8c5626fa76fc30f0f2612d276eca8107470e8c1ec4edb83a608d276bc5b9094d2b6e56d8788813f012404f4e159c2a00aa76ac6350a1e118235fc32b0c4a3a2435f82ec907b0dd426685a710793b4e0d083129d1307d47444ed180b2034c13a85bc90fb119c43e4ecd8c3a195c26a867c9d97138c2af4ec989a605ca763c32b05620c0a212c61711e103ee07b80fb0849381e0c08e069c0306040bd8e008007106c0014ec5831e03643704ec3852208ea741c62b03ea3a0a760c617099e1702705c17b0302382a71fcde502fa38fa703c17b1c0d3afe4f281db13013aee2cc889c9d7300cc03942d9841a082416c8fa69d6f375c0884eb583960282758c2791fc93abe2b186109d5b00bc0394eab85620c12754c1a102e11fee13d8fc30ff537e601480271bf13a960e5828f040d2c360218116926f24dc58681ab122d24de0d881a9126d3a8e0c18bed07890b4602d805d05a107be2d881ee9d3f0a4c1064c7781a631dc03a4e9b881610ba74cc10d08ad300630a8c010bca178c6184e97898a170274ac61309a22052740c5250d321acc74085389123184c2688890896309dc2584ab580b22ad2749c56d0fb13a3e2098357074d04a60cd8128874b13541d24e8d81a601d2745c2c105e9371e75281431b8d1d2e20d81b90e953a2615882cc909b057438547f18fe206ac4264e878886141423f4e8385620c8c1664e819b3e075c11082689c73183417341f783ee0f123fdc27b0ff50ce60ca83388d6f04fc35b4db18d3a36c26cfc5a11b3d1d7632a875c917716dc45d46ad8b421ab2561c5b3158500de066803698d7134c63545318c9a38e20e0c65103810aee15d853094ef016c809440180b6403a1ffc4010cee0ffa3a5c5570e96003a3a9c3bd006a01ca38bc1430ea60eec7b787170012000453b4e7f808a3e7a68ac6151a292b8e30b8ae28d3f1a7c27d851e9cfb130c2cb4e7b9f06044a73cc04300f5355e25382911aae0c540818172954317445504e7589fe1f7a739c0471f7139a604283da9ccf04dc1714e159c2238526b6c60f158d35466b68d509a0b13046824e65864e27c2480c32712012c4e10482dc955f2abc5894e619dfe084c6df4e5f8a5a387a6c5c63d1b15392670685e09c8b09bc13882a304750936112824c98d713d41f54c6798ce31ac6b14e41891a0be271dc38d080d38e63298a009c6b0e24220835e95ef16ac2d28af694eb38b453a4ae58c722b92719c085010e3dd270fc5ad1c3d38b632b8e2c9c630c9c18240b5815202d41564e2f85be35ec17c4e2d9c221e7a11bc289046d1e7e221879e9c47030c7114e25817e3f8a3ddce0d0f75388e05882ac9c43067c07e813a952b009454a4e1f802a00a464b4e1d854e09c270bce17132d386616f815105cd37ee20f83b2955f2b9c1918aae9887188462182ec957718ec708861094fb29f455d4c33864e29ca3afc5990ebd25e66fd8d9318663b624bbc977059625e270bc9ff044a29aa0e4c46308d6072270ac63d15c9384615b8e109ba701946e9447388e6119c3084e0d815e02c42ea4dfb9c1a37ea708c2b90055383e149820897ab01745ea4c7985f2057a55dcabb06562a1a56fcc791421207e40f8ade9c1b085c1088da09c1318f422382b90c21381609982dc95a72b4c24f4dfd864e0c0a487c323121d37ee77c8c331b6537e615f83629bbb014408b4a7d86520c9c53e4ddb82722b426ebc0f901f618426eac44506d52e0e4bd81f51705374e03182dc9ba30de46884dbd86520cfa6dac37b1b69) (q (ReplayFast.packedGroup 6 0x4bc17882f902a20b9c0ab82c1027a050412b801b0066186c6228c1b02ea03447b786c900e60ed42c6856d19ae0eec669412f8282026430e812f0dde307a097c12f00d204240ad806303ba19cc097813d0282095c00d8669199206ec0688d030a3e068c0518423083e342c67f829707761b0c75c412f8c3a02640a08d91054e1bac00d812f03ba144c33986690552340c28f81a10292003427c80a2829305140688eb90d9a1a0c21a83e5029107760a0801b0132186430e82a701a207746c886eb028a127c1da8d031d720a8c36690090d060d543a08d0686ab11b435b8c4c854700cc3b386c301a2186430e849f076a01cc3a081431a0e11b462641dd81a2006c0a08257199206ec09e85db1a06342c14b86c31d721d4c1da83bb03ba33f214bc281047a1c4486c41dd9c6633fa0a4c6e319fa340c1de83708283006c01982a70282077406a829700e61b0c80482a317e60d6c30c82f102920b045ec815102ea2f720a4c61905e20b041ad814917ba063409342a3852e050411e81dd01aa0fb46064297854e18644b441dd8c320a9c29d81410132187411e81dd023201445ff80c906a90776617818117fd05062d8801b0ce6186c30c861d047a0ed42ed858d0a9e05046a181dd197215b469983b91746349a0eec21311861c142fe81dc8283186430d83b50b1a176c00d80990c3a0a9c06a83bd07761da43688297027a0be41518cff1bba1bac238814118990a5e30c861b0b1a0a5c3b6856d19fe0be40ab818118551db630c8cab05f2055c0c08c168da308f436286d10fa51da62a7835b180e2fec09e856d17d2084c14b8fd311851d7e029839c85471864151435586aa303229dc13d05f2340a1adc61905f22fca1aac3f11a4d0a8e17c8cfc83bf18645d3412b86aa0f9c1b885990ed22b2c1ef401b81a2186c30c85b10256006c1da85db0b1a077c12f8c93193238cc78c41df876a016430d861d047a077c6498c9919420e541dd83e5192a11a42b6876d193a31fc1428be5005a06441ad41df876a08f41298e031a4e333c69783bb050234845cd856d0d9e32cc38881bd21b1006e09580990c36187415182a7047a006c64c8d27155a094c02981df17fe1ff43fb8c0c803704ac04c861d0a761d7c00d8bf703020fec613401b8c36014c0f5801b0c3a094c3fe839d07ca0264153823d03be0fec6068bd9006201cc366868310fe05ec5f0487f8e8210bc60184090342028a3afc61d19262f940c08c130da7014408c453b8256097c649804d054e14ec04c861d0da601cc018811918251b4e205861b0c3a1b34341842f07ca0f341ca412b854e00d4095825f19320ef4369853b8c3214ea377c049023104ae1538035013204ac5ff8be5077a077c369c0730d9a1a0c1b8c3e71d3504ae04c861b0c320a9c11e8371076a0ef42c685db1932350c2a7825319ae0a040954371806a18641b88c9910fe1b4c36380730a7704f45d34371806a18740ef80730d8a060436883fb10fe30ba0efc61d027a05145d586ea82ff1f94375412b86aa0fc43af40a38c3619d415485b1155224bc0418c5c8133186415380a30132055c17c40998146187404c813d0229026605180f501ee31bc30d85591916026401282a3189a17d42fd82e119f2081c6558213037205fa051c0250bea17ec30c82a3054e028c17c812b03be31341708cf9040e239c1638caa83bf186415380a305f21bac07e812f82f631ba095c099054e028c0a286ea81470a8c01280a30bf617e409581070bea0a9c30c809900d2056c17882e70412068433986690c3a147c2b68ad30546009405185fb025617d41538619013201a40ad82f105ce160c10440a3825e186c2ac80990032007c55480d1081204f401380130c3a028c64c8c130062077c1da80730d9a1a0c21783e5073a0f9c64941df8812186c30e839b19260ef43a986cd0d060f9c21740a381ca186c04c82a30032007c55480d1027a009c00980250c3a14ec0ef839b0812186c30c85db0b1a0dc405186c31d720a5c3a983bb196615b469040a38c32186c2c6854f0812402437788b9179a0ec42a785f70bea343416081230146066c0cc85c90fc634741dd8b9c9a3b18645124bcd8a9e34bc6608a790ada34ea45ccff72012084c45c88c31a390dc62a78c6118aa3c4c3a9856d0d8631047fb82131185077e04c8033081203940138013004a186c30e82a3047a0ed41e380730d861b143668ff70d0610bc1f2839d0bb6160c10481df07ce32ca0efc5fd0066016410981b903be2f3469083710a992f3600783e71a5d14ee04c803301ca0a8c00c801f1552034409e80270026009462d8f650d862f341e38d330b0608241ab853b19712f3620480590c36186430e839b1a4e176c2c68d430a9e29e4699841f0ada34fc65c819b050a2f327b2c099004e004c30d86190c3a3ae414b83b519720e6c2c6856d1a4e3d861dc8d328dd7186417c8c1e8133004c1548879013104b6248807c81332f2c15382a900263d7c7b1812d174a0b0430d8559175a04f407280270c32187404c83b5073616342ed818d02462f142a78bd30dd60edc7e78bc70ada2ec414281b90405026615382a91ec202627b1c61905e22ef27b0c0131ebe055c5de409981b2186c2ac8bad0552004c013861d0bb62f4c2088f610ed210bc1f2839d178a0fd404c8b989ec32f4c5cf823d2076) (ReplayFast.packedGroup 6 0x378c6f3803300e21b2c39481a51bd921e66a4814315fa21e401988ad1bc521e6005805902fe06240688b9320050eb605f8207015a21e20bfc0ad017e2e8c6ef83ad02fe2f7410380150a7714ec7fa4bdd9746237a1d6cba31bbe02b405f813d075a35247fa80150fca081a5d4c06b1bd10eb65d18ddf017e002c6fb8deb075a0b5c3b14ba397462ea46a4814302fd2e8e05680bf040e00540e18ba3027a3fd46a4800b075a37da5d1c0bf041a15b405f820d0ad237c405f8207002a02b40bf807d1d4a379c0c48df708360a041da8ba297532ea405685690ada37dc6f88a79179b04f45fa4a79858237cc06c8a791bd92ea605680bf041221e600a887882ff02fc6a48ba917be08346f1890702fe377a5d4cd4900b206242a785690ada37dc6f8841b02fe377c0d18ded1bea0a1c34380d10dbd2e4e1438dec88cf02fc05041a5834a2e4a1d6cde3042e2e4a005c0bf17b62f640a18ddf1bd6002c6f282d7041a081c2b584671f4d002e57e81431bbe11c46f880d1031201646f682872066413c8188ba90ff20eb4037800a9753155c5d3c4711be12e8e2008b9581b237ca0bfcd4901a237b40c480bf00b205fc16087631d4a08346f18de70ada15a46f88df70836243c3638eb9077637ca0bfcd4901a237b405f8bdb17b222b46f182171bd2176c6fb828714f237c42b6820902fe37d420e884494f30a1c20d8844915b352406880bf038622b45ef8df10a9e15a46fb841b14f22e546f74b9d8582081a5cdc54f200117261458bed041a241c6f145618ac217225c9c5db1bd12d3e6fb841101b6153c13984711bbe016c0cc8b0d1bca0a3c6f38be30d0217243438ace961b066402d82c720661ad4827800704052bf620d841d15af37c4567c4691be9049619e9083024a0b0416b833309de377c17d8de1028629dc0728170853b09d411f829c8dd737cc206840f0dd637c2563cfd521c52abe0e681cf17b62f640ee4aad827a050c09d8dde94fb103c7ad49c380fa37cc1e588851be125a603080e10189245e0c782790ded243e13f9032920f084c6f582d71bc9238e1b18b9291bf37ac16b8dde910b21fc4424783831a1e0a442c0d900be102c4618de91116221481988d9832206343c18df491870f4c5a78dea9173176c6fb488b84e609d413b827b1bce379475a8df690ff0edc6f78047076a1da63b48fb890c709dc206805f01b602c42118df5032240cc8188e8f076e37bc3b480aa8ffb37a410b80db04f62fc414e823f1bcd1abe35780b1079600a42b683b28fef035403a47ad88ea37940e180db0f5a40c4340841b00be0eac2a78bf11bce2f8c6f681991bbe082c3f2c2d71bd50eae1dd841b07551f4e676807c8f5f0a04431478388da377a3b6c2111bc637cc23ac7111a9211d46f5476982b237aa388c0db050a0854001c3bb00051c162068df28dd711ec6fa418b831637aa368c1511bd5198e07e8de1032a37b20c5c18b1bc2054471045fd8a7602022b0c6630f5d14ee0a68dea88f3155c1a9841b075911d60ac8f7c886b15942b0435b8786092a1aac69d15421782073c64f01cd0d4647182a38b56248a14bc5a90b4e270a12bc5a711bd0816703888a83ff2bf41938ace83bb11bc232861082ff11d423c8fa682eb0524487891682932364483414194fa2aba097ce11158d04b646d810d131503ce34e8ed481cf19443298ad681472ecc73b409987ce0fc46f9404181aa1e0c1b8403b8052073c70f839c8037006c04c861d054e00ec1608f6302820a9c30c803b05820bc460f80410fc901fe80b86b680830a9c01d82c100363d8c1548041025900ee00d82a7047a04bc032807f007638f45e58ba5027a03640c680f3173e0604073817517822e64372825704be40ec5da8bad037631a43fa8409081e2ea405181a1179d03ce2fa85fb00fe0a9c00d803b1ec638f40ab82e08077026430e8141025e03cc153814900fe19d42d8817f1d4a12e46268c8b183e09bc0db805b01ce05d401d87b30dca0f241e7854d19fe0d4c67e417f854e052403f85f50bf60b82096c12d1ebd03ce02280f280ff006c15482a700fe0772079c61b01e504be00d82a7025e2ec40a48caa825f04bc0bf82a70036077671e81331ec505fe09782a9054e01fe03f814f029212ec0bf41498c320772097c12f00361864153814905f207fc5cc818102ae2e7a0ffc2a70c3204bc0a481dd82b20be20a4c01b013217d42fd861d054e0b8c7b18bf30302307c0a0c155161904be097801b0bea17ec15382e302823d8a097c14904ae176c097801b0c320a9c17c820503fe0772102c13d174a2f2c06c8411108907fe02081fe83bb04f4097861b0bee17d430c85790b1a055c1e98ba517962e7c0c680d90822039c53b41498bb6006c5e9814187a61eca097c27d050a337200dc149025e186415382f902a204f40a0801b0066016406881dd18a2063c13f85db18b6318420890330d8e01cc3a983b5077631547198c5683bb034400d814903760a9c30c812f05f2055c11e818d03ba308c13f80590bb630bc61b8411216e40ec86c41dd831a034400d8149037617ec2fa82a70c3204bc17882f902a20b9c03282c1027a0504041803300b2026430d80e702ea1b947b7854d0d920d4403983b50b1a176c102856d005601340ee8d171a8634cc20d8c6883bb1d4c1dd8d20829317ec2fa82a70c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1640058deb024a10240cb82c300e6070411f42c3881200d411fcdef1d2621fa0cbc33d0d86065c39d82fb066507061dc841515ad065e00c800b0d861cec27781711bc105360a188de824737ac080c2c105ae0b4c6ef81231bd903fe1498569105902861b0835a803f15b45578208803308fc6f88413172a00646f280ff1bbe02840728ded033243ba00cc0190202378408281030d5d006600c828b1bd2035c07f8ddf1bda06640cb40198202378408280270026006400f802517b62f6410382090ac62aea080cded029a04046f4414d829a37dc07f8ddf047e37c4050801f00160a345ca81c112d235246f98143081a2e2a0e0c0ff1bbe064c11f8df100b6028420486e11be61d5c1ab85c9074d040606b81011bca03fc6ef8739047e21fa0a6cb9501fe377c0808de5058608fc17f8df0820300940e0810101ae047c6f4410182ba07040808025029a0b22080c23f1be203fc012841b1bee0a4c080820e83832e542a78569038208fc6f88df705ff106c164c0ff1bbe064c07280a10d69070611f8df11bee106c07f8ddf0326016c05081c11bd2035c3708757195108fe11f80ff1bbe0b242b6802705fe0f1c1d942ff847e0b0407f8ddf004a030c10782c99bca0b0e1638dec847f37cc56780d901fe377c05080e50336103c35a41c1851600945ce41978142039401286b5029b0b04105410185722b5207fc0a101ca03f46f081c10cc60b0c6fb828d05220a4c6f48ded1bce379406b82ff00ba03fc6f8847b1bea065c20a8fe881ff07041618df7052637941488de7037a028400980af051a37a4164805d01fa37846f682ff01ae03fc18c8663020203940128bdb17b208fc0a6816b0de61bc438c85bd0fea106411e8df503d211f43d4414d83820b0c6fb82931bca0a346f480a100ba035c331814d0e0a42da0a6c1c1058637dc14680ff01fa0a4418c8de11bda379c17f8013015e37a41498de5059208fc6f581bd014205346a48025207619143fa822f047a07a429a854b1bde0d5c1eb83b9006a0dfa0a6c14d1fe90b2610a853b1a910b0e0e082c31bd20a2c6f2805d0cc602841648783172a42da164c0fd1bc207041618de91bda0a246f382ff051637940de80a11f8d0b0e1618de51bd603fc080802505ae1abc10542c3838202bc00982c3042a1db46a4864b1be10b0e33180a108da37d420e805d01ae420c394873f1bd907066f680fd1bc203fc07280250dda21f437881c1084621e20e0c6ed020203fc5ed8bd9086a1bb445a8b9501fa378405081950aee379402e80ff02021bac841871910fa438437880e5004a2f6c5eb8bd90bfa17546f3867f0d2206f417f83390fea1844251816b05920b0c29085a5038122d607e8de101fe21f437880e5004a21e66fa819705fe21e2456c4151be921fe3828df090fb2e5407e8de1032a15dc6f2805d01421bac2de46ed972a1bb243cc5fd1bcd1bb66fb80fd1bc206542bb8de500ba03fc05080250bfa379c0de82ff0dda2c423c1c0ff01fa107420d8df51f0237c2376c0a1150917f611d88c9046915de3f285fc8ae315c42bb86108d5f2f645ed86391d5d17f60128206814302845c98df68b930eec43f8d48814304d41398025014115ce4648239063111e60c88a7c824706640a18123158e119e06c8bdb17b201cc1dd8df103060772091c19900b6036400280010066048c6f186ed202e2fb43ab854f0e1e37c42ba8df7060310441439032834b0854746400f9bca06e46f8800f0e1a413c7e7875708360a1402e84791bde011c0d28df51be603643c19082834b064481980c700f902e605c8129833a37b205cc3bb01b2106c02f82810b7a1bdc3708f6f0d861d5c05c81a50aae37945f686b91bc60b0401980750b92377c4808128834b0a0420d805f01b20c0205cc05f01b21b843ab8b9a81672fc41048de7036e01ee14090d88017119c0d28d4901720ed46f980d9016637c40058de503120304056840f0ae604f45dd807b1bc6005c1d9854f007a2ea22b9c1a51a9202e41da80ad0ae617f46ef45739be6103c06c800b1bca37b414182c71089069605c8df301b202cc6f8800b1bca03041de8def0fb211a42a7856708e237d46fb8ddf082a0a140d240b99be602e420784679bea02cc1d6c4691be102e66f68df301b202e40058de500ba062414183ad1bbe068c53e8df4875b002c6f28df305b703641418b0c834b2c346f640b98a9e02cc6f88df30016379402e81890182069405c83b306c22ecc2ad41a5801604d66f282831bd902e605983c71be102ce0058de50166377c6f68283031237cc06c81a31bea017405c8d49077629f205cc0b31bbe04d40a780b882ff0edc3d841359be602cc6ef81890016379402e80d91bda0a0c0d18df5076a29f205cc0ad010102ce6f9840d01b21c5c6a480ad07a622d46f5407188e2377a005c1a5001635243f283ac8017069405f8bdb17b201c40058df71bd60b5c106857310f901c605981a501a201640d18df51bda05fc0c480710d8e02e47528de7121e103c6f940b98fca0692059c1a5017e02e40598bdb17b200cc01a8de31bde070c10482070c760b6c09a88e2834b06940568bcd075a119c6fb8ddf0d5e29e46f846af817e1abc2b6820888cf119c0568015138606960d28dde847f379c6f18de904ce08fc49f41a59a9205fc068814310f237dc23381c30396) (ReplayFast.packedGroup 6 0xc05782068017007c0028ddf1bda06640cb8d4900b2000c063801900162ab48014067858e07f2031c003015e065c6a48215040e379200fc01f1bca37cc0cb800301c6065c0918d4880031bdc8198a770d86413c00080070ea601cc1018def0776153c3ec8df0803f000c0028ddf03e237b40638019001618f439c82e71bc20ad40b84005800a3794375801f0006031c0cb8d4900b2200c6f6402d8a2a13c200fc7671be6065c6a4847108da37c46fa83bb0e81003e0718002800b006400586d10fca04ea001c003000a37c40168005174d000e6f9800f0006007c6f28277032e352410a80d700c637bc01a83bd1569018e00780051be2000c00f8de504ee065c6a480d700b20d8481980631bce021c6f980051be2019c001800b00f6022c1d980c51bda0a445a7408b8006007c6f2827701ae065c6a48059001e00146f882151eae08f406180631bce2f6c5ec846508de3b6a031cdf3001e00146f88003003e379413b81971a92085406b8059037a2e3c5f190330a9e1c6434086c700c637bc1b0807b116237dc2cc87fb045e171c1938dec80f7065c6a48003003e379410a8df30d8e018c6f78005078237c2031c035077a1fda016c4691bbe066c6fa400f915a0eb4002cdf30742000c00f8de504ee065c6a4821501ae002c388800f077610346fb80051bce021c14880c500c6377c01181991bd900160028dec804701643ca4005803e37940de840d032e35241dd800304ee085406b80590f2a10340cb8d490776000c00f8de504ee085401181fd0e1a3fdc36181a5000a1f82011c1990171007e00180d7032e352400f827305260a3c6fb8de71be610440168df10776008c6f187ad00f6153c2cc85c480f7065c6a4800301ae007c1478de71bda37cc0168df10776008c6f181250a2d00b66f9801f051e379c1498df70186000c06b81971a923a4c0598dee804700cc10b80750d961ca414e401f9be6000c0cb8d49003e37c4011854f0ad237dc13d807b005a085c6f18deb0ec60b5c6f68ddf03320cb2016c0d7032e3524038802d000a00d4019870f1bde378c3aa854b03861ca487381e880f7065c6a486c31fde0eaa011c01f1be2000c14a81971a92002c5ef8de30066085c03886cb0e521ff4104814d1059000e6f48003004608fc6f240239be6102c6f4802300f6379c13e8df301b2065c6a4805911b240cc8278499058237ac00c800b1bda0b1c6ef8151027501ee0cb8d4900f6084c6f18df301b237a4001806700b2002c49783bf083e10846f78df51bee37b41de8285031e29f203dcdf301b237a400180670046002c045892f00f6102420f84211bc637d46fb81b9050a04a439e408b9be603646f4800300ce008c0cb8d4900b2002c6f3827d1672413c7e780bd01160314204841f210604a46fa408b9bce022c41140bd81b2065c6a48059051a37dc6f688d90601022e2b38df70b32209203dcdf31bd2065c6a483bf1bde010601a83bd0081000e03d8df10046065c6a4800b1be603641dd840d211a40c43b5808b1bce021c8898de50bb610bc6fb8bb3050a000c1df82131bc502e6160818b1bbd022e6f881971a9237cc1dd807b0016022c6f2828b105a03fc88985831d7637da045c023032e352413e80bc80f737c4011840900f619dc33d80b90bb637dc6f9808b1bca3b8c2c1857b032e35241dd80d9211a40c43b58371085e37bc1f2845d0729022e11e8409032e352414280030426378c1298de7037a022a001c1971a92036400140b98046176c6fb81971a9237cc1dd80d90812016400c800b0256379405c8de31bd637b4080818f1d4a2ab46f38eb90d8e243a095c1971a920a1405ecded031e0cb205cc6bb17d901ee5ed8bd90172388c2ee807a8173177411e802308122f6c5ec85db1bee177c33e825504ba379c6f181bb011716643d7407b868637aa038c3bb0fed008e6f980230bb637dc0458de50aae37c420b8067050a065c6a480590032002c06c8071051224bc156841f04a637d46f18213037200cc0c890332006413c0fe82c1155901c606c80230bb637dc0458de50aae37c42a783c7082e0a140cb8d491bce06f40598def06c21f646fd8e231bea08f403d871910ea01c2059c417077a04aa011c08b1bca153c2ed82a5054e37dc6f982850aae37c41e380d900162bf419d81971a920164011841f1bea37b4343819d0b7a1b848708693066a240c17d82371bcd008e03380c500460eca045cdf30a9e2fc46f3800b0bb637dc140828b105a08fc6f881971a922fb46f18033041206dc20480590032036405c8df50bba0d5c2cc80bd1c4608f477180b3063a1c5438d903b02e2154404590b71bc2059c1ae40bd832e35245f68de300660a2c10481b70d722fc402c8bdb17b221444ae89071bbe37ac05e82d907d2378211fc28b003d07067d38208832f065c6fb81c11be20f2c12580170ed1065e0cb8df1038322146f94197959e37cc06c8411032e377c02d88c31bd2222c0c68deb0796145461a8df31766056473941979be622145d3400f9be237940e08de3032e37dc3888d4907a6003a0e0c27700be036420484751bee108c6fa83570b9206447f6419784ee108c6fa85c901b210244318d490066064455a414d9bee108c6fa85c906ae017c06c84090396379c13a81291fd904966f581251bd204046f9412584fe053446c80d10582)) (q (ReplayFast.packedGroup 6 0x186c03c86a9035e15ec53286270b0e16245358a230c821f143b8832f0852178451982a5060208247518183056e0db41c68a4105961e7c526432f875a29b42328a5f035e161c535818514ae0fa43098815043a346c2718457149a0a446514301875a29b42328a5f035e15ec53286270b0e29ac32087c50ee20fa430988150c36215c42c82a719460c041b6854307220e341c38a41059638b45264301830a295c1d68a6d07d2119452f858714d6184c40a82a719460a940d7857b14ca189c32087c50ef616b403c88c110a227f418084d709ba2934520816516bd0c062d6861b0686101c49d8019078906be2328a5f0af6119452f8a6519be25744f483ad14da18a41f486130d7e190440a89fd0f8a1f0c3e68f470db227a42328a5f0c3616b4400818514ae0eb453681af09c6293426b887b194506be3b8846514be186c2d688010c260eb4536818514ae20141f48855085e223428c855f06620cbc4ca8ca3035e10442c490b70602135c6a58a2315962934520836f05950eb62a485b910b2215c2328a5f040e337c4ae818514ae0eb4155846514be15ec53286a9030a295c7d187cb0d621f143bd8635014e0ba44f489bf0bde11841a584e10a0a0c6c52689fd02ca1c0a232c41b14d60fa4232846708ea265468a87c51f4629942e587c119b111d623286351dda215c42c84750a1e3e44354831f069511d65a8846488cf18d41568d7088cb106c53583e9100a29b431086410f8a34541174457830a295c0d5834f05d223ea21ac5cb0f8110be3f18a6c884f14243ef421d89c20872210cbf10621107e23682e6845f22344ca421d94da08bc10e8a6b0837061452b8493075b06ac47d421d843a288c2c48a5f052a25745328a6d01e23e8c2dc87c50f221af443d8994852b257431f8a6514da284417687e30f8a2e5c19387910c7a27f435e82b5132a0c741888bf11af60be43a3421d94ca061452b8a6d1f4603c43e685b90db20974519841b1482131c68d8c630b5e29940c28a5714da3e8c3e5909b0f8a1dc41da863f04b60a544ae858d0c3606ac47d841f13d21afc0fa89fd043a20041de84d70759107e39882e9014b0294702441b830a295c5368a651f461f3436c825d146616bc3f180f10b720ed431f861d09ba106c508880104b627f42c6832b071a3a8c4f4807908da0d0c16e441b830a295c0d98417890e23ea1f4c1850996295a117c18514ae21542a785830b02288c53584cb0fc603c41438d1b045e218476243df84663dd21e5c4db04590efe26281651b0d0dbe1b783de86ff16dc55243678c3631f20c2c367030a122c5354185877e28cc266848914460dd424688fb030a0dfc3198a650c4619043e287711d310dfe1e5837f14d50f2e1df8a3309a220142448a230b0e160452f8a650783185429185a71eda187a1dfc18519f504ae30e812a875b0b2c526437f86ce06141bf83ad19f628ca1d6c37506f6288c1d5c58914bd0dfe2678a6d0c4219043e2877108ae043424688fa86bb288c1ba8a6b0c26201425b418589f213f44ae848b14d61a9c1bf83ab06ba1f3c37487c50df21e442f0829510ae21647c88aa91422265419f84fb100a29b45cb90a513fa0eb42bd8a5f1a2a061412743ad856a19644ae8a650d7a297c30d81a911f635ec55f857305161e4c16c43ab8b72122c53584e109f60e8e0788a6c8743328c41b438f81263daa1bfc4fb14da16b452f85af14661224511848b14d6120441e8a4086cf1204520435d85da13ec53641ed9a4607b21adc395073601347b54347915636fa19ccea70286372209dc2e502750cd629385bb0ab9094604684d10e3e0942199c6150c2e2ca2196c27104ce0c7476143018b563c820f4c45f03d10bfe0288f5485933d2c1b342c780a2117c73d42c39d22050c6d042ad8a0a223a14ec65305624192148c4d712d90a3e206842e851b16ec297428983ce07ac2d890bc84e70f3c1ca425d8992351a12ac40d0e2d08fe2d08dd0846f186c45d8e2c845f109c2728d1a840f03cc55042038ad23a7a0fecfa10fce1cd43bd8dad060907ce0b8817703420f620f4c05117a20e6a0e6c32306562bc20ddc3e707de1d42038c071081a32120dcc5970bd614da0dbc31f0b623b320cbc3a31831062e31a8da882eb15e42dc80f082cf36cc78e83bd1e3505360228fb88293194c41b41358b5e1a9c7a7412b8d4e2dda07ecb6310a203f45f882e682530e3c16241258bd63d4a091c66d080d02f6091875b017a048e3108a50817b172c05e41018b6e03fe138867b080502f631187d116e902e601381f2816719ac33c8346814b0a94104408b887e18841af836d176d01ee71682f080cf16d41e24063844a3b1a00fc66d0cd60ff200cc60d0bfe0b7a007c40f033a1bda005c0f702e5001e0a4817506520cac484400580861f72001c0d90fad00060008135000202940cb8d491bda09e46f48df30246002a000c197001e000457e88b8800300146ef8003018e02c40cb8d4900b237b40cc8df30286001c6f282c70001001e0038de9003e37b4005c1971a921d146f18033000600146ef81431be60664063805909723a940e68de7121e1b1c2334007803e065c6a48007042e08540318de303863792003c003018e065c6a48059000a377c6f681992066413c80b800b1bca0b1c033800710d1002e00f81971a92002c0198de30386) (ReplayFast.packedGroup 6 0x142621581650ede1b5c39987cd156e0c1227ac4810916001c18f84f50cde2854283c6350f9113d618f8a09140e284c475810d20f913ce47f8ccb11e1001e33d800709ea25b2272c8fd021a290a179ca5b024306c450a4007800e13cc27081210a0e3634265831f063a0bcc3f484e48a0f0c7c1798a1505e61582281c31f196d0f5639985e91c61048618f8121196d0ce62658d4e85e719bc2774295892623d2133c61706ea10a4571818107a909861308cd1141509860d58237836223aa090c31d024105d630682e0824319ec31784430cea199c2c3858112da141c60c8c6d1f2605c2006c4cf15f5001e003858b09e6138418e82f30672128c18f800d0a3101ee2c8822a801b001c2c180070aee13cc27082f306720c7c00685a1052900362c484e10cde19e400685b90bc209841e683fe801b03c45314007801a08dc00384931019001e33d831d00f613cc26385070a0613d4179863d000e110c734849f02422aa4090867b063a3aa473486790c920b841338e1081f722cc739840680f7003411b867b063a131c179863d000e128c51a84930b02045432482e1056e01ec0408c67124e1684491407b815e2c4a006c00d046e019631f858c801b08dc33d831d098e13cc27082f3067218f4251831f0cde0194006860d0ac60b9a032ca0500ca142407d85a116d901964fc85a115910036279846909c20bcc31e867b0cde19e400680f102ea16e4032852f0bc1003633d831d1d52001c31f84f309ea127c26385070a060bcc19c84431cd219d43338679144e003403d8abb1552099e2de809504ce014c203407b8cf60c7475482f30cea0eac27984690a0e140c2218e69063e056416988c50b9e176c03d80c5012a038a11bc4f308d219ec18e84f509c20bcc19c863d0946110c734831f0cce161c29d85750ae215dc2e28c250a520b4c11b8175113d17162e28a1515be03c22e2c5610fc603c419381b1103d15de18f84f309ea32da2bac443063a19ec01381f28ae3138428c453b89e619ec18e84c70a0e0bcc31e82e118da306228cca0513e628dc2848a3489e7110c33d83d8894319d4333857105cd07fe0ff8b72867318f43378a9a85e719bc277853b063e0c74003833909e627b419382f30362278a179c9e10916123408a82f30942239a279c53b063e0c7419c84f30a3206a40d888ff091a296a2b0c1b114b513ce29d84f30926123465844f38a760c7c18e800706720c8c08a8561091623f42798a428ac314ec66881b10a770c7c29d8a130926122c2afc8eb0356282a29dc31f13b6285418e83390a3318a4195867b0fc6190427087c507d61cd442644f385e612860868e6a867327bc19c8347836227da19cc48d035223a207dc4ef16cd001e2428007063a157c6e9867b0a323aa42218e6901f604a4263812e81f715dc2af867b063a120c003848701f61c742e2879b0a9e128426384690a76371c16e83470aea0ce434384f3083a0a1c2b045c58a32001c18e855f1ba619ec7548867088639a42638ad10a0e2aa42de8267012a04ba2dec82905b915de24180fb0b19157e243831f05f114ee2a888f6800f0c7c1788006868f04f426383470f3614ea003c0070a3115462d08182800f19e433d831f063a19bc277848308863b741ec83db090e11a44b3855118ce001c74e8f2b1b7e104c06887171e59154645982628a7739ac09f8e9c8a5f110c73485030a0e2aa228cc31f0946120469e40fb890e03ea13fc28304fe3bd207dc31f094603ec1c6867b063a1214241849907120e4c2218e690cea131c22f845709c2146451b8a350fc62814193832910e629d228cc4e1071a0e4c2948fb90a32249c4958929124a16ec0784519863e0be463340fb888619ec1af84870a3217fc23580fa8a3319ec241831d090a110c1af8481090e131c734852f12da140c28385188a5f19d433388951d6d146618f860d0a5a14a42a2851905f20b8228cc31f05e632ec3cd820b155225e446b450d845e2c240d4893281f7225407d81108a130c9c3f144f1878e11fa277c505153d13964fb8a0b1126296a263c46d12ce0faa25bc6390c5e1632251c5a30305126628284568403180c2fd86090c1e080223ec50d175d07ce0f983da88f7040c0bb44759ace3e52233c4c111010cd6313833481fb0ae407e4465898e3422126c5a5049906de35481b682ff10340bf40bd8a2602f2230c0e10fa500160aa8004870b13741c240c981923ab20f7c2a703dd0ea62d883a888af1354559442f8c6a3bb2030c0611cfd02ee1db80ba882f16c472243e9898e2ff215dc5ad192d072e0e582ba875b135c1fe43ab8cae1e7a1d4c31f1c390e8e2d086fc86df0c6c6ac435d89822d7a198c613149d0cbe0ce86870dbd0c061d48f32845f06ac0d88912843b13241bd8ada8377184c0dd8d04830b131c62f88368307060c5088185118d06be3158e888307119452f8cdf08ca297c2c4822f035e29341d6821d0c7e060c511818514ae135c26a8a33148210a41ae4183875a29b418089e90c52060c2dc846514be16b430d86a9101e0fac4fe815d10310c060c28a57075a119452f8587060228cc1978a230852115c4ca835d0356105c520432f88ca0eaa180c46514be161c5358301149a06be0c28a57075a29b427181ae86030eb410e8290835f060c2dc83ad0745060e0c28a57075a29b42328a5f0b5a))) (q (q (ReplayFast.packedGroup 6 0x209c3168619111a18061b7841b8342141420d44f7848e163225ac4a70c06142220dc79302e60af425a433389ee1802156c2ad14310bae06f809c855b280c32582eb055a0ccc50f86d70b42106a36bc4cf0cc6165c3b98a1b0856124c0dd464b85d6192c50b8a1b0c130f5c0c1453b8c1214ea224c6090891112e304844a84cb182413242078c12081a097c609025d0d5630483548da3182479746bf8c122aea35dc6091ad51ad63048ab88d5f18246b946338c122a822f3c6091c2115fe3048d6486b318241ac43f38c122aa21dfc6091f21031630480c48057182401542eb944a1f441998a1f099e15443318597210a3e8c0d88247167506ee08688ec80af06ec32581bb00ae0ab626b821d8a0a25b202bc9f103760ccc02b8b29043a08b631a82ac843b2c542d38b2f15d2134461c87c5043a06c4593421d89ee1aba02bc1bb099e08b450f85050c66198c199821d0b2e421402b83330cee34445a440579f462c7402b8b3a845b06ec27b84d312d908762d385a1163d015e266837b043a17942f3879700ad06ee50c89f1077e06ec1758333045a287a175c2eb0f82176c053422d8b02286c24583f3129e10e4331822d14410fce54681ab092624120ddc3bf037628740d583f2845b148c158862b03ea1df4663857e83770efc3168619037616bc26d822d1cea0c84413838f8c121cbc2d7869d0a022aa42f0838f15410efe1df8a188d5f3e8c3198b2a8d273b0c25344c38b5216844d943bf93e20ccc50f81830b42286c21c8663144a3b041df87c509c23e8c3198a20837706ec50b424d8d7a076c14c824d0f3106ee50c81bb0666287c26186af1669130e1bd85a7099a0f5c3498581168906ee19981bb162a2c5c21c8b1b157a198c2c6863309c22c7c2d083be83770ccc0dd8b33164a36bc2668d11166906ee35a81bb07ae2cb20ddc6bb0b4e0f5c31984e10986198c5a481bb1b762cf235dc33306f6169c26183d70cc63bec5a246b587ae2d02357c37b099a3442349c6631df51a4631188368d030e4c42f835e8cef2cbc6da8b428cc7193c0c14601911e180426983d88c971414413463986a60df2314c3530e95187e2d7852e8c2f134c1cf4609905e124424487f08bfb08445d845ef828604fc5cf45dd9cb635841098e508bab135456c43a7881a0e9a2e7cbb7030517263288e7c843b169c10e45c78562278a2e2cbf10e8d081e103818a8b2b16543c545bd82fa05ec0004595830205ec6ff424d8dba09322c9c08d000115de18c8faa8897362c70a444988961124015457587f61b4c1e245718c9a194c573422b837a09f4115431982e60c6229dc0870f0912c61dd84b08a5f18743da450986360c42281cf431e921a2a256c9610943076c4cc445b8c9a0f02122c245000111563ed8e24880b09d481940e9880603a41fe43258a46187a159c63709ee116a14ac1210981001e00382b3063e0a542028493064910160d88295941606a414a410582ee3f2c5d08105004e03041d9847e87e7124c47643ef8c2a3442003c2b3000e140a1a3c67b0cf2100a192c1ab11d508be31a836108fa0eca0c3c0370e4a40d2084cc331589001e159831d063e001c4fb80f7836227ba003c2b3000e04241a38a4707de28ec07b876f085503de33d831d000e0acc084831f045e0d1c50583ef01ee291c51d843902ca35343098779095a138419287c50dea30e40c3808907e6101451643259f460bb452a863314b503de5238a3b087205946a6836d08aa1dbc3bb86d70ef21b6c3e684ad030e105404480f7094205dc0b28e43035a04f40a88f430a120c945fc44a18026009c24886410736188c43240f7835a059409e86d301ea03dc0ab8f430a123a14192c32510890d1e003831f068e06c45044347863e0424337816503620d1c1f78a0708561ef46be43ef890e08ba1a3c1b109c2138c54f8a14845f0acc18f822f046f08dc47a422f85660c7c0d581a9141505a63118a4a824305dc0828027094104261598109000e0c7c0b48121147606c45034169941206c452341218566001c6a683470ca619ec33c81211a9e191c3e2877105960db41f783fd145904861a38165063e05a432387c50ef60d74090416982d218f433786470f8a1dec6b78d7c82d308bc18f82b30a5d0426333867b063e0c7400382b3021208bc0b4853a894318f423d8fcb174203040d08ddb09420eca29dc43d0cf60d7c1b68d4d0306232c3098d1082d3120c417843d06be38d43f683930a5e211c0b4452f93c614660d889da82d310f470887eb184a2ae42608fcb018206841d98dda819f033c0b44347863a0c7c1a3422f863e0c74117834793de0acc1a3429d8a4e26fa117c2b3000e0c7c28c822f160228240b28439053907f627181fc853b0ac432986250c2620dc32087c50e6a0a741848593030508be18f82b30a32001c2978aff090e08bc584452f9602194c31288370c821f1439a82b102f6165418445198646146439a817b1d5514663e28f428a0f161c52444f582ca293a279ccf5148913ae240811489d330b40c144c18c1a2b720fec165098a07f2159c48d05650c1e7c186d282d30fb420581688567141c27a848b0902001c18e823d035223cc47888e911fa1304193816503fa13ac2748621064e1fbc33f84f30c821c240d687c50e6a38c418382b30502164482a450789ea19bc28381a911fd) (ReplayFast.packedGroup 6 0x1da630d8659000e04d42d786250c821f2c358857b0d3a10bc079895714aa213c29383f3198626fa3b1c1b100191d5600385af0eaa09be043808304dd1d5600385af0c6a10bc0798db107e63bf406247538f66368239ec73d1e811d46095848d0256114c2d088ca88a7121c37e84528e7b1644345400d8256123439e812b090e18942bd800d0c821f2c3588a0f053a2532006c00d0c9e18942c788368e7b04ac246873d001a193c3128809106d1d3e29385bb137d1cc6095848d0e611d1e2d8881a8e8b123409547318c4a1cc4327873d192220dc2d18d388e7b121c095473195e6193c31288370b4628120fbc67b0cf207da30bc8970b850e3e26d861b0e5e0e3c4b08a010af63a0c53446078b4622422afc7b3117a09c21c7c38f19f51536327874488cf193c3098c5888a7189465f43ad8b1223da095c12b030509862d98387075904ae09588e7035204ac4ed41d9835626aa095c1d90c4a19043e2864f0c2604ac13081a911b616947a28ec111de3e1c47842618256098431286410f8a193c4c285a509023b04503412b84c21a9c2d6861b0c4a19043e1872b0f8a18fc17b86130256114c0d48f4511de136c55288e90af63a0c39e445383522352095c6a70c4a19043e2877111d604ac08a8a07021a119c0038c210c2e2822095c5ad000e04aa21dc6b91d3e17820c5c5db03150fae10a83ea82571364095843b0c0d0dce2d880af0552080413441d983b20dcc0d488f688771e9c0af437383b2189432087c50c9e16843988ec10e8d076631286410f8a1dc43c8863f05ee283429e86ad007e157c08a894d11d6210450381d9021a1cb4267837308a6280c21d83c70a9a39c4737874f074d157e240855e8e9725340ed89848c0f04ac303815f06be12543cd47498d3a354a3a3c1a911e11cc632785a1107e120439847458b4a3c8239eca0f035223e239dc931106a2c1a2b7c2e9014d11f623e856e8dd716bc37547398d4e1782092c5e3024900b6207802c8077070c01d425581a2095223ec63508f9110626b8ea8870b11041c246bb8c9e2a720dcc6150371196e05f8d5680e30eec03841258cb6049206bc0d7122d000e0c88002805b0644016403b802a00ea042c0850d750fa62d083e88da33d4436846af9ace1aba398c4cb19a11cbe3538d528e4b1314515471f8a62353a38ec4cb1335097e335866f04d1026e12f809a8e0b1344382471b898a2d2a255c4cf18f50fae13b8c7687b7143c255416d82da0f6c1f5860f1da50f6e0b683da8ae70c7c2d8857303dd1c667008e3e8e2f194c32789648e2b18944f34711899e13445aa441d89a2132c4b8432f883a0cba387c70f133a16844cf470f8b4a16a4553470b8b4a2e12383c707135e168c4d947078b4a16ac58f452f8b6e14ba382c4c516b10f2e30d85b307951c0e2b982688c3f2fc430f41139bae044a37ec4cf099628ea37cc5d31b4d1a1641b8d8d1ae9187e104828b04d115ce640826c8a07179c3f544ed85160b62269cf8d1c110cfe15a833e8987134c33e433f884235ea0e0cd6d03810c8e21f84d5032d0b464b38344859f001c13742cd89ae098c1ec80910891094600d8e248487338c0c141ed887e07b2115c1c510a107f62d5825083db187432b81ec83f319347d741cd8c9a193c5c241bd81ea0b8a0d6c5e70c2105863458a7b1b79052626784d1162901ee51286130cc601ec4ee80eb029205844f88a1f035a06dc37684c302521f520d6ca1b06561aa4309866302ca07f419185a70b4216a458c908b13620c7c30f41618902052607589dd0c4a0bb43e287c30e6a1cac4f8832b05621ffc3848889059a1c2c7638161035a06f40a484cf09962c9a0a4c19b0c4a198c0a48d150b4208ac38a9017208604f424f41bd8e6a3b1c3318b291d8216445a041ad85da1f1439a8ec70e1605940ae82b10f861cac312832b059a1ffc384841d1112066c2708513143e06b426983ea835b189433181cd029234542d0822b09da1a1438d410986ba05ec215407b80f6120450181b1143903ae02b8a2680f7015c08485730c4a03ac32087c50f861cd439581f9027a090c38482cf05621c2c7638c4305a20b340c981bd04fa06b428186250c821f14331800d0292345403d908704d50b3e55881b11581090e57881b1167d07e624f80eb8ae6015c24680ea835b0bb43e786e90fc61c2420e87c50cc62ca45768ec1067e164412181ad20a903ae31281090df20bb43f187090f8a1f0c3e7841d0e6a1cac37486fd05621c2c76382cf059a03ac13e8703214a06a40fc470382ba05946358aea8dfb2ac40d4890a8df32bc40d489208ae7015c0848a93151e29cc53f8a8b0c421f8c26784e1029206c42d3857315191bd62d08e808de708840f7457399f62a22281c2b11e861ffc28188890f8a1f3c20e87350dd23b1c71890a504ea15ca376c32b1e8e1ccc38384e10dda3aaa378c4e319191bb60ae83a48ae7035c3a4432382ca13143ea87330e15073626784c5164904260848a7f02120734558410982120c8c6198a9283470ad40d181a10ae60b9a27bcba105cd015e02b848509ed1bae15585e08dc31b842438056871f13fc1c746e191da06a450146df844a367a36dc78f0d2e367a36bc4c509a22c5a094c4cb1439041e083812900550ab6156864b87da0f9c71342ad9c560fc47984057855a015c18d84f70f0e)) (q (ReplayFast.packedGroup 6 0x397c00385b506e7187c6bd833f0c1a0dcc20b86e300cd0d2630d8067009a112a1a0c3730dc50c1e2518a0485b30b6445b8ca305cb184c32384ab05290b666518c9110190a566b88d4e8403162424f412f9052080417241218b12028a053c3930712140a051c57b014e0a9c053880b0752028a052cca30e3d028e18380a71016028c35485ad068202941558081054a0bac30d82d906920e4c1c486670cf60b1c0978121052a140c01087dd04121652097c897098e04ba1a0c6a90b5a186c1a08ecd170201e433e84bd074218843f74307890e028a052c31b10a22d8c766823917420b72051c0a7054e202c05380a5014616b472f82a5078a082400c42d9869219e41e28ea30031028e31f880b05d2127c16c80a510161da42ff80a70c0a186c30584ed0c1a0b9c4b3852b0a5a0ba408a834105d616b415587f5010211c409b80a2814b18fc18380a5093d0ea62ed87c0814b0ea46bb80a7014a202a1d4c307101618fc2284307860e35dc053880b054a08241d4867b05ba1176236891087531aac1a443079f0635dc183836d05b2029c40582e9068239cc175861b0b5a1fd4152817701ce08243c287d110290b66053880b10a2356c6bb8718814f15ec05341f786461752053c88d014e202c1d485ad08f6130437486550df218dc352845d0cf607dc073880b0c3610f416c846d05ce18343b486810712179c2e187d288bb1a9431b86f90caa186c354843d05b211742368e390ed11ba623d84c10a62328c6948d4e83ef19ec333861b064610fc0f981f70a86382222ec45d00f20e7a260c6a9187511ee24083a98c7e202c1d484c1093e397c2d6847b1c09130631f83a910161146174849e875316b41d486ab1016186c1e2860d0a5a1144260831f04d23b0c2f044c190160ea41e2860d0bfe1304170813707520f142ff880b0c1a130417081330e99028e02a802b01461ba2260c8b70752186c40583c50c1a114417481150e9a17fc2608fcb09fa04123a6c8b70752186c40583c50c1a114435587d1022a0f14295852d0f6a1ea40408055005622843ca8d8d1075114618d87e9063610843a643a98b5a1f443d486e30752150c3e885ad116e2e046bb836d08a21e142468e7314d2188c32087c50ee225dc4bc847b9c1e096a228c80b0fa216b435587b50c3622dc5c083070c7a0db41748e7300f2114416982b508f61e1440aca690c4619043e28771102911465c08611086e1e143888a690c4619043e2877108a2291240ac59512ed1e1631082ed0f8a1dc43c2474d856a2d8c5d0874c90231234477480b901600344468ca29017202c64d880c9017202c407c88d001920363318d4e9017184c2408ca30c8e1f1469486630b8120263318836900716d413847ff88a620da20dc63516a2106c2a447fd9e8a1f123bbcd850eee17023fdc08d146d13de27b88c88feb1a9c26147f1917a392445247b5813a38343da47858a321e144db82cb1372168c4e647ef93b2353a3f4c6ab09851f962d385a912811f8e4a285ab12e51f867308ee48fbf274c2d089ce8fbb202c40844bb89760ffa3edcd4f0faf06c44dd47bd8bb61ef23e9c7951a9d1f3e49683d712511f264ba808d128d1efe32a8da48f7b038c31946db8db614f205fc313017e0d32349caf9161e0f5c581409b8096026a0e9c65503a61a4a3b7c1db0edd1ed617585e08f0b26dc2d585a505962d6a33bc4430f49083e3c28676837306e410743158a32188c18a45198c2620dc32084ab8956133c28c87c48f3f09147274297852e1e7a3d7c0a901d10a56704848305291eb62d385f28f53383439c479f96ce16ac4eb47998b4e16a44d3478b8c2a3bea05fc0bf046a0c421b5c60f06d5113e2cd8ae3180a1a6422747858f0a1e2c5b84795960a1efc419478b86ea0de45b2478586ee0de45a947839072089444142a38b520a8a3bec1ab03522c2a3bcc93503622452261c65709851dde26284cb16ad1dbe30a8c308edb110426b80b700551da62d683c48ecb2dbc1ba8b5c8ec70ddc1bc8b4c8ea3152c2c6474587723bca39ec4fd09f20efa2cac595193d1cae39e872b07720ef479f473d9e7a372c1dd8f3a81470bf464f83b91c1600040be8e468133026405142119aba08446af4731804e0e6a38cc5ad0a5a0f122cac59504261c62395cdcd076e373a392cda11e060eec782471b9dd20eec77546e9913a226443888311096226a129c2531b011afe6cc8d9b076e365a345c0d103690c06180868b0eca37121b5c60d06d51ab6267810d06f231cc396468b99120edc6e0423f8c2a08fa281c6b50a0514667a2871a88a7134439243cb899e131451c438f8f2236243564293856a11042f342659722099435f41fb8c6e3502006c745001906e614984a6801b00344f18519001b00340c141618c821f148428791037104ae329883e801b00340958751090e114c0b0848d03f6189432087c30e5615ec0d889a313a23a0c4a141fb8c4a19043e287350c9e16940fd8acd107d05860958731001a189432087c50ea2114c34583cb0b5e1f3c37487c30e563d1c39a864f03623b0439e86a702c20e3a39ec9f70e7a296a1e5c007079615ec31286410f861cac0d889f714aa3a0c4ab468b890e06c42468a3a88a70034095868b091a114c2d28ca48d171cc43a886590c36189400686410f863d1c00381350ec61da452d886d0d15) (q (ReplayFast.packedGroup 6 0x10e654088d108910fa621c83e88c17161c02b45eb8c2616242bd85eb0e0e4272122c2450f3d182679c8dc907763cd2256c4ad14c5181638589d6835f0cac0d745ed8c2a287a2f5c64105da188c5a345e39cca280a2eac1e303c200aa2e2c7fb13310a3e36a828e824719ac09145c38e9628322dec053009a39122a9c5d91f1d099632c855304c9167e26d85af071d164e20583e70e850a3e1db828e8ae7004c398452f9d3e1e1a0decc9f0a5e0eec17e40b9817204442f381bc85730ae47c945619ce239b41db8e6e8a7f1e0c46741fd936a0a640fe452f8b7a3024725405580aa0f12286c61b070e0e442a185e700f2112a281cdd91e2a3c9c3898eb289ef16d429681e10789130631e84c0835b18dc32a861b0a8606b2276c2b5089500ee2d68ea300760822274ca4f0c1228d222cc8e512520454272809d0b250e4e29386ba80ab015435a4389870e0e442f341ad872611641c481ac8403091c100444f8126038a16ec61506f2113a0e0c6310c32070416e4245800209141248e62898f367446d41219ca2357472b8e5902423932260c2b91ccd12c61bc8a28889f113c2f585ed0f2e14fa255ceef1de20eec35f43ef87de060a251c4cf11e1099615a82648943312c0c1445785ea0c021a7c2f5069d106e28a8f0a875300a44b1438583ce03f21aec5a90edd0ce60b2835c832f065c0064333800e14ba162c65114a1065e1c281970b6e0ccc26e861d1ee60ea40c185a10c9e115c250419787520ccc30e81830b42193c22b84a1032e0c6c20d836e832f0ea40c185a10c9e065c3128338832f060c1d48333070a13742d0864f106e2edc6a6836d087e065c16244a194b6204c08743a989020cce0c1864f0b4212840c185a10c9e115c1d484a3148a0ccc1e588368947060c1d484cf0b4232fa250c6fd107e0ce619c89e288f3039c2e0445785da060c22b831f070a16dc15187ca88af0e1423c84b1095614d425084a308ae36342d0870f0fbe27341958a96896311e41c284b10957352c25582ed0f8a193430a86fd0b8112c617687c50f86193430a84a1094612ac76085c10e3a1bb426589c4895714d412144a385da1f1439a864d0c2a16a4790818300c6278a250c2ed0f8a193430a84a1134a268c2d08f2089430bb43e2864d0c2a16a479089f688f30e1426d85af05da1f141c7818288af131426589c8870b0e144ef862502c2075c320841d8f8a1e441eec53d03050ea63e88812870b13442d3816103ae30021a0cd29106d05861a0801902c228ba1a0c16100320d440c1864f11210b96003832082c315440b082959a5220320b0c48102c20a540c18a2d0567193c2d08338852b0e141a082950cba1c4415982e4852b0e140b08341146e060c15985a105290d0664d84e884af0234127416189a203f412b80190b4e05841bb86e10906326c12b85a702c2060c32788370c46091c1a0425789a203f400c82570b4e363450a816106ee03ac24a856084af169c64d8d8d04ae05821c2c0fd0019058630981610bca178c4154351894628ba059c0b304b5048610a8120865f1aa43754107870a041a133c4cd04cd0b3605482cc85b30a1c197408b89aa022a111c0d908f104ae15385728243103425840fd911a088c00c835102420b6421a89bd01fa04ac20e87170d22256a095c9bd086a34a440383dd0d22264a07ec4350d4a1f0431b831b10a22d8c0d180fd1dbe05cc339821c8243088c00c82d9060e34a41d48121129604ac4a443a985b2088c6948351060e062c1d483dd83b630021d4c9810c4a20dc600865303b6260a1a8c22300320b641a884351a5a26f4404862314b90d4616c8223060e00646968991145e27944fc85ab02550c1e7a6831b0d4210bc07983bf06950b661118dbb003218fc244858c84af0dec522422384ae00645318223063e191c3e582d90305095e111830704ad0d266618eca860f0bb43e58183063e0b662d882a38d520a9c66186f4852f16e43904257803228bc2518e9484470064151825712c212840928a3713320a5c30984d11eda2dec1118cf114d1095e1518257060e120416c42579312169c12b42d985b20a8a1a0ca3106f628fa151c01914c600644c886210c9a0a8c6928836860f0bb43e2864d1a52345216cc18b19363632151c5ab145d095e6c684d11311074e37f8740831716a42d3898882bf1d8c3b241218fca1f8a052c3510546095a033cd8d14c500662bd806702be00642408121090e126405286130c8e1ddc3e240a58c26191c3fe850c80cf057c2438121060e048400c880b0c6e057c240869d0b3e10f430d863f0fae001c17c82010316074c134401982be04842408487126e202c0af848700ce14b42d68121014a001c30f863f05f20062052c80b02420bb43e2806702be120431e863f0c260b6424380a5068211b422b434186820d2432e8776869319343ed43418c9a13443ed42d985da1f143098af31b1a2bdc4d68f45134d029617c817480cf202c0af8589090216b4090863f078a35141c9838905b21fac15b85e70c2e121c17c806701490b6633087f1090e31e2100c637063a17145bf415f8752057c31f820082bf0b6400385b51cbe0ea430f863f02420be440584ab00cf001c2da841701060f740af84c100ce0d041a444c1800e187c00c44ab8c36001c2da87f5101611ee31e8451856a13da1d4c2d91016) (ReplayFast.packedGroup 6 0x1860fa800280b7176c6d340498306340446a40478afa23dc478869b0b0a23b41bc8f231a0a23ca021c02d0b3a23a401bc2211a6100be2c388f6805b0c9c384400b89ca026412289c08013001c4014005855a25d40fa8a988007000c01b8e1b005a3c0400283e50dc5001601b8e1b0012001402c8752800b010c78280d9082a06440028e5d001600bc819817b1d7a011c024805a808f00b47808f0501b2010c20a8191000a39740058361008e016e6278e90808f000c01b8e1b005a3c04026809717421b444b3402f806e386c0168f01005e3a44023804901423c2413d82811df203b477a4049801200dc70d8f0300921c940a788b280930d5c81883a71e09011e0218f050a2a03643b58f68805f001472e80431e0a145406c8415086201fc3b5402d801200dc70d80431e0a1454005802f0ea500260218f050a2a002c0168f0300123c0401783c91b410026004802d876a00dc70d80431e0a145406c800306ae011c78083a7206200b2023c35700863c1428a80d9082a0f9c216876b20620e9a016c76b005a1b8a021cf0708d2011c021803700921c92028c73f01ae1c8a024c7b31c35010e78384691e0600140218e5c808f11a478180051cba0ed4021c46d1d1e3a447b886b6806f001433c402f9dee43c42c94005800a1234275402d87ca102c216400987863c0a002c0050922002408a4005800a00245c64005805a3c04004849f02aa3684017802d1e020014782402f806a034400580730d9a1a0c78280470e823c1a016c02d00121b4a016c0f51d2200242b9802d1e0600bc24f81551b420954782402f995632b431785431bad00b60288009195632b43b08361072e0f940168ebd0da6009407280f901ea3a44017852915c900be0c9836100160ecc6fd878101861024783826b09521b947f98acb02d60f8417d823b029500b60048051104100262418f050012121c0164009890e3c1422f8f01000a11340058003123a39e46d080351dee1b0c36290090c8a18e41be83811e06002429a805708d224842388f0709ce410c748400580060edc1de8f03000a3682016c45f1e02002c1fa8e1b116636841de88ec801704f4001800b1b4200b4748813f0eb23972016c00b1b4204f4782800301563c0423883d31efa01ac78188b31db23be470d82490175002e03481451cba0b0c07a813d00163af408880490085002e034800b028a397416180f5027a067c09d400b80d20b0c0058e1b005a0ad40be89671d7900b60058e1b00d20b0c09e8e210d01002e03481451cba012416180f5027a0442001c0a9015a000c301800b1c3603746d0802d027a05143338e5d009202e2016c00b1c3603746d0805901be3be401b8f0703223c1428a840f018e3bfc19e8eb08017060472e802d015a05f4005402d805a3af4017804382fa386a017c037000600b41d28ebd02f6397407c86ee805b3c1401b8f07081e000c056810302e23bfc18782b5033a3bd40168e1b01ba037c6d08ef91da2145419e865f0d1604f4333402d80063bfc08180ad02e20c3c13f8ef5006e3c1c0ce8f05081e031c0168ef901c2368428a805900b6243c0648f02805b000c08180ad02e20c3c77a8eff04fe00dc783819d1e0a031c120802f1b421454016833d030206d472e813d00861e32017cf0500b200bc067402d806e3c1c782802d03a500de78280611e0201ec01b8da11dee1b0c7f7817f020d01ee03d8037806e041e2348f02806f018478080dd006e386a03dc46d058501867828061082210343558f0880c33bfc01680c7031e01846d080e11df209e4234846d1e063a44200813d0f4d0186782804788d20864781400b80163af2001c19b1e06088c70d82d900063c0401bc05f1e0a10341fa8eff01c23be40168f05018e09e40c7855a8007088c70d8f0507da0b640708ef90446386c782819b1e06103401680c700063b647ae803680070b64001802d016202b40548cab195a0f3c023846b08da118c0e4836305c60184308854700ae1eac1cc82ff0902041c242851102de01ea16cc19b1e06000c6d082191e09088e782800303363c0c06e8da1043311b412a8e90833711a4001c0031e0a145478340039e0e066c78180031c36017c782802d044608646d080e10c950866782840f005a031c064876b05b10326034802d1e0a40c436380c9027a0b0c0a28e5d01ea05fc10c8f008007066c7818f071e0a103c01680c70866017c78287670006037c325c66b1df1066e783864b1e0a103c016819b0ed61b1c3358ef901be038470d8da10d220322335c2791dfd192e7828f07081e016c70d80dd03363684782805900061d9a0cdc02d1e0a031c219405b9e0a3c1c207802d018e11c4748805b03361bdc3b382d987da10b2016c6e11e0a02c416c80a10ace11c4234866b1d223c1c07080dd0c96016c77c8e1b0daa1b3c3bf8003005a09d433f83e31de90b6637080b11e121ba43758f010fb2153c2388e9100b63c1c78480c705b23bfa375c6e91e0e3c1420880c7077a368407080dd1df2386c1fa86d50a2a36e2374c4690dc31c9478180e11df2017c782840d01ba386c37086cf01ae3bfa370c3ed0dab00dc0c08ed91cba05547be46ab81423c0a348c47105851a060be8ebc8cf3060472e466b9b423c1439283bd0fb23c02333cda1058605143ba8e5c8cc31be406246318cae368a0ddc1bb1431))))) (q (q (q (ReplayFast.packedGroup 6 0x152c09d8099125502fe6338459003223b42a58b7d027613ca054c2f9040a3b240bb80c1020e1f64002409d81d202062c4857b0902161c00580110176186c35385db0f02028c125851f08de11c400b8369088a199433d848d0c22044c05490c90196000c05f8c67010202740068167177e0b0415a817b0e26041474240bf98ce36cc6b1821f1af102a620584150a063a2c79b40a38af6058c72f8e0e80ab12342c485870902002c05d8055014618f417a8dc31d42050c79988ed1912152c16380190221028e24085870b120154008847f17d602ec00586a70a3e19ec08a80a3003213946b48e3702860202051c587022a15ec2a580a31cde0c040dd40a38b5a111c08a844505ea0be435280a30baa1ed4054822b017d02a608282fc80ab13ac24085870b12002c14f857b002202ec2d6861b0d4e2e8407c801902220bd417c80a915c21a9444680a308e61ed42a180548223139473740f9853e186c2a28473015239bc0bd8ece81530b5417a409d9236247c1eb891881031f3c49c4005801a0014533400b891a002a002c0050005002e2c48011017616b435388b30b0e228c0408fb9029a39cc3cd851f0bc202bc00a801909b20cb411a800a807704b485084e509e600862d28d8c8023004401d80bb09c216b427d80210af602a439e87a9013a037400c8a9501e215142408575091a13cc2e2800081bb02ec2c384e8815300ec27d8011004215ec2c380a90f7603e406e858908d2123417c8609144903762c4848d114502a62d6857b09f616243d480a9091a0202054c587017602a400c84e8815313ec27c80bb002200842bd86a70b5a161c3da8589170213f40eb8481152a3ec41fd80dd02e60ecc0de402189f613e427e85ad07e600842bd87a8804313e427e83f3000e02ec2d686a7018a207438140118b5a186c3538011000e01e409f40118176161c008802103ca006442d40a38152021c095801100420794051885a807700ec2dc85ad0d4e17842bd858709f6004401080bb0b5a186c35380790222006485380b5000e04fe28d867c8223233446985bb119d00ee2dc811101f204fc2c384f909fa0fcc0a5857b14ce02ec289803b08d2000c2ab8f330816053c349403b8af602ec14584810075053e06c82eb1c520fb45b588a90b7e069c61a414b827e161c7204149851600ea09fc73d022103e62c4807901f213f427c83f281f302ec00c8337013604fc2bd854b1f6237ec3ad80bb0c7e390407c413f8af602ec00c8fb11bf604fc28d80bb0032152c30d85ad066e026c1a180f8827f13fc28083be8277114c6518d8c825f060c2dd8a6e82231a9c2dc85ad0bc1041e15a8e2e8177136c34f84db0b5a186c35381070af61a9c26d80070175041e03c867c81f30ab418087070dae363459140dd8b1203740a485ea81eb0c841cf40ed803e0c82074c5ad0e7103764b78663164226d4577808d05322fbc0fe40978026009c54a82ba810b18f4717401f810a007c06e408589ae25b406e85af04c6013433780970d5e0214221846b17cd025e06e869d0d4e135c33780970cd205b432b85af01d202c40bc816f088602bc2ec86a3005209841b0838306ca163425b82651a1903962bf831281bb135c32b80b7012e079c1cf854b150502de26b85af016e186c40080dd0af600342c38a6705e216bc07280ed03ea10ec00140ed801a27aa072c00d12bd037605b80dd056a186c2a183aa81bb02dc26b865715060e7a067c1b11351032675f8948816f025c05b85af09ae1eba063c4c711ed030e78581b10b8502de26b821d0b5e135c2018097016e03a406f85e1017615a406183d911a20b32061c5af09ae100c1fe804d016e025c07480df0bc202ec2b4843902de159432b8793018619d41858358818730a433e40bb8b5e100c07480df1c9102de2d784d70cae02dc33e830d183102de2d782630bf2025c26b83d90b5e03a41fe80af0162037c04885af0bc2187411a80290736160c28283e2812f16bc26b8657063a0a440b680970cfa006c05b827104d2024c29d85e0816f16bc26b831d0cae025c33e80b704b2098a05bc5fb18e9025e26b831d02da1a7435380b7012e025405d816f0186219c1f981bf018e09842ea40c78cae135c18e86a70d3a030c33480b7012e05b4148886707e606fc04a81c903d5030e26b869d0d4e02dc04b831d02da024c11889a1018902ee18e8a810c1e0f7c22440978b5e098a030c2f500c101fe04b84cb00fe23d204bc09711fa16846c6807b11fd025e04b84a1000e131a04bc4a30996125c47a407f8902128a03dc65500f601fc0c180ad0b72172c04b86190b1623b42c388f701e6134c0598da3000e236c26386db04420894474821d01730ad418c40b389ba135c26d88f111e60fa447a409780f602b42e588f911fa188c04b40ad8d3a02ae2d785e0812f01fc37c807b0b5e1fcc079835511fa025c32087c50fa223d430981830a9a236c003809304da0be4100812e812f1f4403f843511f2188c0c186410f8a23d4309854d111a236a03fc07b00fe23f40cb88f70af6025c47c88e711aa0bd40fa80031d3e02ca04bc07f001a23f203fc8e70b5e160447c862b00f6162c476858711aa14bc47b81f50a46000c177807f0b7215740c1879d0f220e3c39684dd11e101fe2d7825a80f7176c3c3805b11ce23f40cb88f70af6235435c82f511f2) (ReplayFast.packedGroup 6 0xac30881c31c5e0b9c23b86a48227148c1ae40b7818e212409681db016d04460e381c518e9043615381e6820f15645d541058c66129a07cc5dd0422085c10a8e4c81db15546e240e981d223740d888e081d306a40ec40dd87f21efa067c0cf1475030621780f30cc102fe25f84e31b0502ee2d08642816f04344a940b390920ddc25840b18bfe05d2056c7a70975026626880988153123c305409d8c2e1bf204dc3d10abd02662d583f6812f0b4c210408b8002287a040cb83154501fe2dd8182808f00bc446803b80fe060c0238a55141600ec2438cd48077287437e8a3b047e00ea03fc0470b062952023c06114b200342a78061008e29645e487cb0d62296c505802f00fe060c2dd83350b4600b40f88a2d13ee007c23d407f805e153c030804714b22f243e287a314b6282c0c185270b76167401682211a6227da030c58b0b0e294c0c18485143a1bf411f8a3a808f01842c3818300c2294c03f80471476124c356801080ff0184505849b19a9018652c86130c46018437e86410f8a01fc51681830c9e168c2e0407f909e296403086fd0c4619043e2804914a6186c01785b10caa003403f80ad000e03cc1aa8093001209b40f081e30a8a13b4761407f805e213c154820680f7060c3278c5880c329643098fa30f8a01845168f4503050186017869d0caa0cca02ac71b1b2500ee2bd8a52805f00ec52c802f0b022952023c58b143900be017803b0b0e2962017c18314a63c2c0178c4b00c227da017c98f044a14d4293803b14b2255c78586bd049a1b6c3c78a0b0b7216ec34a8a5b005e1f044f1403b931e01ec52a8055008e294c2d481830076193c34e862319ce20dc0eb8d29016e3532023c05500f62954311898f0306193c2d2807f008e20dc25e8d4d01da1d72023c07f0306015403d8a550c46263c04080470f1102061838054808f1cd429385a50c9e188c30989f7008e171c112830920ca05740b284371502291a03fc98f03061694327807b14aa188c1a0405594b619344c7818300aa1694030864280f7091c2bd8957131e294c52d86211a02060a01dc0550c26263c0c189f7044a16943278a53032e18dc03d85f30b3620dc37386b30bd200ec184866d02ca0874523407b8dfa353424c8055931e060c52d80550dfa353403d8a530646022a03dc98f00aa1bf46a68d2906461fb2030cd29003e353202ac1830b4a363452d404793ee22344c787c10b72188c0c182250a4e12cc2ce403b9dae1b7a017cd8f137d007656180188023002c03d88ef005e23dc00e88fd002223d4264858b00aa23b2017c8ef001600042bd88f511f213242c3858911fa23b400c86230852271c270803b0d4a145c017403b800208da017c8d500c2239a013c6a11875002e0058027007623dc000809b005e00ee00e88fd008e007424588fc804f002c47f88ef0076161c040802711f100ee00588ff012e23b403f8182801700ec4778097001500ee24288fd003a23dc000809a8017002c47f88ed07ca00ec47b80990b0e23f204cc63f030623f4476801d11ee000447a861305da1f143e6854d0db2236c04c809b11dd02660d8825d11d6138c0db88f280ff23f400e88f7000223c447a864d01360262023c04700fe23fa04cc8ef0b46099a023c02f030601ec47785a30dfa23c4212864f06f6011c77d88f880ff162c0c188f50b0e23dc03f8098813723d40c1809b11ee027404b849e813b01ec47f8183090a15ec47e88f90c26188432085bb0f8a03c42a684e311b623cc0d881b711d5026e04b801d11fa121403fc01d11fa23b403f88f511e20fa4059863111e5026647b8097007623b204bc58b11fa00741d6403b91de132429a864d0076020647b801d0b0223f2013c8f7003a23f42c588ed11e2133422d401d8c7e009a008c01d0021011e2e58046803b0204476858b010223b447788fd003a0dec24a88f0810323bc19286990f96122c7d188fc80ab0ddc1f7404389b60dfa01dc3c111f1009e01d88ff004e23e42e5886f0086012623381828087132c3ad88f4807723f401388f90306168432786210b9e160c476837911e2120408788f4804f060c29285a111fa065c01d88eb1f461f143d1804911fe009c2dd80428093060c29285a10c463d4c0eb807b02c100ee47e8623030614942d081971ea63e8c0eb87c50f4600ec47f87c10b721674110885111d21b7c0f788da807723f47d187c50f46060c29285a10c463d4c0eb80270b761bcc2ce402791fa188402488da8023160447c400b890223d2002c5990305000645b818301760374240857b0002193c002864f0d0a168c5b48a2b1452272c40840058cba0c52000c0bb01ba15ec00086230c9e181c518400181ba19043e5909b0f8a1dc432780bb0032075c00084810af6162400885190b4607ec4a88a2b1452277c1658a3103ea285c1dc821a80031204246811500aa02742c48587091a11c423780810eb602ec240857b0292002c0008013004e3e0c79283b30162001443d8097017e1834863400585f2130400240018b12161c2468055013a0204240800b0176000404d8f2505d60064026887b09ca0be45be8a24800312042c3801100aa02743538589091a11bc040875b0a3e12f42bd800b01760524054887b055600ec00080c10132152c00c8a67144a1f240978b868133000404c85c5027628d2060c4590032)) (q (ReplayFast.packedGroup 6 0x194474b406580ae0004116805b01ce35446518d4e80b7015c31a86a1094e223c30d831b0c01015e032822d0cfe016c1da80570ca2184c323888d0f8a011c25f82430b810196244805b848e0192025c635187e016c636847d0ced00be26a843f02cd00b604b8009813a00044468587001215ec05386fd110e32dc2988bc90f8a170401d818301ee168c07c8a37140a16ec0164009812200242a580010096026c000888d0012024404e80790a9615140f081e30af6186c0538e090dfa1db40b682f3005e0abc225808307fd00be32387c50e6a060c0178adf0b7616446fe89fa813b024403c80090a8a07840f1861b062e13b204dc587111a000465b409780120004048854b009502462c3888d001215ec28b808185e2000c006810a80130004446857b0b0e0244004800d0b6a0c7404b84f70c3e0bc400180810139024604880090b6a0c7404b87690bfe15ec27b861f003e114204bc5b50122002418e826f070e0e341c8857f012e2084189409781220e342c385890002127c4468091001216d418e826f07220e1c2bf809b0a86007c2c3857b01722e840ad82f10a1a08cc04b81d48173024400485b5063a09bc1c8838701c9002604880790b1215ec2da861b001202e408280250a5a1c6407f85df117a001c1678ee302d607440bb81dd0aea03a2082c009000e105a05cc0910b6a137471d4009820a0024048809501061da435a860d09ee15ec2da80070c3e02e2082c00701220fe40048083071222342c380790af60e7c2ef825f17e20212004c5870012223400681410b121ecc04880790af616d430d81050d72177c43582f11e5a1f8479480411b7d04162bd85b5020a2fc412f843a820b161c446800d00020bc44bc809c80131a7404885b5000e18d4137800901263b5408240098b6a001c137842f0d3a002409f85db07b503b628581fa812303b400c85870af6223400085b5000e029c0488e5f06e503b62c3888d05e203b2040ca67010207d40d88a8681db16d42bd858902e205bc07688af0f6600220b8cbf104061ae412f85e081db162400080190b0e15ec001808112be000c53381f515222a6421480ec82df15ec27b820b0b0e223417880190006042e53380cb92be07d44f5402f81e2011c2718a09005a27d2013c1831326169401780010306193c41b86430e2a009c534402f8002132c0174045885e0112027c69d09dd007600e8001004e003424384850121007624c804f071a161c2a1838b0af61d4400e84e8809f05bc31a85891f0e032c21e8001004e17442bd85ad0c36161c02783c5003214ac2438a2507661e6c22b404f809e05c2065c43d06be1214243800102ca009c085820705560bd4065416f8b5a05bc460869d096a1f0408585ad0d3a10bc1ed83bf04b505c632a8d5482df174c2a4416d8c8e1f1430985c11b1a0b120b4c5b31c750596350863506362d441b7822d0cb6143c0b98cf702c903a60de8595129d02be07480f50e750116022869b0c5a02bc082404587e60314227809302020d1c0228288817b19fc242848b1472015c1bc86fd07dd015e52880bd02d2015c2c58a4e82d316243058b36817b286c05e858902d22924446817082d300042448056817b05b40b78a1b017a162452440bd93ea194c51585a702d202f43ff41699456169c6a888370b0605a20b7c16d02de015c2d78a4901ce160c52586231f461f140c185a1106e12f41c7416d82da05be2c48a1a82db05bc02b863f02da00320b7c16f14921f440b8c0f5131905be2c4800115d606c4598416d863a2dfc15a86370b062fc4717416b89ae089a0b3ca9503e505966298fca811b28d4046899682ab1694146414f8002009a0a5c85104a630ea09bc9d5095e3192095c6150f590466249801081f306c457a40f58b5203d40ed81d701be05846a786510ca6255400f894a81eb16a460080df8996011a06ec4f513fd02e631e813705cd02b625586bf077a1d12053c4870902011c051c1ab002102764b581b112f502463be877880b714141688e86804f1a74013850518c9009e0258027013a1a7432a805b000e0d9c0d684de80b7009c04e804b0a9600642d6869d0caa186c02d85e10b0e150c70480a7014602442b787a71bba1394056409181e6195430d804b0a86382401386f9013a152c0538e5f046a02e404840ad81f2257a048c69d0caa137c07a404b812203746d3809d0b0e02b407985450256012c02287bc81bb14ac6ea40ad8c6e16b41e2860d0df215ec056841f03f502b61048bdf0e31024634e846918c9009e04e80c10af616b4217869d0b12009c11783b30052005c29583ff078a024c0f24027813a161c06080ad01be3e1c2c480270ade127a013c61b01e602742bd8587018202b406f869d0b5a1784013809105ca037408c836b0bcd046637c809d0af61a742d680f3018202b406f85e10c36161c01382e501ba046431b8e2e8293060c2d2898682332f7c38c8e0e804f18dc15a80271c5e072c70740ad813a1a7431b861b015a176c25283ff0a860e2423187a4815b027407980c10caa186c1ff8391071a150c1c48e09075604640b980e3015a0564102413f87e6002204ec09d01061a7409f87c10bb60d1c1a5413f908604ee0d88046813b3d64623813b0b0e15ec04e885a82771e54003805b102d027604e8877106e188c429412b8caa186c70486370bce) (q (ReplayFast.packedGroup 6 0x17c5e58bcf081e01a430c8151007e2f140bf903105ea0b5c0568bc0807f003c0358ba502a219cc33486190c3a0f34045400f80d6006c33486710bc2186c30c861d00b23c3c03d803f013a01c41da83bb077a01fc1ca80a107ca34dc675849f081e144c689800f086101c601b83c7006e006c1e680b519fe33f46708353006a01c410b82151916058c00140b58036186417a82d7016a34846748d2b1a1e32cc2068279033a008e10a8022816b006c01a80b51a6e33ac6898cb5081e067413c8215156902d601a8059003610340bf8353206201c405980ad19e6085465e40b3803632bc10a8ce4815b006c0ce851d206609e4653409d80363c3c30c8d3f1a0611c46998419013a00dc1e682f51a4e0b5c3d88d17197240c428e409d8ce619a430c861d076a022e28f849e807f006c33486710bc201ac03d849108e2054401f4087892200da03fc47100e501ee2fa85f918b613c4114803701420ef462a400f8ece09e400740739a42349c1dd8bc48083006c6778041177101ae08e801b0cd219c42f0861b0bea18642fc84f10452159c2c6406980363c3c06d8bb880bb01740348bad042a31fa034c2170bf9017600d8bb9190e084c653403f80fe00da019cbc5178e2eb43148bb0804b00945e2803f1759009601a80331925006e01285f700ba006c23885db1189006e02e801b004a17ec770405d80ba01a4035813d0c3a05140a18115181501ae09e806b0c3a2e9408a85ee80df04f430d861d028a050c6058107187901a600d806f0c360b5c034810d191501a600d806f004a15a43e081d7054e02ca02ec01b00ba04cc008405d803601bc30d805d00d201ec0398bbc80f719cc30d8619117a0f4c15387b31e1a36ac1c24069803601bc00882e90922322c19b8bbc80bb01bc00d806900ba0044174815b2156322a02ec01b00de186c02e8c4d00e70ba415380c680bb0344019801b00de0b0419d85fb0c3218740c68127202e3dbc37d86c90d1601cc28983b51afe127a00dc06f004a153c30d85f70c32006c15282ab03ce3c4410385830bb601ec17a848d010e23141d880c500ba0274256861b0c323c34326808a813b326461e8c8f194231fc20882da8117186c30e82430139021e03780370c36079c01285fb0c32187475284b908c215b4284801500520e6c056872b1e1a0324256832b032e27e203dc0250b0600dc2ed806f1e2217dc2fa8d0b1a0601ec2bc8cff08c20eec5de407b80de186c00d81e719160aac10384ad08d2341c3438cf880df01bc00d861905e2186c30e81e719163c342e180c9009212b41948cf880df09442fa85fb0c3201bc1458e2e80df006c05a8e2312d201bc246807b0c36079c858808717ca055c0c08c12810f123430d80c280f7186c0f380c3191501be30d81e70ce6186417c8e3d03be170c03780c6804b009430d861907a61632036cf0d1825017633a8619026204e417a8454804b009403d805d0c32006c30d81e703be0be40368f0c80df050c0d98c4d08ba3c2a036c5f50bf60b7c006405d8036186c2fd86190556079c02e8057040e3c3404388bf0a7e320a02ec61900f6186c00d81e70c3a01740088f0d175a051466d405d8036009430c861b03ce0e141f2805d175a31fc64c80590bb6163406a8ca1076a323c14280ba80bb006c012807b0116186c256806d004a017400d861b058200942fa85fb0c320b9c09c806f0b1a11b42448cb9083632f2037c01b0c360e14109806f01e2138467d80f5127901be1098033050a30743868ff70eae1b0c339861b0c3219c42c68c71076a0efc3fc87f7075e34ca02ec61b00360e141f2861900b901b600d861b070a0f9430c802500da01765d8805d0bb616345e08bcb17a60ed406c80ef05061ee2036c01b0c3601ec063838507ca009402c80b900de01b410985db195e330465c82870177063c3dc40b98c362562045c6190c36079c17a8bbd1916000c7868213032e256203fcd03077633fa03dc61b0c3212442c64025803601ec5f6828b0c3618741068209002a009403e8491022e01fc5d68bbd018e0b5c2f78ba480ff124400d861d00fe01242ed808b0167186c16b846d1916342c67c8d070d0e12b2045c01102860514605407f8036186c30c8f0d00220514609407d8c3618642c6407b823e038400a807d09223dfa01bc03701662882002c3270be61bc405f86e70bd200141814037806e22340724037830601ec4a7879d006e02ec3a789dc80f7022c2c38a1f0c2a02e403d40378176189c07280b90116161c50f85ed0a4601fc0c185a10d7600dc074407f80fe02ea074c5e303f1039e0d5811881cb022c2c380b90cc6287c4a78113130d02ee045860b144d02e604584cf090a2862059c5810117289405980b90cc6060c0458535017603aa05cca250166198c32e86470f8a12047608a18816704a451280b30c26198c32387c502921702059c0b3005a287a059ca250c26198c3239085025215442cb405b822a3b9c0598e5280931f4402d864700921f1202dc0b9029e016a05cc7d100ae232a024c6fd0091027637e8d4e81370f2c23c40978c2611e2032c16103ae191c3e2879107ba0d4202dc00d00af223402b814f00ae019402d822d0c6a3e1c1e580e70af61edc38a85b90c821f2c358809b012e353a04dc3cb1a9e0244013c183004e0a744c04097927a02462d281828107) (ReplayFast.packedGroup 6 0xddc24a803680d31234034848701ea033a035c40720c20c02034c44d0c26191c3e2806902c2075c092818b19361702034c0690c8e1f143b8801f00163654244803680d303d402380638362261200dc4910035016e2b1856b0049012e05b805a801f003c0254061801e0b2202fc00f0aa5017600782b880b3003c3fa4051801e1d22026c00f0e5d012600781348087003c6fc4041801e0eaa01fc00f0f4900e60078342805f003c7d34027801e19f2012c00f0c21005e00a80170a65006600d857b003600b400c80490002184c55586410f8a1f2c3588047030600942a68ccd004d00962a6893c8033006c012803f003213743f6900b02d1006600d8025003a00642d6800d005e15ec5558038807f003400d8025003a15ec55585ad1c1a0cbc00c8039005f003c26a8801005d00e65c0845307410096016801b832e009400d89e4804b00dc007819713ca009402b8a6305da1f1439a8039070a26442d784db100227e401ec063030500e600786a900ae065c53182ed210a279418f82a70b62130c0058029006602ac14b89f88053184c51783510b91009600786a900ae298c17687c31e8e19340238025063e0a9c2d883490016195c0db867d147a135c517837506a20612012c05714c6011c32686250486043a005c00b0052009424e8a4e806b0b7401b403186f200da012c00b006a00c41e5802514120124528800b0c8e05b43e185a90b4e3d1c4c68a2b0d4e136c01989f51b6e224a014c029002100d60008a48806312040054029804a06a4504400b8016293c1988d4d030635c432387c50b8200c42d0802d149100960c18025149e015c528888d131a00a402386210002292468089548067003c0214031830616944c64029804a293c02b8a510c4219340c1810f0b4a22344c640258916002e24980610356009433f800a804b294405e85068047029c024401b85820032007c069004a003c01181590062008c007801b0c3619d430c861d0ce20534459827109ca00a403640318046003c0128159001e19cc338814d01f60582014c00f0c3a054c08a4023804600961e9800e8047008c339861b0c3a19c401b8d03004a33fc0508cfd08d20ff4683851502bd00966818037004a0edc67e4025801e19cc30d861d0ce20e543d98402804719cc334802319fe11a428f40238036003c1e9803719c2340c06d85130c36187402f840d076e33f413983e508621d9c06b8cf8801f003c01485fb0c32008c042804c8047006c0078ce5005232bc13b8bc101a602cc01e83b50c36187419d82a10e4e1b1c0d2885d00ee00c4647813d020e308a007c675003619a41a5803d001e00a402883b5003617ec30c80851ec60bc47878d0319c231bc0018cff081609e40ca8022801f00cc01e806b005200d402e8025076a006c78780750d9a1a0c01f86690ce217842dc823d007a003c270846d09220044020806e806b00d400781a12176003c00d86690ce21784071853a806700d40148221007a160c007801b0ce6186c334861d0ce200cc1b685e10b72108c1f18049007201741d490bb08061d7a01cc61b0c3225fc1d1897c806700f430c80510052160c1da800f0ce618743388bc5007201740198bd308460f8c1fe8bcb00920f9c4ba403980a22f1c00d8bb90c3642ec0f38b99047a033401c83f1051e2f2a01ac00f034219cc30d85fb0cea17e403485b9062200d402c800f09c2006c33a8671175a09a40204035806a01ae1e6803c80b315640f98576806b016433a85fb007a0144014800f00d20c442dc81a1076a006c01a8f0f00d601c465a8cb3197232bc206827907ce156c0cc846d188101c6014803d076a003c270861b0bea17ec30c821504ee0fac0d2823d0d96079c39482a10676257c020800d1c32077a035c03d00a200a400783b5003633bc6758ce919ca3314653840d04fa0f9c2ad819908da312201ac031006a046c6134069803619a433885e08053014401e83b5001e138400d861b0cea19a430e86710bc2160c0b185b91c1e10ec5f88269002a00a40208bad1932321c64a8bc31906322c02c840d04ea0b5c61e8c8f033210142ad903107ca0e740bf8c928083186c30c861d1e1a0124020404d85e233e2020c0f1095900fe01e83b5003600fc67483eb196500fe00d8f0f007a0ed402083eb06e232e201ec03f00a22f1c01b803d178a0edc5e5403d807e003c01e846d174900f603e861b0c3a0e5401f803d00d61e8400d866900ba15a4055403d8a9e186c30e801b177219a4338804d0bc22f2c1cd856900d2102c1d48bb1175a063401e406b8c3a186c1ca83e5007e1e845cc801b177219d43388bad04e2061c13b8275176208e45da405188d2003a01fc00f08d200dc01f806b006e186c30e839500e500fe01b803f00a201ae1de8f6080a301cc01b403f807e006c67580d30c3a186c3388673001e19a430c85e100a2127c236813d18ae100c026839b0052051c65a82150536344a028c5131a66006c67580d307ca01642058f690ece035c689403f8c3618743388037077600fc1ad841300d6014464c406b8c360ea2028c01b19de016410b80511a2d00fe30e80370776003c30c849f08da316c01b83bb003633bc33486710bc204f430d861d0ae6104c03e8569007e32e40c48bd4807f003c21186730bf2172c288801f03e5003e0078bbd001e01ac5d28471178e)))) (q (q (ReplayFast.packedGroup 6 0x4c326802d1822165c3b98009014e009c0d98465010e004200bc88d0076008c00a85f10b3237f2002c01300461934446802d1822166c34c803b002e00140234017805a002424080270b061cb401b4015911a00ec0168c11004600540078033064e1934009800d0faa07e403c83d4802b223401d802d1822008c3268013001e00cc193800d0b821f540fc87e70e661a3c2f484e101160c12009c1830b4a16840428020801f060c18e8659111a00ec007800b07ae0104024813a801f00340168009030630442d0864f0b361a6400f8041014e3c7c013400d801a12040374007800e0162006c4cf004d000e027869d153e005c00a80030032192417b84870019000e31a8013001e00540018db108ea1a7425385d70016091c3e880250c1e0af4017802b090a00740c1805d00120fbc1b683d715060102015c67b002a003c01585870b16124c05481e70f8e045423480550ac201ac025402b802a091c03e400d83061f4437e800f0019009600a80030d3a129c047865508c60092009c017002a091c34e86550f26068431a8013005e161c0404019802e00542c382f0802f003c00a816500050056123814f002a1a74453800f029e162c03980090306005c31b82470d3a19542dc805f0db6088400c832118ca34640d184ef002500662c58183001e053c00480730b721b6c00b865500be0c6c0384017801e053c25e80170b160232006c00d0011005e0a78247002b07ec236858d0df2091c32a86490381003e0078003002a00ac3aa4015801e000c02887d10d3a029c27784de801f00b412387d10032060c327800f00ea00242d08017002a016c01f81f700d21e2a00ac04d09ae16c400a8093080500fe1b6878a802f00b401f87d1001e00240c1805d1896075c6d385db0202024c00b403f8fa216c434e8655014e001c02b400f8b16006401687d10d3a1954053800701e629c43a38045001e137a00bc0070e8e030200ac637084e1be4036401382e60d340818094801b01cc6254003800618b412386550b1610bc009800d08c6303a009c06107650036001862d0136005c123858b006e161c32a864906023ee400a80130019005e001858b012e18b42c382470caa010c2b9839b002a0afc00b803e8137124c0014097890a000a006c017001901560f3803703d21e9c63380c700a902567c68024805f195401781b88007091c34e80031d3e2432001c24700ea02544468002812b091c03a869d0306149c014803300420ac431a8da90b721cdc27780788103091c040400385e2000a048c57b011b002403984a0811705741a24053885200da015c31d005a1d1c2ac83a9022200ac04a805307fd0216016800880fb01d4001c07d0005020e03b839280ff01dc03a40098012298203ec009019501ee004808c80f3002406e4077801204ba03ac00914cd01ce0048f0c80e3002470b406f801234d2034c0091e2d019e004820e80cb00242b840638012139202ec00916f1016e0048b60809b002442d4041801228d201dc009142500ce00489fe805300244f540278012290a011c00914dd00860048996803700244af40198c6e07ec0d182470d3a0ad432a831d119200b40288793026e01740b9400d857e0092004c0a70012006400640098012003444686470f863d1c3e2877b00361bf4011863f0c2620140c18029004e00842e0898b05f6060c0238ca30b120ce400584410886219c2bd899307661a242708ad28053060c4028d1f1331009e0c180470d52223432387c50c2615344c1898b029601a40b0801f0015002600d800d0046009c01d800903061694031402780360a5401186470f8a184c013816d0b82007c298402781be006e000800d8052006c0068023004d00a600d800d0486363200dc4cb0036120402340278c8e421402681cd0c2618142cb401b8046006c01484cf004d00a60268a3c804f0134033401b801a01340488990801b008c006804d14c500360c18007003600342d88059004e01e4024402785da1f14026870500ca025a00dc00d0d4e16c41769085009a0c7401980590052002a006c047101e008c006801b0016195c221888d0996363431f80650882009c0208085039e016c29940278b62001c3a382b71b1a001c32b806509ae0a4c01385bd012a048a00dca9700d20134053888d03fd003617687c31e8e1884011804d039a00340058ecb0b1e043a006c00d01460ad418e8659067e35ec221805a801b003431f801b069d01b607680c480d30bb43e2877b0ee2042200cc5890031015e26f8026809b015c026816080af075c20e8646809b191c3e580570b6e060c03682a3009a00ec1598182809b01b40c185a100ae16dc26d8059009a01a2036c00700ad01a632387c50c26029c04d4057830601a432387c50f22015c29a853d095a188403486470f8a1e4429e81d701fa1684327810f0b3e011a034c0690a2603d403140698a6a011c121806d00d20c8432387c500e2184c03740718cae0122037c083001501b632387c50f2205840eb812500de169c2a0837b00da326c68a898a80df065c0b081d7024a191c3e287910a6a062c5bd89891462345431d845303da326a034c06f0a6a01a4057406f890201bc00584c50ca2191c3e280691a2a191c3e2812d13161dc4215406f832e0ad403480410a42007c32387c50f2214d40b081d70a721e640d480a480db) (ReplayFast.packedGroup 4 0x1bf4011864d000e223400a801b0042002408980750032160c00740158036000c011864d000a011c0268007111a008437e8887002616b42bd8075002a17342cb80330d821c040d780290b1218f424f813301620b841e2836d0712010402980988033001c44680730af601d400180230c9a001401086fd110e004c2cd86b3002a060c0388154802b001c4468010800b000c0008005002e394c2468114801f009c0098034800f00ec09d803b003e221c003800d0006008c0198327002a000400c84e1001d001e0038010803f00ec09d8027000e00341b6888700260004004837b0082008400d80150b5e3d9c2f980890dba093a00ec0650023000c011864d014e009c0098887001a166c34c8011003e160c2bd800900e6007200fc00300fd0046009800d014e221c00180230c9a1f5434b869500220c6c0c1801f003601d45c482b5053a00a200fc00d012100760188540802300ec00881b1091a011a008c1a90021006600480130b361a6434685e50a6d005e24684810916018a002c00500e5005632687d10045003e003800f008204ec010800d0006000401180090c9a04ac36e82570035003e67d813a80171a9c0554007800600160078033002a16c40c1807700ea0034002800b000e00b460880230c9a004c3ea8733008e005c446803b0046)) (q (ReplayFast.packedGroup 2 0x5c00485af09b6003460a8039001616342b385690a9e04840ac80fa801b055c08a40098002001c44681e700e6005c03383951caa027c03d8e12800b0034003888d0022001400a801903ae003c2bd8008802b221c003888d0006004c00a80748033001c44680050b12079a00ac18300e2020a002c003000a) (q (ReplayFast.packedGroup 1 0x39c0234001814e001c44680010dfa001444380030026004400e80330046008402385f30dce00f401482e9014500062448001000e223400281e700e6) (ReplayFast.packedGroup 0 0x10916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33453 : (runProg 6 (evenMask 217) (s33453,get4 s33453 0) p33453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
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
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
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
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h37 h64 h78 h84 h90 h95 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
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
  have u101 := (R u37 Z1871 37)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s33453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R (R Z5339 u26 26) u90 90),Z941,Z941⟩,⟨(R (R Z1973 u101 101) u104 104),(R Z6084 u104 104),(R (R Z1973 u101 101) u104 104),(R (R Z1973 u101 101) u104 104)⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4408 u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),Z5432,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6352,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3228,(R Z7166 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z428 65),Z4799,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,Z5625,Z1464,Z1464⟩,⟨Z2437,(R Z6544 u28 28),Z2437,Z2437⟩,⟨Z3489,(R Z7589 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5193 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1738,(R Z5834 u117 117),Z1738,Z1738⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6759 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5358 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2022 71),(R Z6132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6972 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4516,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),Z5487,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨(R u126 Z3294 126),(R Z7250 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z499,Z4848,Z499,Z499⟩,⟨(R (R Z1547 u78 78) u90 90),Z5661,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3534,Z7705,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z746 71),Z5222,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z5959,Z1765,Z1765⟩,⟨(R u62 Z2777 62),(R Z6808 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4261 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7056,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4654,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨(R u62 Z2354 62),Z6446,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3341,Z7332,Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z5062 u84 84),Z548,Z548⟩,⟨Z1643,(R Z5694 u117 117),Z1643,Z1643⟩,⟨(R Z2586 u52 52),(R Z6680 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3611⟩,⟨⟨(R u1 Z830 1),Z5266,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1846 108),(R Z5994 u95 95),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2839,(R Z6840 u28 28),Z2839,Z2839⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R (R Z5406 u26 26) u90 90),Z1116,Z1116⟩,⟨Z2187,Z6230,Z2187,Z2187⟩,⟨(R u126 Z3195 126),(R Z7102 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1390 u95 95),Z5571,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z6737,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3670⟩,⟨⟨Z897,(R (R Z5317 u26 26) u90 90),Z897,Z897⟩,⟨(R u37 (R Z1895 u5 5) 37),Z6038,(R u37 (R Z1895 u5 5) 37),(R u37 (R Z1895 u5 5) 37)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6885,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4046,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R (R Z5344 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6923 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,Z4440,Z247,Z247⟩,⟨(R u71 Z1158 71),Z5443,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6360,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3232 u64 64),(R Z7183 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,Z4813,Z440,Z440⟩,⟨(R Z1472 u30 30),(R Z5634 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2441,(R Z6560 u28 28),Z2441,Z2441⟩,⟨Z3503,(R Z7596 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z5197 u26 26) u90 90),Z705,Z705⟩,⟨Z1746,Z5890,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6767,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4192 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u5 5),(R (R Z5363 u26 26) u90 90),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2041,Z6140,Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R Z6994 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4545,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5499 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u37 Z2310 37),Z6408,(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7258 u95 95),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4857,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,Z5666,Z1560,Z1560⟩,⟨(R u121 Z2535 121),(R Z6611 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R (R Z7733 u28 28) u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5237,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u62 Z2790 62),(R Z6813 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4274 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5391 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7061,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4680 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1359,(R Z5538 u117 117),Z1359,Z1359⟩,⟨(R u62 Z2362 62),(R Z6454 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,(R Z7338 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z575,(R (R (R Z5073 u26 26) u84 84) u90 90),Z575,Z575⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5703 u117 117),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u116 Z2598 116),Z6713,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3620⟩,⟨⟨(R u65 Z847 65),Z5285,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1853 108),Z6004,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2850 u56 56),(R Z6847 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨Z1124,(R (R Z5411 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6245,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3200 126),(R Z7123 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4785 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1426,Z5588,Z1426,Z1426⟩,⟨Z2415,Z6502,Z2415,Z2415⟩,⟨Z3427,(R Z7524 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z5120 u84 84),Z615,Z615⟩,⟨(R u65 Z1701 65),Z5746,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),Z6741,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3690⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u37 Z1926 37),Z6050,(R u37 Z1926 37),(R u37 Z1926 37)⟩,⟨(R u57 Z2941 57),Z6890,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4136 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R (R (R Z5348 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨(R u7 Z1987 7),Z6108,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6947,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z286,(R Z4456 u117 117),Z286,Z286⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6368 u95 95),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3254,(R Z7217 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4832,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1495 u95 95),(R Z5649 u117 117),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2451,(R Z6572 u95 95),Z2451,Z2451⟩,⟨Z3517,(R Z7613 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5202 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1757,(R Z5918 u95 95),Z1757,Z1757⟩,⟨Z2723,Z6793,Z2723,Z2723⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4208,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1051,(R (R Z5368 u26 26) u90 90),Z1051,Z1051⟩,⟨(R Z2054 u56 56),(R Z6151 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3048 121),(R Z7017 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4576 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z5509,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R Z6416 u95 95),Z2334,Z2334⟩,⟨Z3319,(R Z7273 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z526 107),Z4883,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1572,Z5680,Z1572,Z1572⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R (R Z7743 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5251,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u107 Z1808 107),Z5978,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6824 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4292 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R Z5396 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2157 u44 44),(R Z6198 u95 95),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7084,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4720 u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1365 u28 28),Z5559,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6464,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3373,(R (R Z7357 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1659,(R Z5713 u117 117),Z1659,Z1659⟩,⟨Z2626,Z6719,Z2626,Z2626⟩,Z3645⟩,⟨⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1860 116),Z6020,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2859 120),(R Z6853 u95 95),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3866⟩⟩,⟨⟨⟨Z162,Z4376,Z162,Z162⟩,⟨Z1128,Z5418,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6256 u28 28),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3204 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4789 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5597,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),(R Z6516 u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3446,(R Z7541 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z646 u78 78),(R Z5141 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1718,Z5777,Z1718,Z1718⟩,⟨Z2655,Z6748,Z2655,Z2655⟩,Z3708⟩,⟨⟨Z917,(R (R Z5328 u26 26) u90 90),Z917,Z917⟩,⟨(R u37 Z1931 37),Z6060,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u57 Z2947 57),Z6894,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5353 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6959,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z4472,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,Z5462,Z1193,Z1193⟩,⟨(R u108 Z2281 108),(R Z6382 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3261 u95 95),Z7241,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4838,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1499 u95 95),Z5656,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6584 u95 95) u104 104),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3524,(R Z7668 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5207 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u37 Z2735 37),Z6799,(R u37 Z2735 37),(R u37 Z2735 37)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u117 117),(R (R Z5374 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2089 57),Z6168,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7048 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4632,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5517 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u101 101),(R Z6430 u104 104),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3326,Z7313,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z538 107),(R Z4899 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1579,Z5686,Z1579,Z1579⟩,⟨(R Z2582 u52 52),Z6644,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3596,(R (R Z7762 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨Z2825,(R Z6834 u104 104),Z2825,Z2825⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5401 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u108 Z2164 108),Z6208,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7090 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4761 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1376,Z5564,Z1376,Z1376⟩,⟨(R u126 Z2386 126),(R Z6476 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1674 1),Z5726,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,Z6731,Z2633,Z2633⟩,Z3658⟩,⟨⟨Z868,(R Z5309 u117 117),Z868,Z868⟩,⟨(R u37 Z1885 37),Z6030,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6875 u104 104),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4393,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),Z5426,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),(R Z6276 u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3208 126),(R Z7153 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4794 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5606,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R (R Z6534 u28 28) u95 95),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,(R Z7578 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z651,(R Z5171 u84 84),Z651,Z651⟩,⟨Z1726,Z5821,Z1726,Z1726⟩,⟨Z2665,(R Z6754 u28 28),Z2665,Z2665⟩,Z3733⟩,⟨⟨Z932,(R (R Z5334 u26 26) u90 90),Z932,Z932⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6901,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4030,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5340 u26 26) u90 90),Z943,Z943⟩,⟨(R (R Z1974 u101 101) u104 104),Z6090,(R (R Z1974 u101 101) u104 104),(R (R Z1974 u101 101) u104 104)⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5435,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6354,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3229,Z7176,Z3229,Z3229⟩⟩,⟨⟨(R u65 Z430 65),Z4800,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),Z5630,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2438 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5194 u26 26) u90 90),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1739,Z5845,Z1739,Z1739⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6761,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4172 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1028,Z1028⟩,⟨(R u71 Z2023 71),(R Z6134 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6985,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4524,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),Z5492,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u37 Z2297 37),Z6400,(R u37 Z2297 37),(R u37 Z2297 37)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7252 u28 28) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z514,Z4853,Z514,Z514⟩,⟨Z1554,Z5662,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7707 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),Z5228,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,Z5960,Z1768,Z1768⟩,⟨(R u62 Z2780 62),(R Z6809 u95 95),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4264 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1080,(R (R Z5380 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6184,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7058 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4660 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,(R Z5528 u117 117),Z1352,Z1352⟩,⟨(R u62 Z2356 62),Z6448,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R Z7333 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z551 16),(R Z5066 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1650,Z5696,Z1650,Z1650⟩,⟨(R u116 Z2589 116),(R Z6686 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3613⟩,⟨⟨(R u65 Z840 65),Z5267,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1847 116),(R Z5996 u95 95),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2842,(R Z6841 u28 28),Z2842,Z2842⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4328,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1119,(R (R Z5407 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6232,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3197 126),Z7107,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4778,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1391,(R Z5577 u117 117),Z1391,Z1391⟩,⟨Z2404,(R Z6496 u28 28),Z2404,Z2404⟩,⟨Z3422,(R Z7517 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u14 Z606 14),(R Z5107 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u65 Z1694 65),(R Z5739 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2643 116),(R Z6738 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3675⟩,⟨⟨Z909,(R (R Z5320 u26 26) u90 90),Z909,Z909⟩,⟨(R u37 (R Z1897 u5 5) 37),Z6040,(R u37 (R Z1897 u5 5) 37),(R u37 (R Z1897 u5 5) 37)⟩,⟨(R u57 Z2938 57),Z6887,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4124 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R (R Z5345 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u37 (R u7 Z1981 7) 37),Z6102,(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z259,Z4444,Z259,Z259⟩,⟨(R u71 Z1161 71),Z5444,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R Z3233 u64 64),(R Z7205 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z447 14),Z4814,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1479,Z5636,Z1479,Z1479⟩,⟨Z2443,(R Z6566 u28 28),Z2443,Z2443⟩,⟨Z3505,(R Z7598 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5198 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1752,Z5898,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6769 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4196,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u5 5),(R (R Z5365 u26 26) u90 90),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2048,Z6142,Z2048,Z2048⟩,⟨(R u57 Z3033 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4552,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),Z5502,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u37 Z2313 37),(R Z6410 u28 28),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R u126 Z3306 126),(R (R Z7260 u95 95) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z520,Z4858,Z520,Z520⟩,⟨Z1566,Z5667,Z1566,Z1566⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R (R Z7734 u28 28) u95 95),Z3572,Z3572⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5240,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1790 u43 43),Z5968,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2792 62),Z6815,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4284 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5392 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u121 Z2128 121),Z6192,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,(R Z7063 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4702,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1361,Z5541,Z1361,Z1361⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6456 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3357,Z7346,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1656 u80 80) u95 95),Z5709,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u116 Z2602 116),Z6714,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3633⟩,⟨⟨(R u65 Z849 65),Z5287,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1854 116),(R Z6010 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2856 120),(R Z6848 u95 95),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3862⟩⟩,⟨⟨⟨Z156,Z4350,Z156,Z156⟩,⟨Z1125,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6248,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3201 126),(R (R Z7128 u28 28) u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4786 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,Z5590,Z1427,Z1427⟩,⟨Z2417,Z6506,Z2417,Z2417⟩,⟨Z3428,(R (R Z7526 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u5 5),(R Z5125 u84 84),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1706 u101 101),(R Z5748 u117 117),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u116 Z2648 116),(R Z6743 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3691⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u37 Z1927 37),Z6052,(R u37 Z1927 37),(R u37 Z1927 37)⟩,⟨(R u57 Z2942 57),(R Z6891 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4142 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5350 u26 26) u90 90),Z973,Z973⟩,⟨(R u37 (R u7 Z1990 7) 37),Z6114,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6951,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z289,Z4462,Z289,Z289⟩,⟨(R u71 Z1174 71),Z5453,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6370,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3258,Z7220,Z3258,Z3258⟩⟩,⟨⟨(R Z488 u78 78),(R Z4834 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1496 u95 95),Z5652,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2454,(R Z6574 u95 95),Z2454,Z2454⟩,⟨Z3519,Z7615,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5203 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z5922,Z1758,Z1758⟩,⟨Z2726,(R Z6796 u28 28),Z2726,Z2726⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨(R Z2055 u56 56),(R Z6152 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3055 121),Z7037,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4588,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),Z5513,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2342 u101 101),Z6418,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3321,(R Z7284 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z529 107),(R Z4885 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1574,Z5681,Z1574,Z1574⟩,⟨(R Z2556 u117 117),(R Z6634 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R (R Z7749 u28 28) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u16 Z777 16),(R Z5254 u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1814,Z5980,Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z6829 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4296 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5397 u26 26) u90 90),Z1103,Z1103⟩,⟨(R Z2159 u44 44),(R Z6200 u95 95),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4732,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z5560,Z1369,Z1369⟩,⟨(R u126 Z2377 126),Z6466,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z7370,Z3375,Z3375⟩⟩,⟨⟨Z586,(R (R (R Z5078 u26 26) u84 84) u90 90),Z586,Z586⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z6723,Z2629,Z2629⟩,Z3647⟩,⟨⟨(R u65 Z856 65),(R Z5294 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6026,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u120 Z2860 120),(R Z6858 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4378,Z163,Z163⟩,⟨Z1129,Z5419,Z1129,Z1129⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6260 u95 95),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3205 126),(R Z7138 u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4791 u26 26) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1443 u90 90),Z5601,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2427 u43 43),Z6522,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3447,(R Z7547 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u78 78),(R Z5142 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1720,Z5778,Z1720,Z1720⟩,⟨Z2657,Z6750,Z2657,Z2657⟩,Z3710⟩,⟨⟨Z919,(R (R Z5329 u26 26) u90 90),Z919,Z919⟩,⟨(R u37 Z1934 37),(R Z6062 u28 28),(R u37 Z1934 37),(R u37 Z1934 37)⟩,⟨(R u57 Z2948 57),(R Z6896 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4160 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5355 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6122,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z296,Z4484,Z296,Z296⟩,⟨Z1203,Z5463,Z1203,Z1203⟩,⟨(R u108 Z2284 108),(R Z6384 u104 104),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3291 126),(R Z7243 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4841,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),Z5657,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 Z2481 108),(R Z6592 u95 95),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3525,(R Z7689 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),Z5215,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R u37 Z2738 37),(R Z6801 u104 104),(R u37 Z2738 37),(R u37 Z2738 37)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),(R (R Z5375 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2093 57),Z6172,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3059 121),Z7050,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z5519,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2347 u101 101),(R Z6432 u104 104),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩,⟨⟨Z540,(R Z4900 u117 117),Z540,Z540⟩,⟨Z1606,Z5688,Z1606,Z1606⟩,⟨(R Z2583 u52 52),Z6650,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3606,(R Z7769 u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨Z2836,Z6836,Z2836,Z2836⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4308 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,(R (R Z5402 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u108 Z2166 108),(R Z6214 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3181 62),Z7096,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4768 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,Z5565,Z1381,Z1381⟩,⟨(R u126 Z2388 126),Z6484,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5728 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),Z6732,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3663⟩,⟨⟨Z877,(R (R Z5314 u26 26) u90 90),Z877,Z877⟩,⟨(R u37 Z1888 37),Z6032,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6877 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨Z189,Z4400,Z189,Z189⟩,⟨(R u7 Z1139 7),(R Z5427 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2233 107),Z6284,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3209 126),Z7155,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z5610,Z1447,Z1447⟩,⟨(R u107 Z2433 107),(R (R Z6536 u28 28) u95 95),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3471,Z7581,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5176 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1729,Z5822,Z1729,Z1729⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6755 u95 95),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3735⟩,⟨⟨Z935,(R (R Z5335 u26 26) u90 90),Z935,Z935⟩,⟨Z1969,Z6074,Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6910,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4034 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R (R Z5341 u26 26) u90 90),Z958,Z958⟩,⟨(R Z1975 u101 101),Z6092,(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨(R u121 Z2958 121),Z6921,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4420,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5439 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6356,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3230,(R Z7178 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u65 Z431 65),Z4801,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5631,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2439 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3500,(R (R Z7592 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R (R Z5195 u26 26) u90 90),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1743,(R Z5859 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2700 116),Z6763,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z5361 u26 26) u90 90),Z1032,Z1032⟩,⟨(R (R Z2024 u101 101) u104 104),(R Z6136 u95 95),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨(R u57 Z3022 57),(R (R Z6992 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4528,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1217 120),Z5493,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u37 Z2304 37),Z6404,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R u126 Z3303 126),(R Z7254 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4854,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1555,Z5664,Z1555,Z1555⟩,⟨(R u57 Z2512 57),(R Z6609 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z7713 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5231 u117 117),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1771,Z5962,Z1771,Z1771⟩,⟨(R u62 Z2781 62),Z6810,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4266 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5381 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6186,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7059 u95 95),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4666,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z5531,Z1355,Z1355⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6450,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,(R Z7334 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z557 16),(R Z5067 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5698 u117 117),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u116 Z2590 116),(R Z6688 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3616⟩,⟨⟨(R u65 Z843 65),Z5270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z5998,Z1848,Z1848⟩,⟨(R Z2848 u56 56),(R (R Z6843 u28 28) u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4332,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1121,Z1121⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6240,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3198 126),Z7111,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,Z4782,Z387,Z387⟩,⟨(R Z1392 u95 95),(R Z5583 u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2409,(R Z6498 u95 95),Z2409,Z2409⟩,⟨Z3424,(R (R Z7522 u28 28) u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5111 u84 84) u117 117),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2644 116),(R Z6739 u95 95),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3677⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6888,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z968 u84 84),(R (R Z5346 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z6104,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4450,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1165 71),Z5447,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6364 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R Z3234 u64 64),Z7208,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4822 u117 117),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1481,Z5637,Z1481,Z1481⟩,⟨(R u107 Z2444 107),(R Z6568 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3506,Z7605,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5200 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1755,Z5906,Z1755,Z1755⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6771,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4200,Z35,Z35⟩,⟨(R Z1047 u5 5),(R (R Z5366 u26 26) u90 90),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2052,(R Z6149 u104 104),Z2052,Z2052⟩,⟨(R u121 Z3045 121),Z7009,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4560,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),(R Z5505 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2318,(R Z6412 u28 28),Z2318,Z2318⟩,⟨Z3317,Z7265,Z3317,Z3317⟩⟩,⟨⟨Z522,Z4881,Z522,Z522⟩,⟨Z1568,(R Z5668 u117 117),Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R (R (R Z7736 u28 28) u95 95) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z5243 u117 117),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨(R Z1791 u43 43),Z5974,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6817,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4286 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,(R Z6194 u28 28),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7082,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4704,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5544,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2365 62),(R Z6460 u95 95),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3359,(R (R Z7353 u28 28) u95 95),Z3359,Z3359⟩⟩,⟨⟨Z580,(R (R (R Z5075 u26 26) u84 84) u90 90),Z580,Z580⟩,⟨(R (R Z1657 u80 80) u95 95),Z5710,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨Z2611,Z6715,Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u65 Z851 65),(R Z5288 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z6012 u104 104),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 Z2857 120),(R Z6849 u95 95),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3863⟩⟩,⟨⟨⟨Z158,(R Z4356 u117 117),Z158,Z158⟩,⟨Z1126,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6252,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7129 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4787 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1430,Z5592,Z1430,Z1430⟩,⟨(R Z2423 u43 43),Z6508,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3430,(R Z7532 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z641,(R Z5130 u84 84),Z641,Z641⟩,⟨Z1712,(R Z5749 u117 117),Z1712,Z1712⟩,⟨(R u116 Z2649 116),Z6745,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3696⟩,⟨⟨(R Z915 u90 90),(R (R Z5326 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u37 Z1928 37),Z6056,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u57 Z2943 57),(R Z6892 u95 95),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4146 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R (R Z5351 u26 26) u90 90),Z976,Z976⟩,⟨(R u37 (R u7 Z1992 7) 37),Z6116,(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6952,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z292,Z4466,Z292,Z292⟩,⟨Z1182,Z5459,Z1182,Z1182⟩,⟨(R u108 Z2279 108),Z6374,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R Z3259 u95 95),(R Z7222 u104 104),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4836,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1497 u95 95),Z5653,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u16 Z2463 16),(R Z6576 u95 95),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3521,(R Z7624 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1759,Z5926,Z1759,Z1759⟩,⟨(R u37 Z2729 37),(R Z6797 u95 95),(R u37 Z2729 37),(R u37 Z2729 37)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R (R Z5371 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2056 u56 56),Z6160,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7043 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4624,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5514,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2344,Z6422,Z2344,Z2344⟩,⟨Z3322,Z7308,Z3322,Z3322⟩⟩,⟨⟨Z531,Z4887,Z531,Z531⟩,⟨Z1577,(R Z5683 u117 117),Z1577,Z1577⟩,⟨Z2560,(R Z6636 u104 104),Z2560,Z2560⟩,⟨Z3591,(R Z7753 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z783 16),Z5256,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6831,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3825⟩⟩,⟨⟨⟨Z87,(R (R (R Z4297 u26 26) u90 90) u117 117),Z87,Z87⟩,⟨Z1104,(R (R Z5398 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2161,Z6202,Z2161,Z2161⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7087,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,Z5561,Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6468,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7372 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5716,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2631,Z6724,Z2631,Z2631⟩,Z3649⟩,⟨⟨Z859,(R Z5299 u117 117),Z859,Z859⟩,⟨(R u37 Z1876 37),Z6028,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2877 u117 117),Z6862,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3873⟩⟩,⟨⟨⟨Z164,Z4380,Z164,Z164⟩,⟨(R u7 Z1132 7),Z5420,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2226 107),Z6266,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3206 126),Z7145,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4792 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5603,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6524,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z649 u78 78),(R Z5146 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1723,Z5818,Z1723,Z1723⟩,⟨Z2658,Z6751,Z2658,Z2658⟩,Z3713⟩,⟨⟨Z926,(R (R Z5332 u26 26) u90 90),Z926,Z926⟩,⟨Z1937,(R Z6068 u95 95),Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6898,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4162 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5356 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6124,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6964,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4500 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1205 u56 56),Z5481,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2287 108),Z6390,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7248 u28 28) u95 95),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z493,Z4842,Z493,Z493⟩,⟨(R u126 Z1535 126),Z5658,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2486 108),(R Z6598 u95 95),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3528,(R (R Z7692 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z725 7),Z5216,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5957,Z1763,Z1763⟩,⟨Z2741,Z6806,Z2741,Z2741⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4256 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5376 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6178,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7054,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4646,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z5521,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z6438,Z2348,Z2348⟩,⟨Z3333,(R Z7322 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z546,(R (R (R Z5057 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨(R u16 Z1614 16),(R Z5689 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2584 u52 52),Z6652,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3609,(R (R Z7771 u95 95) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5990 u28 28),Z1831,Z1831⟩,⟨Z2837,Z6838,Z2837,Z2837⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4313,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R (R Z5403 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u108 Z2173 108),(R Z6216 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3191 62),(R Z7097 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4771,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1388 u95 95),Z5567,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2391 126),Z6490,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,(R Z7496 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z599,Z599⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5732,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2635 u52 52),Z6734,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3665⟩,⟨⟨(R Z885 u26 26),(R (R Z5315 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u37 (R Z1893 u5 5) 37),Z6034,(R u37 (R Z1893 u5 5) 37),(R u37 (R Z1893 u5 5) 37)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6882,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4404,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z5429,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2234 107),Z6292,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3210 126),Z7157,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4797 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,Z5611,Z1459,Z1459⟩,⟨(R u107 Z2434 107),(R Z6538 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3472,(R Z7583 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5181 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1734,(R Z5828 u117 117),Z1734,Z1734⟩,⟨(R u116 Z2694 116),Z6756,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3737⟩,⟨⟨Z938,(R (R (R Z5336 u26 26) u90 90) u117 117),Z938,Z938⟩,⟨(R (R Z1971 u101 101) u104 104),Z6076,(R (R Z1971 u101 101) u104 104),(R (R Z1971 u101 101) u104 104)⟩,⟨(R u121 Z2954 121),(R Z6912 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R (R Z5342 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1976 u104 104),Z6098,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6922 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4426,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5441,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6358,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3231,Z7181,Z3231,Z3231⟩⟩,⟨⟨Z436,Z4812,Z436,Z436⟩,⟨(R Z1471 u30 30),Z5632,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2440 107),(R Z6558 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3501,(R Z7594 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5196 u26 26) u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1744,Z5878,Z1744,Z1744⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6766,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4182 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R (R Z5362 u26 26) u90 90),Z1038,Z1038⟩,⟨Z2035,Z6138,Z2035,Z2035⟩,⟨(R u57 Z3029 57),(R Z6993 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4540 u117 117),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u120 Z1223 120),(R Z5495 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u37 Z2306 37),Z6406,(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7256 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4855 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1557,Z5665,Z1557,Z1557⟩,⟨(R u57 Z2518 57),(R Z6610 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7724 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5236,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R Z1787 u43 43),Z5964,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2789 62),Z6811,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R (R Z5390 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6188,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7060,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z334,Z4670,Z334,Z334⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨(R u62 Z2360 62),Z6452,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z7336,Z3353,Z3353⟩⟩,⟨⟨Z574,(R Z5071 u84 84),Z574,Z574⟩,⟨(R Z1654 u95 95),Z5701,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2596,Z6708,Z2596,Z2596⟩,Z3619⟩,⟨⟨(R u65 Z845 65),(R Z5273 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6002,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2849 u56 56),(R Z6845 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4340,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R (R Z5410 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6244,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3199 126),Z7121,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4784 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u95 95),Z5586,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2411,(R Z6500 u95 95),Z2411,Z2411⟩,⟨Z3425,(R Z7523 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z612,(R Z5114 u84 84),Z612,Z612⟩,⟨(R u65 Z1700 65),Z5742,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),Z6740,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3689⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u37 Z1925 37),Z6048,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u57 Z2940 57),Z6889,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R (R Z5347 u26 26) u90 90),Z969,Z969⟩,⟨(R u7 Z1986 7),Z6106,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z6927 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u5 5),Z4452,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6366 u95 95),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R Z3235 u64 64),(R Z7210 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z458 14),Z4825,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1490,(R Z5648 u117 117),Z1490,Z1490⟩,⟨(R u107 Z2446 107),(R Z6570 u95 95),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3512,(R Z7607 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5201 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1756,Z5910,Z1756,Z1756⟩,⟨(R u37 Z2722 37),Z6772,(R u37 Z2722 37),(R u37 Z2722 37)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4204,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u5 5),(R (R Z5367 u26 26) u90 90),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R Z2053 u56 56),(R Z6150 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7011 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨Z2325,(R Z6414 u95 95),Z2325,Z2325⟩,⟨Z3318,(R Z7267 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z523 107),Z4882,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1571,Z5670,Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z7741 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5247,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨(R u107 Z1796 107),Z5976,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6822,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4288 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R (R Z5395 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2145,(R Z6196 u28 28),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7083,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4716 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z5545,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6462,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3372,(R Z7355 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u108 Z581 108),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1658 u80 80),Z5712,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2613,Z6718,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u65 Z853 65),Z5292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),Z6018,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2858 120),(R (R Z6851 u95 95) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3864⟩⟩,⟨⟨⟨Z161,Z4368,Z161,Z161⟩,⟨Z1127,(R (R Z5417 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6254 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3203 126),(R Z7130 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4788 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5596,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2425,(R Z6514 u104 104),Z2425,Z2425⟩,⟨Z3443,Z7539,Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z5136 u84 84),Z644,Z644⟩,⟨Z1714,Z5768,Z1714,Z1714⟩,⟨Z2651,Z6747,Z2651,Z2651⟩,Z3707⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5327 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u37 Z1930 37),Z6057,(R u37 Z1930 37),(R u37 Z1930 37)⟩,⟨(R u57 Z2945 57),Z6893,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3985 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R (R Z5352 u26 26) u90 90),Z982,Z982⟩,⟨(R u37 (R u7 Z1993 7) 37),Z6118,(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6954 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4468,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1187,(R Z5460 u117 117),Z1187,Z1187⟩,⟨(R u108 Z2280 108),Z6376,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3260 u95 95),(R Z7233 u104 104),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z490 u90 90),Z4837,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1498,Z5655,Z1498,Z1498⟩,⟨(R u16 Z2469 16),(R (R Z6582 u95 95) u104 104),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3522,Z7636,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5206 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1760,Z5942,Z1760,Z1760⟩,⟨(R u37 Z2731 37),Z6798,(R u37 Z2731 37),(R u37 Z2731 37)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1073 u117 117),(R (R Z5372 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2083,Z6166,Z2083,Z2083⟩,⟨(R u121 Z3057 121),Z7046,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4630,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5516,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2345 u101 101),Z6424,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3323,Z7309,Z3323,Z3323⟩⟩,⟨⟨(R u107 Z535 107),Z4888,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1578,Z5685,Z1578,Z1578⟩,⟨(R Z2581 u52 52),Z6642,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3594,(R (R Z7760 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z811,Z5258,Z811,Z811⟩,⟨Z1819,Z5984,Z1819,Z1819⟩,⟨(R u126 Z2818 126),Z6832,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3830⟩⟩,⟨⟨⟨Z88,(R (R (R Z4298 u26 26) u90 90) u117 117),Z88,Z88⟩,⟨Z1105,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1105,Z1105⟩,⟨(R Z2162 u44 44),Z6206,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7088,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4755 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1375,(R Z5562 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R Z6474 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7378 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5725,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2632,(R Z6726 u104 104),Z2632,Z2632⟩,Z3651⟩,⟨⟨Z864,Z5302,Z864,Z864⟩,⟨(R u37 Z1879 37),Z6029,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6868,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨Z166,Z4392,Z166,Z166⟩,⟨(R u7 Z1135 7),Z5423,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2228 107),Z6268,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3207 126),(R Z7147 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4793 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1445 u84 84),(R Z5604 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2430,Z6532,Z2430,Z2430⟩,⟨Z3458,Z7571,Z3458,Z3458⟩⟩,⟨⟨(R Z650 u78 78),(R Z5156 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1724,(R Z5819 u117 117),Z1724,Z1724⟩,⟨Z2659,Z6753,Z2659,Z2659⟩,Z3715⟩,⟨⟨Z930,(R (R Z5333 u26 26) u90 90),Z930,Z930⟩,⟨Z1950,Z6070,Z1950,Z1950⟩,⟨(R u121 Z2951 121),Z6900,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4166 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5357 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R Z6130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6966 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u78 78),Z4510,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1206 u56 56),Z5483,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2294 108),Z6392,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3293 126),(R Z7249 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z496,(R Z4845 u117 117),Z496,Z496⟩,⟨(R u126 Z1541 126),(R Z5659 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6600 u95 95),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3531,(R Z7698 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z742 71),(R Z5218 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1764,Z5958,Z1764,Z1764⟩,⟨Z2772,Z6807,Z2772,Z2772⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4260 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5377 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6180,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7055,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4648,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1282 u90 90),Z5524,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2351 62),Z6440,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3339,Z7325,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z547 16),(R Z5059 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5692,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2585,(R Z6678 u104 104),Z2585,Z2585⟩,⟨Z3610,(R (R Z7777 u95 95) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z828 1),(R Z5264 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5992 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2838,(R (R Z6839 u28 28) u95 95),Z2838,Z2838⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4316,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1114,Z1114⟩,⟨(R u108 Z2177 108),Z6224,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7100,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u95 95),(R Z5568 u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2396 u78 78),Z6492,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3388,(R Z7512 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5734 u117 117),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2637 u52 52),Z6735,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3668⟩,⟨⟨Z887,(R (R Z5316 u26 26) u90 90),Z887,Z887⟩,⟨(R u37 (R Z1894 u5 5) 37),Z6036,(R u37 (R Z1894 u5 5) 37),(R u37 (R Z1894 u5 5) 37)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6884,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4405 u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),Z5431,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2241 107),Z6350,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7164 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4798 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R Z5613 u117 117),Z1461,Z1461⟩,⟨Z2435,(R Z6542 u28 28),Z2435,Z2435⟩,⟨Z3475,(R (R Z7588 u28 28) u95 95),Z3475,Z3475⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z5188 u84 84) u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1735,Z5831,Z1735,Z1735⟩,⟨(R u116 Z2695 116),Z6757,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3750⟩,⟨⟨Z940,(R (R Z5338 u26 26) u90 90),Z940,Z940⟩,⟨(R (R Z1972 u101 101) u104 104),(R Z6082 u104 104),(R (R Z1972 u101 101) u104 104),(R (R Z1972 u101 101) u104 104)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33453 ok33453)
