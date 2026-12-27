import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 8191048000041778364428) (lf 57349)) (node (lf 88859811120685952419553286) (lf 112160387203096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113813212455107) (lf 9371972910223507357750) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355938164705535279146) (lf 1130514567479771162) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 352267) (lf 954846693215076376) (lf 7969732112650693017622) (lf 352267)) (node (lf 11879702695) (lf 1008906378532012072) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1008916274808094792) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 138000521019440) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 15033491552) (lf 1071957877390688292) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 8265060173910305767468) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311307448473) (lf 9371981937213971415130) (lf 119311307448473) (lf 119311307448473)) (node (lf 3195139) (lf 738667307118723080) (lf 3195139) (lf 3195139))) (node (node (lf 1548429) (lf 1117004867103031372) (lf 882809992917844030) (lf 1548429)) (node (lf 5570617411) (lf 13691076684) (lf 5570617411) (lf 5570617411)) (node (lf 9371954918371161129118) (lf 1103489670241091596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 972870983906312200) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3309935) (lf 972878683977744396) (lf 1597573)) (node (lf 1333091880732508168) (lf 9371810764144247308312) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 59928551710733) (lf 8486421113790339317824) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 134701180829732) (lf 17114718439) (lf 17114718439))) (node (node (lf 139275) (lf 100064618266664) (lf 972878684648833046) (lf 139275)) (node (lf 35737416605713) (lf 1117012562409111592) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 954875278302806092) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130777) (lf 16443179088) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256524826167014998022) (lf 864791193073483830) (lf 882806693175001126) (lf 10256524826167014998022)) (node (lf 1581245) (lf 8486511174787770613804) (lf 1581245) (lf 1581245)) (node (lf 122610245066955) (lf 138003608412254) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 882786895388639240) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 1144030862041055243) (lf 122058139484230) (lf 12819095707)) (node (lf 112713432342723) (lf 125359358771296) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913040483) (lf 1103472078591655956) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 130854232637448) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 747678906701889556) (lf 4630585349)) (node (lf 24741897609229) (lf 8412724187497681911832) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8486511185782886891584) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1103486373450989606) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 136348502523944) (lf 855785094605422618) (lf 1302663)) (node (lf 450611) (lf 116559775957036) (lf 450611) (lf 450611)) (node (lf 135254830153938) (lf 1035940071595622476) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 1261056275853262868) (lf 900825487650652224) (lf 8191327237512327004198) (lf 1261056275853262868)) (node (lf 864796144030826654) (lf 116560447045686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305051) (lf 138000520839176) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 1071939182068416520) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 123152416636939) (lf 1071961172301447230) (lf 1335331)) (node (lf 8412634141899923931268) (lf 7527136373262611120182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789605) (lf 1130534358286712852) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 999910174259494920) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 94567060045835) (lf 81369229738004) (lf 319495)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395921) (lf 918844282260521032) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056371) (lf 134702523826218) (lf 2056371) (lf 2056371))) (node (node (lf 1450129) (lf 1144008871808172043) (lf 828755800930730020) (lf 1450129)) (node (lf 105015777091735) (lf 8043645201829859950636) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426767385) (lf 9371954912317672259668) (lf 66526426767385) (lf 66526426767385)) (node (lf 9445881521099734106334) (lf 138003608223814) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404368998033136959498) (lf 1035937874518523976) (lf 972870983906623530) (lf 10404368998033136959498)) (node (lf 141300197744825) (lf 136352327729216) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913288357382577569822) (lf 138003608223752) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 90164651393032) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 1144050653854679160) (lf 1071975465952673872) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 8412634131997808754742) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720846502) (lf 134700241387542) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 666609715362562060) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548869) (lf 3408231) (lf 828753600296828940) (lf 548869)) (node (lf 127005875364007) (lf 125354526933016) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 9372062982216054931510) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 1130534358689366042) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 1026904286984699928) (lf 747680006884605974) (lf 1400971)) (node (lf 12819226795) (lf 1144019866924613672) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1026930673317609544) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 138000521101360) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243006692703223812) (lf 15436144742) (lf 90165322760228) (lf 1243006692703223812)) (node (lf 1116998273120780440) (lf 9371864818334892130348) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9150593986187708924056) (lf 9371972933313251541088) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3416479) (lf 101164465094664) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 981901273039798283) (lf 972881985465417790) (lf 1302559)) (node (lf 15235326147) (lf 123159530176596) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 1130514566540247052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 96761721257992) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3424627) (lf 972854491232124940) (lf 1597575)) (node (lf 7181017131) (lf 8412616101106624823320) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939107644646129676) (lf 8043735284817523802176) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 134701180911652) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 112159246352424) (lf 882787995034877974) (lf 385055)) (node (lf 11215908654132681342992) (lf 123152416636968) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 8412697194487219961932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303956054201) (lf 134705074077790) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 100615582834835) (lf 954863185621057590) (lf 972878685722574886) (lf 100615582834835)) (node (lf 4362592287) (lf 1026915280154820652) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956933029675210) (lf 134700106678280) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162383) (lf 972858889278226440) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 1026940571136852058) (lf 999910180299456586) (lf 14966841503)) (node (lf 125908377182403) (lf 139653010145376) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103475377126588436) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 999903577189629960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3473789) (lf 792714903646765076) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 8486529178191163850776) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731147) (lf 1026926275271098432) (lf 7449731147) (lf 7449731147)) (node (lf 13651122103079349665842) (lf 134701315047462) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 819749699509993516) (lf 999900282681540634) (lf 1695903)) (node (lf 1499191) (lf 126455380754476) (lf 1499191) (lf 1499191)) (node (lf 135254830153878) (lf 1144026463994724428) (lf 135254830153878) (lf 135254830153878)) (node (lf 1153058959936684220) (lf 138001863278660) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 119307280507029) (lf 981890277923356683) (lf 855785095679164458) (lf 119307280507029)) (node (lf 9371810785588483047582) (lf 126456051843126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 138001460477960) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 101165404733448) (lf 3490073) (lf 3490073))) (node (node (lf 11208532131) (lf 1144037459715145824) (lf 909834882237677636) (lf 11208532131)) (node (lf 56630151028807) (lf 8486367065097252634678) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 1103473178237517846) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178833) (lf 999917870841004040) (lf 3178833) (lf 3178833)))) (node (node (node (lf 22541129293829) (lf 139647037456395) (lf 909808493958610964) (lf 22541129293829)) (node (lf 1433647) (lf 13422362664) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 8265096218100487585864) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 138000118366250) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 12886007872) (lf 7969759141945038684196) (lf 1812127763)) (node (lf 105015642841239) (lf 864785693569187884) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 9371981933915436531796) (lf 16711885013) (lf 16711885013)) (node (lf 17249067257) (lf 138002265931850) (lf 17249067257) (lf 17249067257))) (node (node (lf 981871590588432522) (lf 1117002667811340360) (lf 972878686393663536) (lf 981871590588432522)) (node (lf 12953559225) (lf 119860189937736) (lf 12953559225) (lf 12953559225)) (node (lf 15101321423) (lf 1130484879725854732) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 792724797103849480) (lf 3522857) (lf 3522857))) (node (node (lf 125355869642914) (lf 94568200896536) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 8265096208204882935862) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040039) (lf 1103512760656707606) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 8191020978444014092300) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7969759128750899150860) (lf 286739)) (node (lf 1035927981531652230) (lf 139648178307096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 8265042170506912530496) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315497005) (lf 1130496975964553252) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 1143997877296545816) (lf 7969759134248457289750) (lf 9887797105876965343236)) (node (lf 16040583343) (lf 1117004865827602472) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 9371981927318366765128) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 134702926594110) (lf 2023655) (lf 2023655))) (node (node (lf 14295408787) (lf 1138794) (lf 828755801064947750) (lf 14295408787)) (node (lf 4228276251) (lf 954857686116761644) (lf 4228276251) (lf 4228276251)) (node (lf 52232909840411) (lf 1144037459111002208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 972854491231649800) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 1026937272601968724) (lf 909834889216999492) (lf 4228112407)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 1103503963892465676) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473723) (lf 1071953475719790600) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335443) (lf 3408249) (lf 6493929535256949604372) (lf 1335443)) (node (lf 783720904639398026) (lf 7822338305145354944536) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 9150539929242110165056) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105583) (lf 1103512761596231716) (lf 2105583) (lf 2105583))) (node (node (lf 1187979) (lf 119855827861544) (lf 972859988790263830) (lf 1187979)) (node (lf 11879702701) (lf 1144040757645852712) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 9371927886321861476428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056411) (lf 1103489673596534846) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 855775193363628070) (lf 12282159251)) (node (lf 8523341879) (lf 9150620983040286703660) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 137999044263944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293455) (lf 747680004065902600) (lf 3293455) (lf 3293455))) (node (node (lf 1253521) (lf 119856096428122) (lf 130854232637520) (lf 1253521)) (node (lf 125908377215173) (lf 139653278580836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1035953273856082082) (lf 138001058529300) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 999906875724562440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 101165002522644) (lf 11074117765)) (node (lf 97318390292621) (lf 9372062965723380514840) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9371981922920320254016) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 134701315129382) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 954857688331354156) (lf 84667764621338) (lf 1140957193)) (node (lf 65425170161703) (lf 7084369473998944649260) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 8486484175180238897236) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640382) (lf 1103512763743715396) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416393365) (lf 1116998269764829248) (lf 999900283755282474) (lf 12416393365)) (node (lf 21475369022) (lf 109964048269376) (lf 21475369022) (lf 21475369022)) (node (lf 1810645) (lf 16844898312) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 999883785980035080) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 1144039658134208523) (lf 8781623064364780814404) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 7822320307239519846454) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65427854647335) (lf 1130500273559961622) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 5682263784414951669772) (lf 3375445) (lf 3375445)))) (node (node (node (lf 40133852274697) (lf 10201686040) (lf 7010456384819777716246) (lf 40133852274697)) (node (lf 7449485359) (lf 15033172008) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 9150539933640156676168) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 1130525563669954602) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 13691314252) (lf 7453277329477995986980) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 8412724223781565628506) (lf 15101272217) (lf 15101272217)) (node (lf 2105593) (lf 134704670638160) (lf 2105593) (lf 2105593))) (node (node (lf 1810587) (lf 981896874993221643) (lf 7969849220534656024624) (lf 1810587)) (node (lf 17248559289) (lf 13422641224) (lf 17248559289) (lf 17248559289)) (node (lf 140202833862815) (lf 1103473177566429196) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309867) (lf 91264834125832) (lf 3309867) (lf 3309867))) (node (node (lf 125355869642884) (lf 8264916047727113371672) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 1876169) (lf 1130494776270176282) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 6493929530858903093260) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3506539) (lf 882806691430170636) (lf 1106053)) (node (lf 26940786663433) (lf 7822284261949826400280) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291535) (lf 138001058660388) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 94567328481320) (lf 855785094336987158) (lf 11610988677)) (node (lf 35737416622125) (lf 116555346772008) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400518164) (lf 8043735291414593568844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 16845832262) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1237015) (lf 17046683655) (lf 792724798580326438) (lf 1237015)) (node (lf 172627486720026) (lf 8486484153190006341676) (lf 172627486720026) (lf 172627486720026)) (node (lf 12765570287955624935450) (lf 1144039658134257764) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260681) (lf 747678904554258440) (lf 3260681) (lf 3260681))) (node (node (lf 1302679) (lf 116557561544788) (lf 1071964475802632260) (lf 1302679)) (node (lf 55531042054213) (lf 126458467762266) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305049) (lf 1103464382010146836) (lf 15101305049) (lf 15101305049)) (node (lf 3309887) (lf 111063023042568) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1089541) (lf 3506553) (lf 693635711173345300) (lf 1089541)) (node (lf 95668988559498) (lf 954846691000483864) (lf 95668988559498) (lf 95668988559498)) (node (lf 990904631520952460) (lf 8486484164185122619456) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974965) (lf 1103478676869480486) (lf 974965) (lf 974965))) (node (node (lf 1695889) (lf 125353654517800) (lf 828752501724708890) (lf 1695889)) (node (lf 11879686289) (lf 100067101294636) (lf 11879686289) (lf 11879686289)) (node (lf 14967054487) (lf 9371954907919625748556) (lf 14967054487) (lf 14967054487)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 13745439023113) (lf 1035927978913873974) (lf 91264834388006) (lf 13745439023113)) (node (lf 140200686117039) (lf 9372062976718496792620) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241869901) (lf 137999849668616) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 82468069883912) (lf 3227925) (lf 3227925))) (node (node (lf 1843345) (lf 1026943869403299936) (lf 882809985267433534) (lf 1843345)) (node (lf 125907840311429) (lf 16643981418) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604253569890156580) (lf 137998641971220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 118753161953288) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 855765297758978068) (lf 13221798021)) (node (lf 97318390243469) (lf 981879282806915112) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 7822338331533634011208) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 94565113888779) (lf 7010510435711887654948) (lf 5435957257)) (node (lf 105015777091763) (lf 819749697295401004) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865689) (lf 8412724220483030745172) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 16844980294) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 972878684850667668) (lf 954873081225707592) (lf 7453367404769078444074) (lf 972878684850667668)) (node (lf 106115691421873) (lf 123158187999296) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701903) (lf 16844980232) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211559) (lf 792723697592205320) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 1144040757645852683) (lf 130849266335814) (lf 15235113123)) (node (lf 48933166964805) (lf 9150485880549023481910) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007335) (lf 1103489670912180246) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 6493920523659648335884) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605864921497911300) (lf 900803497418096664) (lf 6272631657866327261206) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 16643981352) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 9150566955237920948296) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 1103486374122078256) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 14227767307) (lf 101166076182564) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9150485875051465343020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 9371954915616207143002) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105537) (lf 1103512765488545886) (lf 2105537) (lf 2105537))) (node (node (lf 14832328845) (lf 1035940073810214988) (lf 972874282441424944) (lf 14832328845)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1103478675124649996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522861) (lf 792726996127137800) (lf 3522861) (lf 3522861))) (node (node (lf 56628540137507) (lf 9371720692151699734552) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 8486511180285328752694) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084331) (lf 138001058578458) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539297) (lf 6272586616372495335436) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3506533) (lf 8781343810401557757964) (lf 90117)) (node (lf 88859811120685952352403462) (lf 116558433779736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 9150620988537844842550) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355929156955920744490) (lf 137999044706330) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 614411) (lf 981868290710913048) (lf 6494001593950499291158) (lf 614411)) (node (lf 12819243183) (lf 1144014369366392872) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 9150593976835685220424) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1103492971191943216) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 15033524320) (lf 7969849213937586257956) (lf 1220629)) (node (lf 136902151184537) (lf 8412634126500250615852) (lf 136902151184537) (lf 136902151184537)) (node (lf 136903762026649) (lf 9372063002007264231514) (lf 136903762026649) (lf 136903762026649)) (node (lf 3252619) (lf 747674506507681800) (lf 3252619) (lf 3252619))) (node (node (lf 1810573) (lf 1144026463994478603) (lf 104465953243198) (lf 1810573)) (node (lf 6644359235) (lf 136353133035596) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 134699570216972) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 101166881308680) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1138823) (lf 3342703) (lf 1071957875780075532) (lf 1138823)) (node (lf 1333091880732491784) (lf 7527172385566955733016) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535388872717) (lf 918839884214009920) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 137999715713060) (lf 16040911055) (lf 16040911055))) (node (node (lf 253969) (lf 100059182333963) (lf 1071957876451164182) (lf 253969)) (node (lf 35737416572945) (lf 1144034160575987752) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237781) (lf 9150539935839179931724) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130745) (lf 16845832272) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256632912558071889926) (lf 900819990092513334) (lf 101166210400294) (lf 10256632912558071889926)) (node (lf 1548461) (lf 1008900881645305900) (lf 1548461) (lf 1548461)) (node (lf 122610245066907) (lf 134699569741832) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 81368558239752) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 130854232637510) (lf 14966579355)) (node (lf 117111478853827) (lf 126458870415456) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 1130493676355878932) (lf 7181475939) (lf 7181475939)) (node (lf 3506497) (lf 882809985133166600) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3391869) (lf 747678907372978196) (lf 1409392645)) (node (lf 26941055082509) (lf 8486511163792654336024) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1008911876761583680) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1130507971215212582) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 136348770959400) (lf 101165405093914) (lf 1433735)) (node (lf 12282388643) (lf 119858310889516) (lf 12282388643) (lf 12282388643)) (node (lf 122060287918230) (lf 9150621000632472748108) (lf 122060287918230) (lf 122060287918230)) (node (lf 2007261) (lf 1130534361105285182) (lf 2007261) (lf 2007261))) (node (node (lf 1261056275853246472) (lf 900825487919087680) (lf 828759099868315690) (lf 1261056275853246472)) (node (lf 1144019871287656622) (lf 119858981978166) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14832853205) (lf 16443179016) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 738675003700232200) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 123154631311456) (lf 107757508804676) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 7822284278442500816950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 1130488178931875862) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 118753162035208) (lf 3391821) (lf 3391821)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 972858889278636052) (lf 581639)) (node (lf 846773498580123788) (lf 1144008871808172072) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750363153) (lf 9150503904843137646664) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 138001058709546) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 12214919222) (lf 7010528450110397169700) (lf 1204243)) (node (lf 101717107859607) (lf 8265006130714777223212) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210304249880) (lf 1026937270387376212) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445881521099734106302) (lf 134706147213382) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671579283) (lf 109960223342664) (lf 855785096081817648) (lf 10671579283)) (node (lf 12953575601) (lf 139650862661696) (lf 12953575601) (lf 12953575601)) (node (lf 15101321435) (lf 134706147213320) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 909817289648668680) (lf 3408169) (lf 3408169))) (node (node (lf 125905692565667) (lf 10200875032) (lf 8781650096957661364312) (lf 125905692565667)) (node (lf 48933703852101) (lf 918834386655871030) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 137998776270870) (lf 1892581) (lf 1892581)) (node (lf 3473755) (lf 7453151215494289850380) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 747674508655378444) (lf 155659)) (node (lf 819750800901554310) (lf 126454038577176) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 7527172407557188288576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 1103473179177041956) (lf 7315742765) (lf 7315742765))) (node (node (lf 1663115) (lf 1035911486239457304) (lf 7969741119849947774998) (lf 1663115)) (node (lf 16040452267) (lf 981894675969933352) (lf 16040452267) (lf 16040452267)) (node (lf 51132995625029) (lf 9150611991234194735176) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114783975) (lf 1103503966308384816) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 15435874315) (lf 972867685371658276) (lf 10182981044251920580612)) (node (lf 136351858475160) (lf 8043735273822407524396) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 9150621011627589025888) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 882782497342062600) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 981901276328181844) (lf 999903583229689918) (lf 2080595991)) (node (lf 14161633475) (lf 125358553464916) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348696) (lf 134699570298892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 909823886718533640) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3473779) (lf 8781559983183671934988) (lf 1204363)) (node (lf 7181033515) (lf 900803495471939608) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114897932) (lf 8265096213702441074752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452495) (lf 1103500666968145956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 112159514787880) (lf 882787995705966614) (lf 647199)) (node (lf 11215908654132681310224) (lf 1117015860944044072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 8486484170782192386124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16711884985) (lf 138003608961118) (lf 16711884985) (lf 16711884985))) (node (node (lf 10268893331) (lf 954863185889493046) (lf 999900283486847014) (lf 10268893331)) (node (lf 8523358271) (lf 9150611975841031946284) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956933029675162) (lf 137998641561608) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211535) (lf 999880487445102600) (lf 3211535) (lf 3211535))) (node (node (lf 1302681) (lf 1035947770123173978) (lf 1071967774337515594) (lf 1302681)) (node (lf 117111747322053) (lf 126459138850916) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 107756837699592) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 7969786154746709934100) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 9371972893730832941080) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 9371972915721065496640) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 137999849930790) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 900814492534374444) (lf 1071957876719599642) (lf 1695919)) (node (lf 34638307680295) (lf 11543593004) (lf 34638307680295) (lf 34638307680295)) (node (lf 135254830104726) (lf 9372062994310682837068) (lf 135254830104726) (lf 135254830104726)) (node (lf 2089087) (lf 1103500669115629636) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 1008911878707740736) (lf 909828291207708714) (lf 12416393367)) (node (lf 1144019320927797406) (lf 12214681654) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305037) (lf 134703328296968) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 882790193923571720) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 1035953267681312868) (lf 972885277557784644) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 864791191127326774) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 56631493189671) (lf 1130494776001740822) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211601) (lf 1071975465952673800) (lf 3211601) (lf 3211601)))) (node (node (node (lf 22541666164741) (lf 83571943735320) (lf 972858889278717972) (lf 22541666164741)) (node (lf 3288719403) (lf 13690830888) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 8412670170690432434248) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1130514568553513002) (lf 991349) (lf 991349))) (node (node (lf 3422740499) (lf 12885426187) (lf 828759099465662500) (lf 3422740499)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 1117009263874359380) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 1130525565817438282) (lf 2105599) (lf 2105599))) (node (node (lf 1269909) (lf 1117002668079775816) (lf 999900284157935664) (lf 1269909)) (node (lf 12953559217) (lf 123158724870216) (lf 12953559217) (lf 12953559217)) (node (lf 17114603743) (lf 1130488178260787212) (lf 17114603743) (lf 17114603743)) (node (lf 3162411) (lf 101166210138120) (lf 3162411) (lf 3162411))) (node (node (lf 1026915284114751620) (lf 7084324427007554584600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473106039078920) (lf 8412670160794827784246) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892553) (lf 1130534358420930582) (lf 1892553) (lf 1892553)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 792710505600253964) (lf 548883)) (node (lf 8486322024707295297670) (lf 7084369463003828371480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8486403099391829803072) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1103478676735262756) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 1143997876691730443) (lf 792716002487304214) (lf 81000834017446539126980612)) (node (lf 8781505959783715651750) (lf 1144026463994478632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1117002666804592712) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 138001461477438) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295441557) (lf 16644104312) (lf 7231889380094826070054) (lf 14295441557)) (node (lf 4228210715) (lf 9150539918246993887276) (lf 4228210715) (lf 4228210715)) (node (lf 50033349713947) (lf 9372063005305799114848) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 1071933684510195720) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 1035944471588290644) (lf 107764488208452) (lf 6375596055)) (node (lf 55530505150531) (lf 139652204838996) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212121) (lf 1130525561656688652) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506491) (lf 104465953177608) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3424633) (lf 828744804740546580) (lf 1597587)) (node (lf 783720904639398026) (lf 8265096191712208519192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027460) (lf 9371900858127027437632) (lf 120960038027460) (lf 120960038027460)) (node (lf 1958065) (lf 1130534359360454692) (lf 1958065) (lf 1958065))) (node (node (lf 1187975) (lf 119856096297000) (lf 972859988790345750) (lf 1187975)) (node (lf 12953460911) (lf 136347495776296) (lf 12953460911) (lf 12953460911)) (node (lf 14967054547) (lf 8412724216084984234060) (lf 14967054547) (lf 14967054547)) (node (lf 893021) (lf 1130511271360757822) (lf 893021) (lf 893021))) (node (node (lf 12282224791) (lf 1008906381418037302) (lf 882796791127900198) (lf 12282224791)) (node (lf 96114251527134608588390430) (lf 9371981911925203976236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810525) (lf 134701180551176) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 792716001010696200) (lf 3326223) (lf 3326223))) (node (node (lf 1581209) (lf 1144034161180262490) (lf 999917876880851032) (lf 1581209)) (node (lf 117111478853765) (lf 15435907174) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1103486372243030036) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1071964470836232200) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 972878684514615316) (lf 13221601413)) (node (lf 103915460059301) (lf 11543085096) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 1116998268758081600) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 137999850012710) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 972862187813519386) (lf 3288473613)) (node (lf 65424633159703) (lf 7379517379178834346028) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 981901274113589332) (lf 53332287332377) (lf 53332287332377)) (node (lf 1720444884563509310) (lf 1130534361507938372) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14563877013) (lf 1116998270033264704) (lf 1071957877793341482) (lf 14563877013)) (node (lf 175926223028272) (lf 112163071557696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810637) (lf 134703730999304) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 1071941381091704840) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 126452897759334) (lf 111056043720774) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 8043681236124437119030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219142) (lf 134702523662358) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 6051198665889813790732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 819738704125280280) (lf 693636810684973078) (lf 40134926082057)) (node (lf 3154468903) (lf 15301640232) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 9371900862525073948744) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 1130534359763107882) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 13690830859) (lf 792723699739787300) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8043681230626878980140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 8486511200076538052698) (lf 16711885001) (lf 16711885001)) (node (lf 17249018081) (lf 134705073340496) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094669) (lf 981896878281670732) (lf 882802288686039088) (lf 10403094669)) (node (lf 17248559281) (lf 136352864600136) (lf 17248559281) (lf 17248559281)) (node (lf 14967070927) (lf 1130494775330652172) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 972868784883023880) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 8412490000317058220056) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 9150566945342316298294) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711983305) (lf 1130496975293464602) (lf 16711983305) (lf 16711983305)) (node (lf 3440993) (lf 675616914617319436) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 101164465569804) (lf 1138821)) (node (lf 26940786647049) (lf 8265006119719660945432) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132458688581) (lf 8043699256020504772672) (lf 51132458688581) (lf 51132458688581)) (node (lf 13503516619794991923246) (lf 1103486373316771876) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758472325) (lf 1105960) (lf 101165136658454) (lf 13758472325)) (node (lf 35737416622121) (lf 1117009263874179112) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307161204) (lf 134703731900490) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238247673875) (lf 17046757502) (lf 792724799251415078) (lf 30238247673875)) (node (lf 172627486654490) (lf 981879283881033772) (lf 172627486654490) (lf 172627486654490)) (node (lf 12765561280206010400794) (lf 9372063007504822370404) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293449) (lf 792714901499052040) (lf 3293449) (lf 3293449))) (node (node (lf 1564831) (lf 1117009264881107028) (lf 111063023042630) (lf 1564831)) (node (lf 55531042086981) (lf 14630600794) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821465) (lf 1130485979774369812) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 12348686344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3539321) (lf 738671707447132180) (lf 872488965)) (node (lf 1417261) (lf 9150539907251877609496) (lf 1417261) (lf 1417261)) (node (lf 120960037978252) (lf 9150566950839874437184) (lf 120960037978252) (lf 120960037978252)) (node (lf 958515) (lf 1130500274633703462) (lf 958515) (lf 958515))) (node (node (lf 1302667) (lf 126452897726504) (lf 828753601236353050) (lf 1302667)) (node (lf 12953460881) (lf 105564659515436) (lf 12953460881) (lf 12953460881)) (node (lf 16577667223) (lf 1026932872340865100) (lf 16577667223) (lf 16577667223)) (node (lf 2056381) (lf 134702925742142) (lf 2056381) (lf 2056381))) (node (node (lf 48929945346069) (lf 100064887128118) (lf 972868784883286054) (lf 48929945346069)) (node (lf 140200686117023) (lf 105565330604086) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 134701583253512) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 82468740972552) (lf 3162391) (lf 3162391))) (node (node (lf 1843393) (lf 1026943869671735392) (lf 7969876249829001691198) (lf 1843393)) (node (lf 125908377182341) (lf 17046683754) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 1130514567077117972) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424585) (lf 122052099489800) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 3539327) (lf 882786895523250196) (lf 1105927)) (node (lf 103915728511117) (lf 1008900880973791272) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 8043699260418551283784) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 94567328989228) (lf 747687702794911780) (lf 5436219409)) (node (lf 101717107957927) (lf 7379562415175108132908) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 8486511196778003169364) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 134704670638150) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 954873081494143048) (lf 7969876238833885413418) (lf 1269787)) (node (lf 12953575613) (lf 125357211287616) (lf 12953575613) (lf 12953575613)) (node (lf 69825498701855) (lf 134704670638088) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 101166075904008) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 136348770959466) (lf 999917870841004102) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 134700241305622) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 828743704692031500) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014209030) (lf 900803497686532120) (lf 6493992586751244533782) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 17046683688) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 9371927884122838220872) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 1130507971886301232) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 14630838362) (lf 101166076264484) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 9371846803936382615596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 9150612001129799385178) (lf 136904298930389) (lf 136904298930389)) (node (lf 17248821441) (lf 1130534363252768862) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220749) (lf 112157300195339) (lf 999895880608301104) (lf 1220749)) (node (lf 5033730115) (lf 123158993305676) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612319) (lf 1130500272888872972) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178801) (lf 101166478606344) (lf 3178801) (lf 3178801))) (node (node (lf 56628540203047) (lf 100065759117336) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 1130507970409906202) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 7010456379322219577356) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 738667309400621068) (lf 155653)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410282221763) (lf 9371981917422762115126) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355938164155175485482) (lf 1130522264061280282) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155211) (lf 1008889888475185176) (lf 828753600967917590) (lf 1155211)) (node (lf 16040468655) (lf 954868679756480552) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 1130514568956166192) (lf 17114800375) (lf 17114800375))) (node (node (lf 46730922074131) (lf 15301640203) (lf 882795691616272420) (lf 46730922074131)) (node (lf 105565532897432) (lf 918828889097732140) (lf 105565532897432) (lf 105565532897432)) (node (lf 136904298930377) (lf 1026943867457142880) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 765688905285599240) (lf 3318163) (lf 3318163))) (node (node (lf 12684796045) (lf 1144026464867303500) (lf 909831590682116158) (lf 12684796045)) (node (lf 13624713411) (lf 139651667968076) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 137998105100300) (lf 53332690051161) (lf 53332690051161)) (node (lf 3359031) (lf 855780690384781320) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3482023) (lf 909804095509413900) (lf 1204359)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 9150503900445091135552) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1103492970386636836) (lf 16040911023) (lf 16040911023))) (node (node (lf 253963) (lf 109960223064104) (lf 855766397270605846) (lf 253963)) (node (lf 91880723694654925561987088) (lf 1026943867054456872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 9371900864724097204300) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018073) (lf 134704671424600) (lf 17249018073) (lf 17249018073))) (node (node (lf 10256632915856673923078) (lf 900819990360948790) (lf 909828290939273254) (lf 10256632915856673923078)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 137998104625160) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 909808493555515400) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 111063023091786) (lf 12819095703)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 1103473178103300116) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 104458302767112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 7969741118750436147220) (lf 2483134469)) (node (lf 59926672416805) (lf 1008889886529028120) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 9150593972437638709312) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 1103489671985922086) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 11543085067) (lf 101165405175834) (lf 1695879)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621060246) (lf 9371981929517390020684) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2007229) (lf 134703328313412) (lf 2007229) (lf 2007229))) (node (node (lf 10268893333) (lf 954868683179196480) (lf 7453277332776530870314) (lf 10268893333)) (node (lf 1144019871287656606) (lf 123157516910646) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832853197) (lf 16845832200) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 747682203089190920) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 1117015861950873696) (lf 972885277557702724) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8043645207327418089526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 1103472078725873686) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 122052099571720) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1237127) (lf 112159246352395) (lf 999880487445512212) (lf 1237127)) (node (lf 846771849111306380) (lf 12214255656) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 9371864833728054919240) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 1130507971483648042) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 12214255627) (lf 765702101304426532) (lf 1543675923)) (node (lf 135802102669479) (lf 8412580083304722071596) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 9150611997831264501844) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099733975230) (lf 138004682096710) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14698143899) (lf 109958276907019) (lf 101166881488944) (lf 14698143899)) (node (lf 17248559295) (lf 112163608428616) (lf 17248559295) (lf 17248559295)) (node (lf 123710025195727) (lf 138004682096648) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 90165322481672) (lf 3424553) (lf 3424553))) (node (node (lf 125905692565637) (lf 864774695634141208) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 9150503894947532996662) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999717) (lf 1103500666028621846) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 666609716033650700) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 7453232280287582666764) (lf 286731)) (node (lf 1035923583015338118) (lf 10201415704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 7822320312737077985344) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 1130494776941264932) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 83571944275992) (lf 6494019608349008805910) (lf 1155085)) (node (lf 12819226791) (lf 109958276907048) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1035937872572366920) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 1130525564072607792) (lf 2089207) (lf 2089207))) (node (node (lf 1243039678253408260) (lf 15436177510) (lf 972867685371740196) (lf 1243039678253408260)) (node (lf 1116998273120780440) (lf 8265096202707324796972) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52233044189259) (lf 9371981940512506298464) (lf 52233044189259) (lf 52233044189259)) (node (lf 3514795) (lf 76970511663112) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 1008922873824018516) (lf 1071961177267748926) (lf 4228112411)) (node (lf 15235375299) (lf 126458065109076) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348688) (lf 137998105182220) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 96762392346632) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3252619) (lf 6051207677487115059220) (lf 1335435)) (node (lf 7181000739) (lf 9150485864056349065240) (lf 7181000739) (lf 7181000739)) (node (lf 121509793849541) (lf 8412670166292385923136) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773452463) (lf 1103503965503078436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 116557292929064) (lf 909809593067552790) (lf 647215)) (node (lf 11215908654132547092496) (lf 1144037459110920232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 981896876067078220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 134706147819630) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282175639) (lf 981884783385329718) (lf 1071957877524906022) (lf 12282175639)) (node (lf 69823350956087) (lf 9371972904725949218860) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029609626) (lf 134700240912392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244303) (lf 1071938082556772360) (lf 3244303) (lf 3244303))) (node (node (lf 1581215) (lf 1035947770391609434) (lf 118759604551760) (lf 1581215)) (node (lf 125907840344261) (lf 15301689444) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 107757508788232) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 855785094202769428) (lf 4630814725)) (node (lf 97318390292645) (lf 9371981900930087698456) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1035933474525855808) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1103492970520854566) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 900814492802809900) (lf 8191210137324945391642) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 136350985551916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 8265123246295321624660) (lf 1777753) (lf 1777753)) (node (lf 69826438225983) (lf 1130522266879852612) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563877015) (lf 1008911876090232843) (lf 101166478917674) (lf 14563877015)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 138001863180296) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 84667093172232) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 1035953267949748324) (lf 999906875724660804) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 9150449851752004452406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780391) (lf 1130496975025029142) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244369) (lf 1071978764487606280) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852209157) (lf 774702707851493400) (lf 999880487445594132) (lf 40133852209157)) (node (lf 3288719399) (lf 14227767336) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 8486457146985404858440) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958565) (lf 138000118448170) (lf 958565) (lf 958565))) (node (node (lf 5570224147) (lf 13422878792) (lf 7010555471708161441828) (lf 5570224147)) (node (lf 135802505322663) (lf 9371810775139363586092) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 1144030862041235540) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 1103512764146368586) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269901) (lf 1144024265575612488) (lf 1071957878195994672) (lf 1269901)) (node (lf 12953526449) (lf 125357748158536) (lf 12953526449) (lf 12953526449)) (node (lf 15101321375) (lf 1103472078054785036) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 882796790993436680) (lf 3195179) (lf 3195179))) (node (node (lf 125355399856260) (lf 7379472332187444281368) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270277) (lf 8486457137089800208438) (lf 14564270277) (lf 14564270277)) (node (lf 16711999689) (lf 1103472078994309146) (lf 16711999689) (lf 16711999689)) (node (lf 3342687) (lf 6051207673089068548108) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 7969786150348663422988) (lf 548899)) (node (lf 26940786663461) (lf 9371765728147973521432) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 9150485886046581620800) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 1130500274499485732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11611021453) (lf 94560953106439) (lf 792716003158392854) (lf 11611021453)) (node (lf 1450033) (lf 1026937269984591912) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1144024264971468872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 134703329247300) (lf 2023607) (lf 2023607))) (node (node (lf 14295408773) (lf 16643981323) (lf 765703201487142950) (lf 14295408773)) (node (lf 3422904347) (lf 9371900847131911159852) (lf 3422904347) (lf 3422904347)) (node (lf 12765570287955625001034) (lf 9371981942711529554020) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211529) (lf 675621309442588680) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 1035944471856726100) (lf 972885284000301124) (lf 6375858207)) (node (lf 46734412161093) (lf 123159932829786) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 1103512759985618956) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 107764488110088) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3449251) (lf 675621312663830548) (lf 1597603)) (node (lf 95669055742090) (lf 8412670144302153367576) (lf 95669055742090) (lf 95669055742090)) (node (lf 990904631520952460) (lf 8265123235300205346880) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105521) (lf 1103475378334548006) (lf 2105521) (lf 2105521))) (node (node (lf 1302673) (lf 123154362794024) (lf 6272631660065350516762) (lf 1302673)) (node (lf 106114751766673) (lf 139646433312808) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352151) (lf 1008918473831350348) (lf 14564352151) (lf 14564352151)) (node (lf 208914994790492) (lf 134702925660222) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 6715326495144419672198) (lf 1026920779659116598) (lf 7969876236634862157862) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 1116987273641803820) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321755) (lf 137999715434504) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 101165136265224) (lf 3178773) (lf 3178773))) (node (node (lf 1843353) (lf 1144034160575987723) (lf 1071975470918910040) (lf 1843353)) (node (lf 125908377247941) (lf 136354877866086) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 1130507970007253012) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 111055641034760) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 999900282278887444) (lf 11074183301)) (node (lf 95119232770189) (lf 864785690750451752) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1144019866924957760) (lf 16040845519) (lf 16040845519)) (node (lf 2056439) (lf 1103500667102363686) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1035922481355735084) (lf 6272640672762163413028) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 7527091331768779194412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 9150566961834990714964) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884026638398) (lf 138002265882694) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 119309428007061) (lf 1144019867529101376) (lf 7969849217236121141290) (lf 119309428007061)) (node (lf 21475369008) (lf 116561118134336) (lf 21475369008) (lf 21475369008)) (node (lf 1826911) (lf 138002265882632) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 747687700647411720) (lf 3227941) (lf 3227941))) (node (node (lf 15235080355) (lf 1117019160485757030) (lf 972888576092618822) (lf 15235080355)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 13208400242012121219110) (lf 138001058545686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 6124985642184786214924) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79790579942186610048679940) (lf 819738704393715736) (lf 8191048005539336503318) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 15435874344) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 8412697192288196706376) (lf 1745107) (lf 1745107)) (node (lf 2007253) (lf 134702523875376) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 13691347020) (lf 7969786163542802956324) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 8265042159511796252716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564270233) (lf 1008926170412744794) (lf 14564270233) (lf 14564270233)) (node (lf 17249018049) (lf 138003608223824) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684845205) (lf 1008918475777507404) (lf 7969876242132420296752) (lf 12684845205)) (node (lf 9445602264933595545776) (lf 139651399532616) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587355) (lf 1103475376589717516) (lf 17114587355) (lf 17114587355)) (node (lf 3391789) (lf 999890383049900040) (lf 3391789) (lf 3391789))) (node (node (lf 30239724216359) (lf 8486276976612030644248) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9371927874227233570870) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040009) (lf 1130500273828397082) (lf 2040009) (lf 2040009)) (node (lf 3490145) (lf 675616915288408076) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3244399) (lf 909828289194442764) (lf 1204357)) (node (lf 1333091880732508196) (lf 8412580072309605793816) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928551710789) (lf 8265060184905422045248) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538449985582) (lf 1130507971080994852) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 13758734477) (lf 327691) (lf 909828289865531414) (lf 13758734477)) (node (lf 35737416605737) (lf 1144030862041055272) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 138002266783818) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238650343447) (lf 17046683659) (lf 7969786164642314584102) (lf 30238650343447)) (node (lf 172626681348122) (lf 9150566939844758159404) (lf 172626681348122) (lf 172626681348122)) (node (lf 122610379350219) (lf 1144050653250650218) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 101165002031112) (lf 3326217) (lf 3326217))) (node (node (lf 1826975) (lf 1117009265149542484) (lf 12348686406) (lf 1826975)) (node (lf 97926090784102505085681668) (lf 136354072559706) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 1103466581033435156) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 118759604551688) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 738671708118220820) (lf 1409359877)) (node (lf 26941055131685) (lf 9371900836136794882072) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9371927879724791709760) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 134702523793446) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 126450682626059) (lf 7453250302382673575962) (lf 1433739)) (node (lf 864788446912544912) (lf 109962706092076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 9150611993433217990732) (lf 14967005335) (lf 14967005335)) (node (lf 2105589) (lf 138001460625470) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346057) (lf 1116992772475125814) (lf 999890383050162214) (lf 48929945346057)) (node (lf 140200551833775) (lf 109963377180726) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321741) (lf 138000118136840) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 972859988789870600) (lf 3211543) (lf 3211543))) (node (node (lf 12953264273) (lf 1035951068658057312) (lf 972881979022819390) (lf 12953264273)) (node (lf 8412670172896167502018) (lf 139654620758136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382180388) (lf 81371712847892) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457353) (lf 130849266253832) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 83571943604235) (lf 882786896194338836) (lf 73735)) (node (lf 103915460010125) (lf 1026915279751708712) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 8265060189303468556360) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056419) (lf 1103478677137915946) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 1116987274648551468) (lf 747687703466000420) (lf 1187981)) (node (lf 101717107957911) (lf 7527136367765052981292) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 1008922871877861460) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310257855) (lf 138003205521478) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6107160603) (lf 1008916276754251848) (lf 972870983906541610) (lf 6107160603)) (node (lf 106115691389105) (lf 126456722931776) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 138003205521416) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 855774093314916360) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 139646433312779) (lf 8191327257303536304202) (lf 1351717)) (node (lf 48933703852103) (lf 7822338321638029361206) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 137998776188950) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 7010429357724455305228) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 918817895927611416) (lf 738672806958759958) (lf 106507)) (node (lf 7449600047) (lf 864791188308672552) (lf 7449600047) (lf 7449600047)) (node (lf 1794259) (lf 8412724213885960978504) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 1103489672657010736) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 14630469643) (lf 972878685588357156) (lf 12013756563)) (node (lf 106115288719513) (lf 7822338316140471222316) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493337) (lf 1035947768177016922) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 666609712007053320) (lf 3162371) (lf 3162371))) (node (node (lf 1548437) (lf 112159515033676) (lf 972874282441506864) (lf 1548437)) (node (lf 6644342851) (lf 125358016593996) (lf 6644342851) (lf 6644342851)) (node (lf 17114587343) (lf 134702523580428) (lf 17114587343) (lf 17114587343)) (node (lf 3211569) (lf 882798990016725000) (lf 3211569) (lf 3211569))) (node (node (lf 88858040197222780681601030) (lf 105563317338136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385855918090) (lf 9371954895824997842998) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13355938164705535475786) (lf 1130511268944838682) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391845) (lf 693631313126834188) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 7969732107153134878732) (lf 286725)) (node (lf 127005875298467) (lf 123155503644696) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 1144014369366818870) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742821) (lf 1130525562596212762) (lf 7315742821) (lf 7315742821))) (node (node (lf 1269899) (lf 1008889888743620632) (lf 747680006213517334) (lf 1269899)) (node (lf 11745452199) (lf 1008911876090232872) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8486529204579442917448) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 134701986218032) (lf 2040055) (lf 2040055))) (node (node (lf 46730922074117) (lf 15301959780) (lf 7969876235535350530084) (lf 46730922074117)) (node (lf 136352328261814) (lf 9150503889449974857772) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930329) (lf 9150612004428334268512) (lf 136904298930329) (lf 136904298930329)) (node (lf 3350935) (lf 792710503452475400) (lf 3350935) (lf 3350935))) (node (node (lf 990895282450497676) (lf 981901276059746388) (lf 104465953325118) (lf 990895282450497676)) (node (lf 14161584323) (lf 119860995244116) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1103492968776024076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 882802288551657480) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3359091) (lf 76971183226892) (lf 1335431)) (node (lf 58827026571307) (lf 8265042148516679974936) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947140) (lf 9371864829330008408128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 1130514568150859812) (lf 17114718415) (lf 17114718415))) (node (node (lf 385035) (lf 109960491499560) (lf 8191210135125922136086) (lf 385035)) (node (lf 11215841098488869093392) (lf 1035951066443415592) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 8265123241897275113548) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018041) (lf 138003206307928) (lf 17249018041) (lf 17249018041))) (node (node (lf 10256632915856606773254) (lf 918834388870463542) (lf 101166210482214) (lf 10256632915856606773254)) (node (lf 4362592311) (lf 9371954890327439704108) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 81371712356360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 81369229328392) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 1026940568519524363) (lf 972888582535184458) (lf 14966579351)) (node (lf 125907840311491) (lf 136354475212896) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913024035) (lf 1130494775867523092) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 972881979022753800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3441021) (lf 792714902975676436) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 9150593950447406153752) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5302214727) (lf 9371954901322555981888) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1130511269750145062) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 11543863340) (lf 972878684917268506) (lf 1433759)) (node (lf 100067571941522) (lf 125355869110316) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254427451542) (lf 1117004865827848268) (lf 135254427451542) (lf 135254427451542)) (node (lf 1810621) (lf 134703328395332) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462613) (lf 954868683447631936) (lf 7969786166841337839658) (lf 101715094462613)) (node (lf 1144019871287591070) (lf 125356540198966) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1810651) (lf 134702925594632) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 792718200033984520) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 1117015862219309152) (lf 999906875724578884) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 8412580088802280210486) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892455) (lf 1130493676490096662) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 130849266335752) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 1071938082557181972) (lf 1368199)) (node (lf 846773498580074636) (lf 12885426216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 8043735289215570313288) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1130511270018580522) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 12214951990) (lf 7453250307880231714852) (lf 1812111379)) (node (lf 105015642841255) (lf 8486367059599694495788) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 9371972926716181774420) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 134703731048522) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698111123) (lf 109960491778120) (lf 101166881570864) (lf 14698111123)) (node (lf 106115557171377) (lf 116561655005256) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862875) (lf 1103463281961631756) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 972867685371379720) (lf 3457321) (lf 3457321))) (node (node (lf 94569074278532) (lf 981868287690604568) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166948361) (lf 9371864823832450269238) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504023753) (lf 1130525562327777302) (lf 15504023753) (lf 15504023753)) (node (lf 3539291) (lf 7969660049559096819724) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3539303) (lf 7453250294686092181516) (lf 548875)) (node (lf 1035927981061849222) (lf 136349643374616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981896882577490058) (lf 8043681241621995257920) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693613) (lf 1103475378200330276) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887652990688889487364) (lf 1116976279532273688) (lf 765694404723032086) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 1117002666804314152) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 9150620998433449492552) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783927) (lf 1130534360165761072) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876947) (lf 1106026) (lf 8191327236412815376420) (lf 10268876947)) (node (lf 136352328261784) (lf 8412670155297269645356) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 1117015860944126048) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 76971182751752) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 1008922874092453972) (lf 107764488126532) (lf 6375596059)) (node (lf 1017928978064244931) (lf 14227947604) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401457315920) (lf 1103500665357533196) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 972874282441244680) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3375481) (lf 6124994653782087483412) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 9371846792941266337816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 954868681233039424) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 1130525563267301412) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 81605370723245044590002182) (lf 116553870016523) (lf 82468741365782) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 1117018059967332392) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 9150566957436944203852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 138004682702958) (lf 2089211) (lf 2089211))) (node (node (lf 10671546515) (lf 981884783653765174) (lf 7231979452087373643814) (lf 10671546515)) (node (lf 4228309039) (lf 1035922479409578028) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 137998775795720) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260687) (lf 738672804676943880) (lf 3260687) (lf 3260687))) (node (node (lf 1843359) (lf 119853881704459) (lf 122058139484240) (lf 1843359)) (node (lf 112713432342661) (lf 136354743648356) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 134702523645972) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 972885277557686280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 101165002440724) (lf 10000375941)) (node (lf 103915728511147) (lf 1143997876692402200) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449862223) (lf 9150620994035402981440) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 918828891312324652) (lf 882790194058133530) (lf 1187857)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 8412697198885266473044) (lf 53332287332425) (lf 53332287332425)) (node (lf 1720444884563640414) (lf 1103503967650562116) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007063) (lf 1008911878976176192) (lf 972878685991010346) (lf 119309428007063)) (node (lf 175926223028272) (lf 139650191573046) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 16442245128) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 972862187813158920) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 125351439925259) (lf 8191327254005001420868) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 7527172402059630149686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 1103478675795738646) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 5534689831825006821388) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541666230281) (lf 10201653272) (lf 1071938082557263892) (lf 22541666230281)) (node (lf 4228259887) (lf 14630469672) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 954873079279550536) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 1103500667370799146) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 13422362635) (lf 792723699068698660) (lf 10134659219)) (node (lf 135802505322647) (lf 7527172396562072010796) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711950553) (lf 9372062998708729348180) (lf 16711950553) (lf 16711950553)) (node (lf 17249067201) (lf 1130534361910591562) (lf 17249067201) (lf 17249067201))) (node (node (lf 1548443) (lf 954875280517398604) (lf 855780690921766960) (lf 1548443)) (node (lf 141300197695665) (lf 126457259802696) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862863) (lf 1130493675819008012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 91264163037192) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284114751620) (lf 7822194189957278826520) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14497161412) (lf 9150539923744552026166) (lf 14497161412) (lf 14497161412)) (node (lf 2040037) (lf 1130493676758532122) (lf 2040037) (lf 2040037)) (node (lf 3375457) (lf 6272568601973985820684) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 855785093665898508) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7379562404179991855128) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 9371846814931498893376) (lf 59928820162635) (lf 59928820162635)) (node (lf 61030076833871) (lf 134702523777060) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 13758505101) (lf 94560953106443) (lf 7969786155846221561878) (lf 13758505101)) (node (lf 26941189365801) (lf 1035944469373550632) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 9372062992111659581512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 16443179078) (lf 2039929) (lf 2039929))) (node (node (lf 954846693886673028) (lf 16644137080) (lf 828759099599880230) (lf 954846693886673028)) (node (lf 172627486720042) (lf 8265123224305089069100) (lf 172627486720042) (lf 172627486720042)) (node (lf 12765570287955625000986) (lf 1117018059967381604) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227913) (lf 738671705165299720) (lf 3227913) (lf 3227913))) (node (node (lf 1302683) (lf 116555346771979) (lf 999906881764573252) (lf 1302683)) (node (lf 55530505183301) (lf 125358956118106) (lf 55530505183301) (lf 55530505183301)) (node (lf 17248821471) (lf 1130534357749841932) (lf 17248821471) (lf 17248821471)) (node (lf 3244351) (lf 12348604424) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 675621313334919188) (lf 7158066364012550996100)) (node (lf 94569476931722) (lf 8486457120597125791768) (lf 94569476931722) (lf 94569476931722)) (node (lf 120960038027404) (lf 8412697187890150195264) (lf 120960038027404) (lf 120960038027404)) (node (lf 17181819056) (lf 1130496976098770982) (lf 17181819056) (lf 17181819056))) (node (node (lf 1433745) (lf 125353386082344) (lf 6493992588950267789338) (lf 1433745)) (node (lf 12953460909) (lf 1144050653250650152) (lf 12953460909) (lf 12953460909)) (node (lf 16577716441) (lf 9150593979034708475980) (lf 16577716441) (lf 16577716441)) (node (lf 2105595) (lf 138001460543550) (lf 2105595) (lf 2105595))) (node (node (lf 1253401) (lf 1026920777309929483) (lf 909818389160575014) (lf 1253401)) (node (lf 140200686117047) (lf 1144008871808679980) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241869909) (lf 134701314785288) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 882787994900283400) (lf 3195157) (lf 3195157))) (node (node (lf 1581201) (lf 1144034161448697946) (lf 1071978769453793374) (lf 1581201)) (node (lf 117111747289221) (lf 139653412798566) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426148) (lf 1103489670777962516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293511) (lf 5369282568) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 1071957876316946452) (lf 13221666949)) (node (lf 103915728511141) (lf 954857684640038952) (lf 103915728511141) (lf 103915728511141)) (node (lf 130856783569098) (lf 9372062987713613070400) (lf 130856783569098) (lf 130856783569098)) (node (lf 2023651) (lf 1103503965637296166) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 828753601907441700) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972287513) (lf 9371927890719907987540) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304358756543) (lf 16442327110) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14564139161) (lf 918844284475113544) (lf 882798990151155754) (lf 14564139161)) (node (lf 106115691421881) (lf 119859653066816) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 16442327048) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 765702099425329160) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 1144040758250029158) (lf 118753162035270) (lf 12013887651)) (node (lf 44535120453701) (lf 8412616117599299239990) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 1130507970141470742) (lf 16040911075) (lf 16040911075)) (node (lf 3473749) (lf 6272559594774731063308) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760533807327459983364) (lf 864774700399067160) (lf 6125057705276382412822) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 868392) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 981894677043822664) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 138001058758704) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 14228185172) (lf 855785095276511268) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 900814490588217388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711884953) (lf 9150593986731289870426) (lf 16711884953) (lf 16711884953)) (node (lf 2105569) (lf 138004682096720) (lf 2105569) (lf 2105569))) (node (node (lf 12684845197) (lf 1008918476045942860) (lf 96762392526896) (lf 12684845197)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 1130496974353940492) (lf 14967070879) (lf 14967070879)) (node (lf 3457325) (lf 1071947978161569800) (lf 3457325) (lf 3457325))) (node (node (lf 56628540153895) (lf 9150359763266782461976) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979607107) (lf 8412724203990356328502) (lf 58829979607107) (lf 58829979607107)) (node (lf 136354878750920) (lf 134702523695130) (lf 136354878750920) (lf 136354878750920)) (node (lf 3514795) (lf 6051225687487578062860) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 101164465651724) (lf 1335429)) (node (lf 1333088032240467976) (lf 864774698452910104) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 42336231399437) (lf 8412634137495366893632) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1103489671851704356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7527046280383705464964) (lf 1138728) (lf 101165136740374) (lf 7527046280383705464964)) (node (lf 26941055115281) (lf 119853881704488) (lf 26941055115281) (lf 26941055115281)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307144792) (lf 12348989520) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 84022336846697872777953286) (lf 17046790270) (lf 855785095410728998) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 8412724198492798189612) (lf 12953559213) (lf 12953559213)) (node (lf 121510733373595) (lf 137999045009434) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 855765297221763080) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 1144030862645379156) (lf 118759604551750) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 139652607492186) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 1130488178797658132) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 122058139484168) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 3219847) (lf 828753600833699860) (lf 2483101701)) (node (lf 26941055131661) (lf 981868288764755992) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 8412724209487914467392) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 138001058676774) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 9060565032) (lf 828759098794573850) (lf 1695883)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 9371972922318135263308) (lf 16577716375) (lf 16577716375)) (node (lf 2105565) (lf 1103500668712976446) (lf 2105565) (lf 2105565))) (node (node (lf 48929945329673) (lf 1144014369970962486) (lf 972868784883367974) (lf 48929945329673)) (node (lf 140200551833759) (lf 112162400469046) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 134701985955848) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 999881586956746760) (lf 3227927) (lf 3227927))) (node (node (lf 1008911880251703440) (lf 123154362876000) (lf 972881979022901310) (lf 1008911880251703440)) (node (lf 7822338331541218279556) (lf 7379562420672666271798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 137998642053140) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 972888576092618760) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 9060024331) (lf 909808493555925012) (lf 188423)) (node (lf 846773498580123812) (lf 94565113888808) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388905489) (lf 8412634141893413404744) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056403) (lf 1130500274902138922) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1116987274916986924) (lf 7969741127546529169444) (lf 11879456909)) (node (lf 105015777091751) (lf 7822284272944942678060) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769369) (lf 9150593983432754987092) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 134705073340486) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107127827) (lf 1008916277022687304) (lf 7969903260431649685546) (lf 6107127827)) (node (lf 12953575609) (lf 12885770304) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393756454942) (lf 134705073340424) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 882795691481792520) (lf 3309863) (lf 3309863))) (node (node (lf 55528357437477) (lf 139647305891946) (lf 999917870841004112) (lf 55528357437477)) (node (lf 44535120453641) (lf 8265060179407863906358) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1130514567211335702) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 7231790286609372577804) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 954846692946640920) (lf 738672807629848598) (lf 221195)) (node (lf 11879702699) (lf 981884780365135912) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 8486511190180933402696) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 134701986136112) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 14630871130) (lf 999900283352629284) (lf 14161240211)) (node (lf 136902151184567) (lf 8043699245025388494892) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026697) (lf 9150621008329054142554) (lf 136903762026697) (lf 136903762026697)) (node (lf 3187075) (lf 693631310173929480) (lf 3187075) (lf 3187075))) (node (node (lf 1810581) (lf 1117004866834595916) (lf 8191327243009885143088) (lf 1810581)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 17114587295) (lf 1130507969470382092) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 93463186325512) (lf 3244337) (lf 3244337))) (node (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8486529194683838267446) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355938164705535475754) (lf 137999044624410) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424613) (lf 7453178237092054122508) (lf 3424613) (lf 3424613)))))))
set_option maxRecDepth 524288 in
private def p40875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c1bf83d2a61f00c411c530d80c207f495281c11cbe4c2e1448238a547021c95153098e7e047a983c0e301d24aa46f9530580ea001408f53038d6e18da980c08f054a1df6390883f0ef94bf697e80aea5f34be405752ff905a1cfa97ec73f25f720b439652f98e5e4bde918811ea5eb02bc39687030e7e049a154c0af0e620aa43c0c7050f014bce9788e070326370a978c18b031e379a977c00907994bb603f80811be54bae06d80d71ab14ba630a8ac8a5cf20f439d52bb80be4aea972c075015e4a7694e8712a5c70a3403382df04151d3e40f874e9cef39dc10d8d449d5f1abc1ae82df06851c46164834d25bd042608492c31d1d042638881090d760a5412f8289257a3aba970c26d00c21abc05792a10e5a0d3438183430eb60b240fe471183361c4239bc7370ead4b6e0c5811ea5070a3417b4711a5060b2496d810904b23a3c6b280d700ba0954739826b0d5e1c441a3828d02f6396c6e08219254a00f43ab86ff0e2601d4757813905c237aa96fc2a5246e07f296ec83d0ead4b6e08492d9a5864b5296bc83f0e994b5635d92d384c6099c0448289259d4b4613392cf839608e290cc4130d621abc2178ee51da63bdc031844106f20f5c9658efb08a216042c19218a59b20f43d752cb8882018c0c792c9815e1cb438187b307954b1e0b080af0e9a4b1641f872aa587066c357828325830d8c1a3410982123aba116c22d0e614a66330865500ca019c17b92988213042495e52bf816a0af295ec6af03360d7c1a352bb81d24ae6057872d0e061cfc09052a983424a1a084c6af02124aa295ac0ef0269042644b8e7302120a0c747823d1c6608fc6cb828d1cb6031c16482e11bd601440f38031250e05ec95a52b78e82207c3ae52b59c1203a40c580611b82359409c803d0432035c959c11f00ea4ab639d8737907a1c4a385c83f0e6d04269598eaf06ba3a3c0cd81090e161abc0f48e33042a396c95682df06954ace0cd86af068e4ab6084870b051a0a0c72d8e8f042a07a4719522790a2209a44bc08925590fd60459226845b07f40f8c7050ebd042632f865503e204240d484ca8213297c44c92ad1ce608ac116870b158e181c2d18895112e1ac452c86af14c60424192871106860d1c164828d0506396c74781fd0eb61c0c39683f5015e035c6b243f5a5360fd436a85fd2563214c409c84510254abe3af80af0e0a1cc2951c6b125454ab6144823482130424704818b1bd607c69558eae83d307a400f81f0a5571abc17092a986be0d0a084c189014a028c358808702d205ac0b680e301ee37046cb8deb0086023c39187030e72042409c8d64a54f021c95152a5838e07f2951c0f702d14a86152929f815e1dec94ec83d0e514a6e2258ee4a5331abc06080c306954a5e033828d252b0724105470b8e164a0e35783430e230d7c757470b8e164a0c3558eae8e1717c438886af16722cd41928af91aca178c59885a50cfe4a54405870b10aa1b4294ad2930ba51c4694184cd0d5e0c9494887110cf6178c5994711864a4a0c26692910d5e17c457d8b370d3220bc38888070bc62ccc2d285d31aca4a4e1ef8ef6a52319e493586d0a51f008401a81e6a51b19fc945c6d12513213c388884190821ad2941d28306894a1e3589285810e05a28fac67923e94a0e1708eae868b197c32a84c686870d140638342a5031abc148862f01920d1a93fc6eb0c421b8a3c4c6750756153c254470f8e1e1e2293ec67509d21ab293dc1d303aa19a2386c1b701991a7624b87d90d3a1c3441c526b909e1c449355279864249de33a86c8a4eb04b417b5273812e10ea384c6b50e12210a938c391087549be33d8698a4db19e4369524ba4961e2a935c82f0d31495e16180368b1b1ad42c69257108549a634486710dea0bfc35647098e121fc42c547a38b161fd438687a306a1499e0e78036a4cb1c443ce5263839601440f552618d021b4a92fc7110f3a0d4292ec35105ae496e3ce878590a21e1292cc5890fa6495e42287f0a4ab19d423a84eb0aa2044c25552538e161e82928c5510d9120a641486488fab20d43ea524f8d5e1a1437147498e1a1d223c9c7e50fee1e4a926c7d10fbb21443ee524b90a220ba924c0e10579491e15d82b30199483632e864f2419491619086c884630a241185243850e08ca920c589247f20cc41a87f2a47b1a0419682d4a477007401983be84a7072c1298230a4730a9c91bc757107a1dea91ac6af0dde0c7c364522fa45e131a000c009000a000422083dd07960484919c7b52463207c3a0522f833a1a342c0522d817e031401b522b8cda16f4914c6b50ffe20d442341cf839a073c334522788a21042912c6ab02ae1422911c455019948862a58436a43f054c284521d8a9610ea90dc6710d0a1ab290cc3cb08ca485e3d7883d0f91132626486590985485635a834f108621143cf52138cfa137c34e52118aa60c8c364520f8cbe1944906c3212417154c36452098a720fcc30492078a2a1ad43ee920590a22102901c28b04694806335869b0b6e47fe41887fd908a1ff23bbc2470d6a1ddc4128848a3fb152c36451fb8a720fcc28d51f98a6a145a8fbc66b0cf2178430991f58d361b448f9c82f23e3214442751ef8cd6136c34f51ed8cd619f434e51eb88f211ec01b51e985820c9c18b51e783a20a1c10951e583ee087234cc66b0d31) (q (ReplayFast.packedGroup 6 0x1d92419c28105791dc6357877117751e5e195834e8ee329dc3cb866b270220cc41a87a1043607740a492a3010e4df40cb8771250e05b40188a4f26d2367c1aa8b5f26b60db472f4d9f8292021c0ee819702da4a1c0188a4f15951e5e53b821b02924a8c9be87970ee1293e35d826704ca28fe13f82388f2f0524951937d0d5e2eec5dc925f05fe2d7c1aa832b0f1b1e7c3d288450f4e1e3442d83190c821b4a3b8c6610caa0bd49618e768e77214c34ec8450f19052669881491bea4df453b86550cbe08646fc8df105c6131c53b937d029237d46fc938f1bf608646f882e31b860644137873b1b3e086c6f7805500ba1dc416486af0d560c3c1a6869d0666293c3cb8073105a325439f84e7024e038c08b469d97721ac433c8a0d173601cc34e8b7109ce2e3a3b8c73b1b3e05446fc41499a6205249b8814926fa198432a877106da0bd23b8c14926fa198432a936f06da0bca0a4d37d0ee24b0c0a48137147e4dbc330865505e64e46355830ea6df4df41718df8947f29dc3b892c3029201ac0378137147e1cec6cf936f0502038415e823b272206fc2c1859502f6380c7038d6b088611ac03e808f27371f3c9cac79b0e4d4e4632a865f26af06742654a3f8ee21cec6cf8a770d5e01cc0a48283068e06940d48e071bf2055451f830e82931cec6cf937d0cc219546fd935702aa052417a53578d5e4e523b8ce0526ae4e6c3b853578caa1abc32f8283068e06940d484c48ee3381439d8d9f26fa29dc35c864d0cc2195432f8dfb01c24d5c1798df126de085c13c80ef028e37bc02a81170952170c0f481ed0476096412681c11ad637cc97680d1007608bc04787258ee21fac392535780ba4df41409357273a4e4403b813d1bf20b8c6e153918e2620f440d828100ce1cec6cf86bb057a18cc7018e0904fa111430d85c7041a07240e8817b04c94d5e01d803f1ad637bc06f825905791cee9be82c914ee040c9c881371bf2052c0ab8dc31a62381402f803d271e37ec0c893570e7620f4389939b00ee4e7606c8e02a7370fa4701538f85be4b0c9c75399a58637d29c8cdf9272234c29cbd37b0f414e469c8937d0d5e2eec5af8a0d065604e46fd82e11b854e56527832b143d4e469c88d30a72707441438238a7234df46fc8a77141a04e46e182e306da4e3e6f882191be94e360288186a7170a0410553898d364e1e35a8831108a210a3b3c8250ecd4e1632a865f0296055c262529d815e4a7403b537d96964df4357833117751a76335847109b214dc34e529585024a529c1d23f0b154df69be8b4aa70319e434d537fa5864aa40b68031003a4b540f347df908a1f7a9beca4526fe2ee49c0937d0f0d4e06160868105ae046492f926126fa214a92fc6b11736195432f85550aae497c5d2537f8d0219ac34d883126fb21143c68a62948b1abc5dd4a3f8aaa1ac432a86af0cbe293c51f8557148a497e27784c48f17497c3c5537b906a20ca9bcc731015d4dde6fd92a31bad37566ea9375a54637e23e9c8450fa54dce3578b3706562ba29b7cdfb0cc2195417d936ea6e30d746fc536f8d5e4dbc193833118a94dbe3578c0706562f2a9b6c34f24cb49943c55369810e4da29b5c1a106954da611b82350062031c943535b844a0db40b687031af6090470a52a3833e4a8a708c03b007a35fc0b98db494c70b041988318909f2144427926c94b337cc2fd8e00912b38449ad9369112a38fc10c8d44912b225c0cd86550cc21abc148834b26b64da417b92a325da4d9c1a3834d25321ac45318a5911322254386843d08a611542ae92a101b63bd477485111c0515760ae855d1c0d4da614886af03360d2c9ad9299112e0bac2ee862f041a10f422a803125524bb497986af06960bac1a3834d1baa017c7318ea304d6036c154536784d609b471b536588aa1602983c05f1ce24c1c0c98126a6c70dfc00b53618d5e0694170834aa6bf03c4954535d8bba18ba9adce1105224af299dc065034a4cea970c6af0c5e10f41545239852209b403086af038e4b8421e862f0b8e48e4989533b85c204d297bd2f726754d5e08f80e901ca367a99dc0610e5e1d7405786190405384614a93028ed720f43b547039c224cec6bb46ff80c209c4057872d0e061d6c39486ff0ef64d5a9acc089051208d411c823b03824b829abc6af254a0b241a1834d05554d560e385cf04054bee97d92a4a6a720b43ad53518272047a9a7c0d701a634929a6c215043234d2708c243047e38429a5c82d0e2d4ce6030821926714d2616492f4a68f017c09053458bf6393a9a1c44d1c954bd602f92f4a683036c057533f90a21e2a99ec0c906954cee11e8d6ea67300f403a53378d5e198432a819b257a0bdc1a553359c9e173c76a5333907e1c8294fd29f054d4cc616492a4a65f37c42e78dfea40b192435a9205104d4a2694486d2a44f16dc32492270ff51db641f876ca5f74bec3ad532d9c9e355498980d724714cae394883d0e3d4ca6029809ea64f034c12182a6a64b00ec382807903fe1c4c00a86ff0f5e0f32977c449089a3b52383c7b9015e1c1c39947058eae1d7c37f87050e261edc97753238e064c8639680aea63f02bc394872d0dfe1c0c38987b325df4bbc03c531d86f202bc1e6872d263720b43d953198b02130298bc75f0fd61eda98ac06100c6392a955d2ab1d554c4e0e381fea623) (ReplayFast.packedGroup 6 0x4d5c3578e4326460d1aa0dc72d105a1ecc2e7815ea7ff09dc9ab805d0d5e394c75e81c70b9e0d2c1648202a6c74b0c75b53618626365a965c38501be10ea90cd2cb0821365e9ab86550d5e197c6cb921926b63994146930786960bac26552198046365c761941101164a6c0c7807f0d624c1c90c80cb04d20a2413f84111d6e390c73d83850b9e035c10c93631d65486698380231b2e3b0ca0893570d5e38cc90c93d504e209ec1a38e3b26470d7471f52198d62022c11c8035081e104c0e5823504764a6c0c7807f00ba1adc0578729107a1c7c90c4ec382123b0a983cd9700464a6c0c7807f00ba39cc71b8e6504f64d847199323260d4d860118e731c6e09ec734941101161ac4065841106ee4ffa983c73f26ae1abc1a582c9260e37349b08e629b2f365ca0d827f00464c0aa0ec5cf0e613b4e02e8e5b1dca3a3c769821900820f6c03c541ba822022c3588d97019610441bb82691cd24ffe9ff8e6c9b2f50440118e331b2e4d6c734935b1cda0f7c94d807f031e01749d880af0e5a20b43d98729107a1f240af85c700ce022c358820d006a103ca0cc41308cd38ce06b80d101b239b4744938f1b19365e011832527aa1ac4a08808b2536063c03f805d0d6e02bc394883d0e3e365c7198235047208ec01a81cb081e104c90cc637271e4864a0ac03b012548666c68d731b0a35bc1ef85cf042e4c7a719c023253601fc0c7832527aa0174057872d105a1ecc7348e370b9e057c7364d97811601fc9ab86b11ce608d411c823b006a072c2078e330826486401f80931b2d1cc605787310fd6208430f541180461444777929b031e01fc77480d92822505473583131d720a341418e4f1d0a505e10c86fea82b1adc13f8636a823144477480d900463bbc94d818f00fe504473583131d72504e9619302a823017404493930472393c0e081cb04f6389c10b9335255d3a7602e92a504323a741ae8e84a42f110406c86af0c5e171c23392172819503e10c9236a81710fc02e837f2815503602e940b87be0f32a04c09504cd48de91b92a49d570d74755532984764ca29fcc05d272608e472c81cb04f24fe4717540581ae03446bd53f7a7ee02ba9f1c83d0f92119a9b1c3db263d057e02e83df07a1008e0ae815f00464f8c14893631d814f8e9b18ec1257a3aaa965c0290199008e011807f0d624f8c045845308220ddca02826905223af49658eb6a80b4f8c04586b108a6103435c8411070a10ec0149404a7fb08f444a53e38046144475c8291257a3a72011c5110d620c4c9fe8027004600a406180c504724f8aa03d2c31d194d8e03f83131ce202249c9828b280608e472c8eeb0382072c13c8e2f007e3bd402e80d9087e02bc395883f0e024d8c7705405a6ae025c066422d845a02ba9fec51106264ff47348ed5280702241458239006a1ac42298410a7fb0c4c0ae844b0a2201fc9ab86b90d624fec0458453081a104401a8377070a10ec9fe80dd27fe0334a00c28b1cd94fee02e8e6b1dd202249c9828b01b24fea9ffc07f259703641ef92caa7fb09a413780cd0472037c72f53fb84720f7c72781cb04f2389c9fcc0af042e00fc9fbc72d269601e29fac3131d794fce7578e628e671ccc05753f19d6e4fbe1898e68a7db4ec473282771d854eb620893ad070a3aca9f5c6cd0ac1048609c8120a7d308749f3ca591c110ffe2fd83fea76309d49d853ad8e5a20b43d98377006a01741ed93ad07994f96164820aa7c7104473553e19d5e3aaa9abc6550cbe06649ab531f80ba4c7a9efc70707a14c264169308a7bb4bbc77284471ddd4f6e39480aea7b34ecc1378e64a7af4bb46f981c7255d4f569ea827b04fa390a9eace5b04f23b0a9e9c23b054d4ebe2e793aea55f4abc0ff53d180260582100c201246f48dc15553cf8d560c229e6c1cb04cd4f2e1898e70a79304649e3c55527694eae19393aaa78b1ac43578bc5066230f29e1c05d042e00fc03a53c1a6961dfa9dfc23b277b00ec04753bb8b8e18ba9dcce73252a38ca9dbc08f1ae54ed632a865f09954ece13a826b1cf54ec613e8e72a75f0f6c1e653ad8b8e0832982c09d04c94ace02e93050fd61d7c0fe8011000e4aca982c05d0e361d0c982529b889e4a6a9d5c6b10d5e0cac5fa53a9815e1ca441e877b05554e9e11d82bca74b1abc141936aa58b005c05792c50e01385670a8e5f259f022496753a3a746382294ac1cb25294e8e1898e72a74307a40f6939f8396098a9cec79b0f714e3e042825104694cae99580aea703014412a81cb03cd4dce39580aea6df0c4c73d535b81124e4a971d39706a94a56044824d046d497e15b8262a4a707249714dc782a20c3a6d1c05d01a2368a6d8c1391b61368e0478077148b4d2c39147718d5e1dc2419c06725291dc60d0876585060d1a10ec1491b464df49298a770ee2291441992a3010e1aec3308655032e4a1c0b6802525b20bd417d81f32726098c14a836d050208342f4821d0ed21d943d3883510761e846e1879718a5370e33593809b4720cc0a48087032e4a1c0b68031149d20ce0a492a30ee2370c6e3936914ee4df4330865502da05ac6d181391c3228340d981b124be0bec70e93730e0620cc70a525fa5860b7c70a82191c19370e0a4937d1b86079c929d2a30cc2195401881c925520bea73bc29d06a9370e04386b1003a065c0b44d9fa4a6))) (q (ReplayFast.packedGroup 6 0x4efc77453b785223af2011d3230d62008c35793571ade16042c1851326064ebe1ef844100ba4ebc148936307960ddc1bf93bf1d714c8e289932327c14e3e175834aa6474edc9ab86b100461abc6b785811df6144c991805d1ade008c35886af26ae16042c183df08824e3a9d7c4410d5e18bc2e393aea76f144c9db93e1a5863af29dcc44d00ba4ee41bb837f277e4cd473383d0a77f1ac49dec08b08214ee6226805d07a6173c72953b78a2618cc76193b70b9e4b0c72153b780ba35bc01186b10d5e4d5c2c085830a2618cc76183df089a4ebe9b183d0a71f0dfc1e593638f5e20f43e4846a9adf008c35b84550c6e4d5c35780cb0a26507c01184550d6e18dc9ab86af0196144c6b78ebd068e0d747514d6f8046115435b8d6f0c6d4d761ef805d25dd35be01184510a2635bc991d2c31d7135be21e807f0a26008c22a8ec31ade09dc02e815d262302bc396882d0f660f7c977c37f079535be01184550d6e18dc2898d6f26b64fcc7324d6f8a2610f4065807f26ae1abc0ae92ef0b9235bc2ae8e65068e0d747314d6f8a26008c22a8ec3087a35dc6b78d72a5df144c01184551d86114421e8e6b1c9e35be13d8d6e8b9300ec1bf841901221c8c41687b30b91144e28980d701a20364744929b86264a6a955c0670502033294dcd8d0aba39b2690c6af088a34847724ecd87c20f6c7664efb81161ac420883850052103414080cd01be4872289c3130a253bae3578d20848b063403f82449da711547724e6787be3ba2717c4551ded172602e8e2e8a270634011807f0a26172472394031cce3b942228ed89ccf11342208ef69c8f39a42208e6c8b931ac4228808b08220e141bb8029006a0c9402e85c92726500c11c93d504fe02bc394872d107a20b438987b31da6391c7758e4a9c8f01741e583d307b6173c72345c98d621abc9ab84510b02160c0458411070a0ddc20684131cd2399c77d83db0f5e20f43e484651cd9144e28992ef0a2609f40c6807f00ba02bc396882d0f6617249ad8e6b1cd24a4e9ad837f1df701747368e2f87be0f2a2e4c51304fa06346cb8d6f0b92063403f8e4b04fa01740578e2f01863bae044872d105a1d6c394883d0ef61c4c13e935700ba3a0410c8eeb047608dc01881c1039607f471182c9059e4f0c6ee813702693bae13e82a69c5f022411a823b1c5d3aae06e80cc9c5f1ca441e877b04fa3a0410c82a68b9309f403f818d00ba02bc396882d0eb61ecc2e48e4f266a3a1410c81ff002a0f4a2e4c07f00ba02bc396882d0f660dfc2e483cb07be394a2e4c37f00ba02bc396882d0f6617226b7c08900fe0174057827f252a157411a8239047607046b78e2e9c6703840664e2f8e5220f438f807f1c46361401f808e9adf01fc02e80af0e5220f438f8d6f007e4edc02e85cf042e4aba6b7c729107a1c7c03f93bd1add365e13e807f031a0174057872d105a1ecc7358e371cd2017498845138046144c7778d97087e3bda6cbce7301124e4c19293d5031a01fc02e80af0e5a20b43d98ee506fe4a4c02e83ca9b271cb4416875b0e5220f43898e7301124e4c72d832527aa4d5c02e93b904fe085c0e193c3047207f409b802700620b2416781351bd5144e35784550a263486147935c8a2718cc37f87570a252ad616792b28eaf1d5c76a843f1db11d5e22384411dd11bfe13782791c75144e3198455031a01fc02e86af015e1cb441687b30eb6144c73485cd8b9a0a2c9dd45cd80ba392c7348e8101120a2c11c8219038207fa289c6af08aa01749fd837f07a60f2c2e383df280218ba122c0e9059e4bd2011c0231b2e3b84122875706263b0428992ab25e1144e77d86ff04ee113403f805d038e17342e78d93255d09160118d971df60914770844d011601fc73893931cb209ec2e78d210a263b040c68ab49a43365c73880d71c6609fc7464ab581164e4c72c8ab51dc2348498f8d9384323a3255acab51dc13486770808b04fe4fe455ac3df1de909166cb82450eaf036477a455d84fe4e3a122c0231b2e3bec7758449048a3b042898e710bf6157437fce5927c24c0a2aec0231b2e3bec2898e7100fe056c35785cd1d1a086455a855d0dfd17369ab86af05063aac1a34513a6ae0174357808927260a2444b8e5904720d2c1a3823b04f607040e582c9069a38bc10b81fd0eae20f43bd82a5280d09166cb824526b64f2a122cd972796365c72c80231df6112403f818d00ba09f4057850f0a26364c7468219048917262e783d2848b022413e80af0e5a20b43ad8d21253e08ec11b81c103964abc0fe8e2f0b9a172416582452409364e0448729107a1c7c6cb807f04fe4e3c11a93bf1b25365e0118d9706264a6c06c94131d794a6e011930300464a6c6cb941126460c4c761807f031e09dc9b18ebd1d5f3abc7515363a6c601749b0c0af0e5220f43e4872d105a1ecc04586b107be119c20983cb06ee103a991cd9726460c4c9b080d701b23af41418e88a6c3008ca088d9726460c4c04586b1019610441c2837704d24a6c0c7807f00ba02bc396882d0f664d841419302a6c3008c761805d1d6e390c9d78eb2a6474d8499193ff81ae036475e92c31d114c8e011930300464a6c03f818f1b2e4d84761827700ba02bc396882d0eb64ffc03f818f04ee0174057941b2645507e75b834706ba3a629ffd3ff1db1506ea0d9362a647) (q (ReplayFast.packedGroup 6 0x1c4c41e87af0795387606580bf26ae1abc1a3834d1bae08d411d845300ba02bc396882d0f661d6c70e92e12542171c10c940b1c9d38769ab86af01960d2c16480bf1c76385410b930c9baf017472f8e3704da08649d44d9788a6032c05f83df07fa01fc02e8dd71b2e08e40e585c91c8639ec70e826d043200fc9fb45c987be0ff403f805d0dfe17226ebc453017202fc1ef83fd00fe01749d980af0e5220f43e484671ade104c7218eb91cf6106420a8219253e35fc9948eb29b2f114c3e0c3fd00fe017472f8e6504de17266b780ae87fb4d5c1fe85c90f823b643e0843d088e112c35886af1dea3ba477d85808f8310f435886af088210fc9db85811df63b522e4c5c907fa3abc3e04d93815e389c39547c18b920ff43dfd35b1d7a0c4c73645c987fa0a04033807f26ae1f043df818d25860384066808501163adc6bf85c91d711efe96183fd0f7e340675b935b27dd1efe3e083fd26b6008c03f935700ba1ac43578d010c664fb4057872b107e1efc6c98e651d863b041ff85811df63ae26c9c3fd26b64d5c35886af2796160477d83131b2d34063e083fd05024d6c033802300fe0174358863327da02bc395883f0f7e34047328ec307fe3ae404593ac9a031f041fe828126b6019c011815b26ae1ac435780e1019a26dc36693a28f834b0c3e043ff86fe0ffa61cc18d1d6d1f063e08eb707fa4d6c9f787c198720ff4011807f00ba0f7c6c9818d031633f47618dd708a23ae41bf93350f8220b43d98d009b270ff49ad8c3927da008c03f805d015e364c395883f0f7e388c7608ec308a23ae41bf93349c470ff49ad8c3927da01fc02e80af1b260c4c9ad8e7108a2365e396882d0f664d6c9498e6a9b270f7c61c83fd00fe0174057872d105a1ecc6c993c71a0334047494d9380fe017405783130e5e207c3f4802327d6364a680c28100ce0b8c10885c707a130e61fe935b08aa33f461c93f099fb06340c78ec0987301fc02e8cfd015e30e468082751d2534061fe935b1872398a67ecc3908a60f7c6b78e92987311541fe828100ce195432f862304220b8c26545138e5a20b43d9940b281a144c75c43fda5860ff23a6c27325490ff61fe8ebd07fa1d343198aa39db2113477b474d8e9a0ff4551818d00fe017431993d5015e1cb441687b31dee4ee476c4aa380461ac432e86550d5e02fc065845508a238bc76c8e531dd217842e78cfd1a0217ec1958d9718720adc11a474d831a01fc02e83fd0c664f54057872f103e1fa43a68ef5031a008c9f5474d831a01fc02e8e23015d0ff655183fd1c861d349ab86b10d5e3b742c086330b063adc1ef93630f713b76011807f08aa114475b8ec31d72173c1bf940b266a399e3d88e27907e1efa1fec3fd1547110422286331dc90ff63a683fd0c664f545514d85811209fc0664aa38d621abc9ab863300fe063402e80af0e5a20b43d987b90e5620fc3df8729107a1f2438985810b06392c77282451bba12e476e83e908ca104c5518ed51ae7022c2064aa3804601fc6b9841907fe36142ae8e688f7301741ef87b887fb06343a6807f00ba115422893d5015e1cb441687b307fa392c9ae8e4e87fb01fc0c6805d015e1cac41f87bf0e5220f438f8451019602fc0118aa307be3b4c76a8e6707fa0fe42fd800926452a8e03f818d00ba02bc395883f0f7e1ca441e871308aa11440118aa31daa399c6b983f895470c4c03f818d00ba02bc396882d0f66364c6cb85cf252a4c7ca0582171c4d1d363a68aa31d6d4ede2218ee095472a8c3a6802326ae18cc35886af1dc23b9436689b3062639a413f93b6a7a301740578729107a1c4c03c8007255d4ede0448235272b0ae40664aa38e9a2a8c75b533587fe0fe473284190aba35fa551c74d00ba008c99a8aa29c470c4c6c94aa380461ac43578ee11c963b9436683131cd24a54711821715454cd60c6843d019602fc03f84531daa392c13c80af0e521cac41e883f0e3e1efc73383f900120c4c991ce690aba08d46c2823b0125399e20c8d850aba4fba6b9c05d00120c4c03c8e69042e4a54711474d80fe017422083df0e9a18cc9ea8e671d82063c6b94e678e9a18cc9ea83df088201fc02e818d1ae702bc396882d0f661ee61e583d106ee0dfc9df93351ddd1d361ef844100fe01743a68ec11c86063c3198ec327aa173c9ef474d888201fc02e818d0f724f54057872d105a1ecc395883f0e9a06341ef8441004601fc02e93d107951ee6229818d019602fc1ef844100fe01746b780af04ea09e49fd8e3706fe157411a83cb1ae608ec3dc8419272a50526b7c05d0e5a20b43d983cb0a27063403f837f06264fea011c51327fe35bc7338eeb26064b0c0114e678d6e399c01192c30c6d008e01185131d6d399e01186331cce3a04764c26d1c95399e2898d6f0c66008c75b8201a6ae01743578291068e0d2c317834d0592171c7408e4b04320802011cd6f2646008c77593028f0702bc394872d107a20b438987b300ee0f3e00483ca80474c8c981802326461ac46b793f927e6111c1e783db1cce022c20883851d910f3e6b793230046144c9db93f926ae0174357862f0b8e3af47298e8927c20d1c10c83cf069a1e0a9fcce5304da3a229f9c02326461abc9ab8d6f0a26017475e8291068e18bc1a685c727c2394c74483d304321e0e3dc82ab0f361e0a9f0c37706fe) (ReplayFast.packedGroup 6 0x4f5432a865f0f664a8c3dfc595098d1ece9ee802300ba38246f88e011b82173c1bf929507a637bc3db81c3042e1fac3af81fe879f1954319865d0bc24f542e6802326ae017435886af07fa0f3c045841100660ddc1c292871bfa3824703932f07b6113436683cd13b21ecc416872d1a0202ba1e7c6550cbe0f3c6b78d6a879f18cc9ee802307fa4f542e6935700ba198432a80d91bae4a8c69082fb04fe1efc04083cf015d375e06c93dd004638246f88e010b9e0802690c6b11a41370601193e89b1b020497a4d6b8046380a2e6c5cd1ad6032c05f8023043a4d5c3588e2f08a2380c77481690bf600c411c8e6c9ad719542e680230cbe36323dfc6550cba17847388dd71ad5173621e80c5017e18cc011935700ba1ac406c85cd0f7e0ff46e0935b2762296495181690062038c0788e691bba36e40408139015e4e2c39682c92611370601185cd0f7e0ff431993d51b811efe06580bf0046087476984510f7e379e2fd8ed49b83036421e80cb017e4d5c02e86b114b24a8c0b4803101c603c411c8e691c9637746dc8081059e04e497c4a59804637fa2e6c0cb018a02fc3198023043a4d5c3588a59254605a401880f104724ec42e6820d0b8e379c2288dc107be036421e80cb017e017410087071bbe36ec040803d02724a726f3c6331c1a29622e6c0cb017e1ac49ab8169006208e407880e32546008c10e86610caa0bec70684510b9a37060c88deb1bbe17ec6e645cda762036421e8023043a01746f38dd7010202bc396882d0e7e173402e85cf1bd6370416793509bcf195432e85e101b210f406580bf00ba1abc1008eef1c9e1c1c6ef8dbb038e02046f34e0da5464ed26f3c2cf02724bdc6024dd79ce6173c71b4d6b8d5e39cc71b8dcd0d9a0b3c6024a5981b210f4011821d00ba382413e8d6b26b64bb452c845107fa4d826b5c0231c1209f41ef80d9087a08746f885cf1ad629642288dbe9ad7008c02e92950aba37bc6b58217264936fe0118e091be2173c32a865d0bc209f406c843d00ba1abc1fe8e070d9a27646cbc0af0e5a20b43d9815e9b1b380c6b7d2a3099534860438169004a38ca680c02301a203646c6816d1c052a8e0908dbe87ef008c6f992a31b9a1ac4043935702d203c46d58139007a087402e84530e0e1efc1fb83df1c4601da54fd2cd0e25172601193570d6237ec73280870b911efe01193570d6237fc2e48e688e0f008c9ab86b11c0239ac2e4d30f02d10ff60c881951bce4a8c70342ad815e4f8c394420180ba020c383940a8047008c06b80d91d124b0c01180d901a2035c744929b1d79008e55183fd04020ab42e487bf087a02ac011807f0d623a247758e53043248e41148a9e8f7f144c74445c98b921efa61cd3ab27891efe3df8aa3855a080455147bf855a391c3abd4030ead0ab61fe82ad26051ee602e82191b2d144e73682890f710ab628982ad04024d5c357829106961efc1358c39059201fc72982eb1bc631ee074818b25e930e615687bf04d64d5c35785130f830a441a582c9068e0d3402e940e8f7f144c14882ad04021ee69ab86af06960b241a3834d00ba39b40449393112e08e4729823b0382086413692de8a2708043df85128b9b4d1472d451387fa4c0c28985c984024fd2289c2ad0402394c7368ebd04f202241458239046a06340e0823b0a250ab610083fd1d1108061fe82ad087a02b422084451dca34841008445088210fc7728eb71daa500c1898e46855b0ff435b82ad0c6d144e03f805d015e1cb4416875b0046086495081fd05924eaa156c2ad26ae1abc28982910696172416f8e988b930ff474085c91d9208022e4d3570d5e0a441a582c900fe017422a8e4b1dc20864136818f26b202bc97d8e688a270ab468082ad18720ab475b831307fa01fc02e82ad0a2609bc057872d105a1d6c2e48e690d5e17322e4c02300fe017405f80cb08aa33f47258eb704f2086405787290e5a20f4416877b0eb64a7c155823b275608d416492a51cd1144e1fe8e80855b0ff435b82ad0c6d0f3e396882d0f661ee2156c2ad07be008c35886af0c260f3c19282910c5e17ac2f185e918f631d463c866d23e90f3e1568eeb26ae1ac435783cf031a33f42c08583275d0f3e1ef83fd00fe017428993b3015e1ca4396883d105a1c4c3d985c90626390c10c83cf00f117261fe936e8a270ff42e485130dfe09b472145138b920ab41ef807f00ba1abc05787c128060a2c9dd85128f8301fc02e80af0e5a20b43ad8729107a1dec3898e371cca086403c800703fa0c9c15545c987fa39ec72f94030b910ab61fe86b70c6e0ab406593570d5e11543e08cfd271e4bc23e0c455055a032c9ab86550d5e197c983845307fa01fc02e87c1276602bc396882d0f660f7c02e8d6f25de3ae23e0c453055a4d6c1ef87c0855b0ff435b863701960ff49ab805d0d5e115415680a9031e33f472c8e8d068e0d2c10c834d0592365c91b8e709b2f032c05f8239046a070411d92de855b0ff415682251b2e4d9c1398e3a9b2f0ab49ab86af0196365c1a582c9068e114c03f805d015e1cb4416875b1bae3a747274dd780fe017498842ad81964d5c3578d97068e0d3422980bf07be0ff403f805d1bae08e411a81cb0476387470a826d1c1a00fc10d80790e2e20b43bf82ac9c2b032c1fe805d1c763a1470a837f007e085c731c0791c47)))) (q (q (ReplayFast.packedGroup 6 0x29c05180a902424d5c35787c0815b04849ab86b1015a021c0b4803126161ac4056808726ae05a400e803105960484011821d0e520f3c0b692d5112a079c38140ad8596029c05180a90242008c9ab805d0d5e37c46fa8219015a022444b8289047208ec1a3834b03821c42056c023014e028c054812126ae1abc6e087c11be5029e0538d01015a1d6c3bd40ad814e022c9ab86b1015a05a4019841101961722056c0a705960484011805d0cba19546f88dff1bea086413685cd0212178422685cf27ae22f49ac40a78242029c23992c30ebd029e090840d26ae1abc146834b05d60d1c9ad80670d621c1c056822b010e4d7c3ad930302da06dc0d992d5019a1cb4053826b112a36ac28983f7052e04e44f340a7814e008c10e8dad1cbe35ec7408e89007a04e411383df1b451cb66e8826b1b9908ae011821d045637ca383c121081a4d5c357828d068e019c02e86b10e82021c0b4935f01c606dc066843d0e5a02bc04080830e0d1cb609093570d5e0a341a582df05920174396882d0e7e1dc46d8811e8ee304849ab86af051a0d2c16f80231ba91d6e96181208e83048420693570d5e0a341a582df004637e2206c1210cc21954206847325461d7c3b893a506ba0bda239c0d70242008c9cc440d82421034134847325464cda239c12126ae1abc1348347004637c413693711be9103609093570d6211cc043816900624c2c20682cb0242008c10e805d0e8204241e7844d08924d0c30b8e69043208a4996474188e61ca609092a305224cda206c47302421724144840d0102020c735440d80460874165812108e617241448291079e042402e80af0e5220f4389840d0bf6505c72745c9a5464cdc09044738596008c6fa8e011be211cc21f8e0288e708640118e01010604849ab805d0d5e02bc9ac872d1b8237cc41682910eb64cc41a542cb8242008c9ab86610caa1abc141834706960d749ba82f68243008c9ab805d0d620b2c0908dfb26ee021c95181690ebe00c401980e301e211cc75c8411081e3adc065843d08a6114420985c904724fb4760808103261ebc0574473804604849bb8dfb0d62021c9ab816901e236d409c80e3004a00c4165875f043a020c3a08e4326b6399423985fb1d860a3c4ec87bf03263b0451fc4551dd51efe02e87bf015d27662238eb68f7f0174396882d0e7e4f9408f47418106008c09093771bf61ac4043935702d203c46da813905961d7c7088e7b26721c5441f87211d7a05b46bf84190121048616581210e821dee3bd93028f5f0174394872d107a20b43e4873f0f5e2a8c6f147af87be119a3bdc4531dd51d0609082cb004601743a080a301560ff422893bf0ef60ddc1c292a3097237f46fa8dff1be23b3402082191cc51d0616586ff0d620484045802326ae1ebc7408dff1c96035c9518169043203c43a047af85960484358808b26ae195432f87af254605a401984110f67114426547af8dfe1734011805d1c1237d46f8932f089a035c10c87af277e0e146fe83db27a21c1400681fe8f5f008c2288dbf1c051736011935700ba114ca0193bf00660e149438dfd1bea37fc6f892ed00820f6c06b821900f21c4c41e8729015e110470143cf9d0a397c2fd8e8e82430484165930282430f3c77582cb079e048452c808725464d5c3af86b102d203c42e647419bba1ebc6dc45cd8dfe3a04725877b1bba1ecc6dc4121879e3bac1e785cd25461dec165875f0d62021c9ab816901e21bfc3a0828b02423a147278ddf1b761ece10c87af859e04e4959477b80464d5c35886550d5e197c1fe87bf0b011d7e0b6940482430dfc22380830dfe1ac4043935702d203c407192a300ba02bc394872b0e5a20f441f882d0e261c0439f875b081a1d7c6e581211b4d1d7e358808726ae05a407880e3254601740e38017007a36b46cd8219059e4a92206c6b1010e4d5c0b480f12546397c6d58dcd081a38da3a0c6b1010e4d5c0b4802525461abc06693b5037216022e6c3cf00463804775837f088e0b2c0118df501ae4d5c35886af0b9a16043a085951c091d0635886af26ae16042c1802300ba0f841e593631c0517360118df1043217341458df3088e020c13780d7043a01741fe80af0e5220f43bd8229054d17361bf8023043a1ac4357862f0bd6380c1ef921707e62a2a239d3b327b2397a206c13926710f3e16584551c1a008c22a83fd1a0210f402e8df51c02380c6ff826f01064c42168c37f25910b2e011821d26ae01743588633059637ec9bb8ec3010e05a4708803301e236d409c82d1010209dc2fd8eb908223adc21e84511a023af476083df03264a72168c2cb0b9209fc73242cb8c664d5c35c86b10b9a0b2c9ad82811a423704045840d08224b2c95542cb8b9a008c9ab86b105960b4404584111bfe00cc0b442d1859618cc9ea85cd004608749ab8a591a4209fc7728de7254639ac6e681910d62021c9ab816901e2038c9518023043a017404184490bf638dc6d58dcd02720b3c08f8741103e1cbc05780d102da35da165c63327aa1734011935700ba1ac41e7808b081a1044209803500660ddc1c292871bfa38246f8932f00820f6c22683d30f5e1ec43db883d107e1fac3d487010ebe0e7c1ce8a3f0046087430385a31a3e01749768df3038e4c4c9aa8017042e0b441658473244d0f3e2e686b10d5e4d5c1e785810c66) (q (ReplayFast.packedGroup 6 0xd861b0830e9b8300d41e04dbf8fee1ccc389939d00f236ee00483ca90a31b5c364473590a21cd26b7cd6f068136e601381e69b6b060c3644db185920d026d6c315240936ae0c1818106ca1b226d3c1cf03dd368e9a580789b37166c3644d7f8dbe0d1a6bdc34306821a346b7c2910dc135ae1bc83cc9acb0d7c1824d618d1a1b826aec1a51ab303bc09a4d55831603a49a34d518f4a1ad26a6c6df05220d226a4c18b268d35162e183c29a831f7428a4d3d869a0d02392c08f0e4a08ba69cd2ad00e934d635a8d318f4a0d42697c389070e19a2695c18f0fed349603a92ad1871348635383069a3f1ba490d4d018dda1a342b586e090a34b9c9a3476f8eaa1dba426c17f0d91212e42387f50b1120d60698045048620d23aec75d2462049a424c69505f5211634a82f285e30bc432d82f890874c5c1e6483f8076023a41ec0e9024d20d603e9300824301f4090482d80c24aba100c44704011c16031870487ff020c1ff424584f20912414c06326a9209603e8da290471104a06482180fa505203cc05d00f101d602e807480ef017403b407b80ba01ea2dcc66d0b7116ee33685ba83fb01840fe409380fa024a117c081045d058603f8160879b018c1e6408f80fa023a1fdc08307f50f2e03183ca87a7018c1e943d180c60f42101c061040507fe03081fe824f017c093412380be048a092c05f0249047e02f811e87f3020c1fc409180fa024224cc66f0931125e33784968d3719ac34d469f8cd61a7a24ac66f092916f633685bc8b6b19b42da45b78cda16da37fc14b0dfd207e41a8828901720d440547bb906a1eea3a3c8350e8d1ffe41a87fe9037211442147c3908a1f0a3bac8450ee91d5641687548e7320b439c47f7907a4f6a37ec83d0df91e9e41e881a8f4b1e9c3d247958f4e1e523bcc7a70ef11da63d387688feb1fdc3fa47e58fee1f923ecc7f70fb11f1e3fb87c6902f209440b480d904a20323e2c8250f891ef641287bc90032094400470190a21c02408c8511021201e42888068f371e6c41147ed8f361fb23e7c79b0f9d1eb63cd87ac8fd71fac41047e9903e1fa23edc81f0fb5005e41f80168f5720fc3d54753907e1d4a35ac84d0d69211e42586b49087210c35a482b90921ad2413c8470d69192641586488e03209c32440178e02005a37ec6fd002d1d36030874c987303a402f92da97831a1c93e4aa38d5e49fa545c089248508c6044823084a7022412944098116102204fc085013d082e033820a8817022c205440f8116103a109c0670425083e033820e841b019c106421180ce084211cc089047108ce0448232846b022411a4237811208da373c6af0dcd1b8e35786e28dc31abc37046e58d5e1b92255c675095514ae358852a8a5b1ac4296452f8d6214ba294c6b10a5104d603281348b8b19cc2e244b18cea12c2256c675095912a633a84a8895f19d425746ad8ce21ab2298c6b10a61296622093b687fb06341fe4a3f80ce479a4f3c0231ac927660118d60917b008c6ae47c1804635623dfc0231aa91ee60118d508f5f008c6a64799804634e23bdc0231a691dc60118d2e8ebf008c695475b804634923abc6ed0d911d2e0328199029604d23a0c19900ca051495a47178e2e20b43bf82aa8e7f035c99c472f86e21b22396c31f04bd1cae31886c88e53160423e852e8e431fac3cc4711a24a0b3c84e43f7a58602b2113c83d0e9505a603e80d30486011404740ad82d202b40118d551a92020c0b5816d2546008c6a08d2f269e3494695826f00be064402183f7011e1c8441f872b044e35621fbc023047608fc9b48d3c82d30fdc140935b00ce02b4951808700461ac43308655032e05b4070814902d234840b58031087a4e2c10682f506da0af42ee823b27da35446aa8d2f1ab2349469580630106064406a8043083204821fbc0ad2546198432a82fb004635240b6815b26fa4a8c1fb8707804635121fbc36d1872008c35c8d391aaa34bc16783f3086e0fdc5e047038bea0c1a056c411015a052237fc06703320b8c09a40ad862602b22e6c1c9051e172603385dd041902b6056855da6b6029a289c199019911ce01a83c4815f02bc397881f0fd2157a056c0ad0823008c698440d8112480a056c0ad02910876145862e815b0874056930287ef1abc1958be6879f022435d92d104690876056821d0dfe063403f8757262a0b2c14580890472072c11a823b004634e4975934d253d0b2e0118d40852f02ac053422b8e5e02ba113c43f2681087601183131a7905260118d48815b008c69880231a9201fc31980ad011209fc11a823b0aba4a540c680231aaa008c6b284491a7201840118d391ab234d46928279008a106406a8121a656024a056c0a70c6602ac9f381488157008c1898d48814f34f4011c1212586029c3bd8022814f0484011935b01561d6c0b692d5014e22549bf8702814f008c090875b26064d5c0558087051a019c3578347069606dc066845505d6029c6e881931d1902ae090802326ae1abc146834b05d64d6c05392f3147e3702011c12126ae1ac4056808b00464a8c0b480330822032c99b4023815a022c16580a7014602a4090802326ae1ac43578df11bea02ac6f98289068e0d2c11c834d059200d43dc841081570b2c0118df51be208646ff80a70156028c054812100ba0874084932f26261c141ef8e02843b) (ReplayFast.packedGroup 6 0x22412e4ff787e617f27aecff721c60c4c86c8f5d043243b2871d0e320f20b3c86a542b89a6125e23884968c0308a430054298116021c2a19428a2b314f441350e787e6439a85bc39b04520fcc8ac50b58b4608a41f986029fef021404480871fee42d411f90b6a85311dc297542783660c2aa12c08501120992a11c01b005a079aa10c03b00e9507e37786e48baf175c334541b89ee505e3789404a82b3b041324791902e1e42a09c3032809504641588010b69503e4db8331125d503600d802d03d9497e042808924bd501e045808708fa15d4298525d918e182c4884d518cfa0b5c34c89db8e1e20ea49dc60b127526760458087129f11f42974947807601dc5228820884300ac05d8135023205340a58421128e00ac05d8135017a06cc1a049478366267492a89db11be251c26881b5129d276e92a892b09a206d4499499d8112021c4a9d0c7229e0c4c8c448df8cfa0b04193925c884300ac05d81350296053405e84210d820c8c19083410112501449e895311be0c9c8a4822913b5108601580bb026a053492a80bd0116021404381b30e821d2c1a081870d7e14cc2a99405130224f44ce89530cde0c9c80b918506a210846a854058d0e1ab2a00d31f09294ffe335902aa7f71a1c27b86f50d594fe614381d104194fd614093e8a7e7014c04f528d8c16185494653f18c1608a4420933f062d4fbe35e86b703b3075c0ec8668a7d702041359378a7d3072410653e780c2070c37e53e581c20db415e53e388920dfc2e783d2a7c3173c1e853df88164ef42a2921aa7bb09e40ca9320a7b7035c06c90f2a7b319fc36853d781c24f560cd80cca7a303849e5c19d01994f1e8ca83e523594f168b291832777066c141836306814ee61b6835f22dd213e427882ea76f47fc34d53b380ca13229d7c5a30b754eb620c84151fbd4ea69d4830ca3930e5c1f991c8a7531a1c0cd93a89d6f3adc1e553ab9fce04f47e753a9837e13bc37993a5860a1ab29d1c0dd1fc93b3622083df1d9a0f429ccc03b083202429cac055022d4e4e38f808ea71f0a0c15e538b8fea211a9bfc0d9087e4ae230ec5fb0c394df6044828901991ce639c810aa6ef060c739537585060d029b8c0fd25094dbe1af8340a6d702dc1a052b980be4ae29b4c05926cf170c0f6536180b200da9afc6ed0dc14d762d686930cd14d6613581c5047a08ba97ed2fd02494d5e0d0828906814d5629d92430b114d4627284ed077d0a5e06f809e84bb097c131818302da097414b8410a3e70cc48f691f30da54d163e891f10d9d4d0e0fb911ea68316842db53398dea1b2299ac5490d914cc62a484a8a65f11dc25453258ce24c92996c3030d594ca63ff8814878f027413343bd877a00841e353258de21b22991c053085e0e141df531f8fb2211a98bc557262714d42c553118a8611dc255530f906249fa838c60720e14c363e987fd0b6a190c24a530b8a7e0e6c214530988ea1394255530788ee12ba980c32b06354bee09692f78d2a132a979c69505e912b623a84aca5e320ac40b8602a5df11d425552ed876a1712970c6f70d914b7e3f092dba6f61a6a968c695025a0bd2965c5550a554ad60ba86c8a55f1fc42c452a58d2a04b427584c4a53f11d494ec55109514a6e2ab8518a04b40943f946478c8e0c72949c60b0c0549fe33c8698a4fb0a241a3527190621a6292dc6f90d91490e3f887f30fa64dec24b863f0d3148e608a84aea46f16ac2d48036a44f13449388494a44711dc294521b88fa14aa90bc2b12729481690286e09df714dc77d52058c52189c8b952038c5203328f3c69922eb4e5c1a85173837206bc06650cd822612aa853c68d0dc94276192835084a70a241295075839608ca838c0830102404a815d3870d3140969bd8698a027168c3014efb88e2146a77bc28926d51b9e34686e69deb01843db931b03e24c8400681fe9d5702147554eef803a079a775c5450a5d3ba62ea880d0c913b966b993bd070a4872770c05503d93b76770818b1db93b86770907103264332770c191031a065483a4edd831e06348534ed9a6661ec276ac0d901a2035c8094ed3879a3b3654f80789d934b9c38f4ec18ce607b275ec0d3083e011c0494eb980820f6c1e68eb7953e01da759ceb322f20f9c8b94eb387b60f848ba4eafa056173c8124e9d8ae63a6623e85289d1f1a343714e8d828e04d2744c191059e047a742c47d0a82158c2944e8182fe39ee0be8d9a9ce706043644e6d80fe018413c818d045939a60cc8363037d399601f80789cc7060c0c08d9a9cbf085c3a6425b84b61b2272dc56b0b3939669ce83ca9ca7152c21947118e224612727cd2f077d0dae1b9836b0d91392e23a84a89c8f189c3704e4385060384721473783864f0c39b81fc9c870d8c15e4e3b80ca06940664e3786ce1b22717c68d0dda15ac3724e2380760f9421180771c3b29140484e1587d201dc708c71d0f9e11aa706c17d0d91381e0c08e029c0b069c09a4e038c6a1b226fed25b069d37ee1ae83409bf30694141835d05c20d026fac535104d144e03285129bdf1bbc3714deb83520d026f3c54f0d91378e35585089baf06a46eb476f838a08bc3b781e08f13139c23a87889bbf0de41e54ddd86460992177c2ef05d219a26ebc29124453756385810a8e4b00ec06887249ba3108c0484dcb806a07b212ec25d0d91))) (q (ReplayFast.packedGroup 6 0x7b42f488bb221a085c7e148bb9142353445d54899f96173c7dc5487a7820a9a8dfd47b0785353606080652166475c16785cf237e35348f05479a90e51eca3c5487910a21e4a3d84cf10fd51ae06280c100ca51ac2c05485a8ee5142a41cf1702763cbaa40cf3302763c6aa3fc68728f551de343947105f2019c032802500320c0ca3b90771ee6422c4378139208a51ec08b5077804a0064a3d8117205e221443f84cf0bea21e2817c06700ca41dc798813f205d41de033813d02763c627aac06700ca3d5409e9076a8ef0be4343947105fe0c0ca3b945f28f7019423a84c6a8bf517c2f69479110a21fc2678878a8f351e426b84d312b951e64c684dd12b1517ea2f947928f6134ca3ec99303ee24a2a3dc93103ee26f2a3cc8b509a622b27a0c0651e723cbc7a08f330b9e085445d547785f23f0ca3882ff06060be40328025003242cc34384c708ea045c835813928eb17a4a2f547385f24ecaa2fc86b28be21caa38c2f9276651be06280c100ca501437485810d0e51ae23e84c6a8cb04dc06080b3037e514e37a940485f3514c17c813728ca519ca35475d8eba080aa36c0250032045aa35c0c50182160435881370ce202cc0df86f528ad51a609c909ea8cf03040598321037d519635591ae9f53019479f82cf1f510be627994650d421aaca2984cd00ce0194014801909ee13a4442889110f221fc33f853b0b121fbc8f886d3064a0be443985ef10d622241e181f707324482a32c4f70bd2222aa31c32d24c251861a7885b8f4a216aa29c6ab28a5517e0fb888aa8bb1b24a2dc5510aa60efaa2cc24d0579515e2a386c8a8a713cca2994558dd22f02a29c0670052006401385ef078607b48ce91271f36464c87d83db042e2292a28c0c1016606faa27c219042e43aaa26c92303ee2582a25c01507a5512610c886aa88f006401381eca88b019c032833705e150563629414a8871c643da83df079651060048076a87f09b441647058e0a07faa1ac37907b20f2aa0fc27b03fd4a7694e81169b47368c3e64e478dd6391aa07c42f26fb0e14204514581ce058285bc68f0dc542d613880d32641148e2919284907b062c41e4f5d88fe0e343344ee984e6080a74fc191024d2a8e2a284031d390a7e03185cf010617ec0e3829f03fe2a8c3b0429f853e1dce117877315471e6c30d429f853e451430d49dfa2ea1a7a4e6c453071a102a4e1c56b0dda13942ce49b79056205c2fe49b182b60c624cac067041a00b4066499190621ff42da498f8c42261634586e092fb1844213497988ea24f634a866891a31834468493b873224ce2d185b4924b04b434a88d291af1a3c19b941e91a711f426548d1872e16d2466c19b26f916ee2fe92b10d9d1236321848d0b7523263e38802917320ac3e2842a91571a5426048818a6a155c28a487586460274131481f8c1e077c14e824a8fe346647d083db23451f4692f825d8376220412e8916886b1a2c55144218a7619bc160833127e1097612e8085005e006c37a8421103e50144648933099a10d41df87f1131e257c4d289770a6e11c41ca849520321f443ee85150832464a3f8c25d0dea24cc210881f005e006ca028435077e133446483210ce23d743f888ab286a233c4be88749157233445588748fe323444ad898b12de22ac22e85350b121fc474f881a9167077c2de48aba41650e243ac53b0cde1c2240fc6f517811086464893b0aa61544299825d0dea1a1c2aa892510ea10842f785e911a61b8430984cb08de2444017801b078a0b0445988ab132a2644336881e9157022c044866f103e235c4bc90b71399207e16086830b4a3ba440f81f7102a22ac44c88b90c1242d2459c98b135226b4459866f0b461a0c0fb8ee891a7108405e80bb01160d2c388893d130a234c4db940f131626b4337928c930b0fcc4bb8557130924f64e189b10aae277a49dc3210dea19c47ae86c8926713cca02492f8116021c495c5470a59249e13987f6886b154c21a4925817a00b410544358116021449283ed086924960458085005e006c2f783c3087121d6440825d127a06ec43a892f1193151c4ce48758dea2f04464892b064224cc37a802f00364feca02887509e6249449d8553124e0efca1ac45d072a464a49dc66f0a6a24ec0428087030e040c98f942a91cf13bca02488184ba3d74463888111cd452e2a590ec91cf239c0d981bb01160224a1a85530a8e25dc4d289c304520fcc8a5543d8fb21252a1ac32113330214015801b010e045c0c34881918e3d7444088e78aa20c84a1a488191ce2204299853b0a6a26744c548818b0606cc44084d128792206440860b133150f6335808b010a47b4418881b0c2225f4a1dc553086d50e6308897ca1b3150486c54378846105480e54358cea496a921d2430b1550ce30488daa863021400d8089005a07b4132542f810a0224131542d89f212a292fc31f24bd4c2634884c6a427152498451458fd64de212ec25d284d241e335833123e9227e44f81df120d43b60458085086d438e2d185b6a1b3022c04385670a593d7605e80bb01161abc1a580ac910319ac440892b131e4e1c909497d8c1625f212ec421017a022c042801b011200b433886f504160c841b6835f015a239c44f825d03ce231c7ae891104521b242a9854711ea23fc1f9900f048645127aec0891eb909761af836d0642) (q (ReplayFast.packedGroup 6 0x1cbe1af81be86af06fc2a8872e845b118c22e845b07ba0f7c11686f90c620f5437583571142275449c88d493ab030405980671ee63dac4e9c157037d24e623e850b127214944ea8fcb13a63efa49cc0c3018201947e684cb0b9e1a5434883491f5224e24eac2f900520064a2884eb0786178c4ea43f99b260fe24ead2790b9e055c7d049d386fe4f8c73383f893270cac93648d587ae0f7c1ee80c101663ebc7ca947325f922861ea846308b60f741ef83d7045a1afc36086f90dd618c431a83570a1651d417c80c50182019c032921b0e52264c4508f6d1e6e3ecc7a5827b11a9264e06080c300ce019479e8f7328d63d3c34a824506923e9a450c0c1016651cc45048d580b601fc074818b258d22860338065005200641e185092646178c2e1813704ce228446a8f311e8a3ddc7b4807f031609c495d48d59e82173c7c88f131ea609b403e946e9143274c4c989d511aa19bc29d869f0c164e1a1abc0c50182019c032805b005216047ba8f3f1f9a09ec7758f5100fe062c399939d277a4f8c7e0422d87ae0f7c22d8463018a0304012822d1f2a3ec497e83570b02228436580651e6e019c7b6805b00fe062c1228fa30dbe3ecc13d941c86af352c7d880651e6e019c7b694750186030423b8543095e15d495a8f4b048a3e8c1ab86c8a56b352c95a52fd87ae0f7c1ee8faf07aa48924e5c37f07f122869428f4a845b0f7c22d845d08c60f5417c806700ca272c1168509026e228497e8f6b1f3e3cd443286a30aea3bac7a4946f83164aea97ec9cb07aa48941164eeb8182009494248a1914248947cf435786ae0d1a450c2f9005200641e18673077e51d406280c3018216042a286c911420c841a348a18a1204dc912806700ca016c7b58f3510ca3e4c3518191059e4bf236cc5451dd605dc21b422d805200641ea89cb0786170c2f18673077e0f7c1ee845b08c651d417c80c50182019c03294131e7a3dcc7ce8f67045a51ac2c086950a8a1b2436c8fa7059e24e44509489042a18cc7c746d981860304a3f422d80ce3dcc36c822d0dbe522493cc99313aa1a7c41c87f528dd08b60338f730386019479e805b1f4e1b8c0c882cf04f218cc7c7821510be08b24e5c3df07ba51d493c94131f3a5214a3e46d980ce3dcc0328f3d0d1e1b6434586dd2912272c7d354858d1a51eaa3ec67528ea0be406280c128d6160434a93110a8651f4364547f86ae0d22a3ec32102260c22a3ac0c501821abc358858113b149e6250947524f20be4275830ea8eb0f5c1ef86750e0e3e54250947528f31be49225475818202cca39c4eb037d219603e808310ca3c242178f98a5334ae4275885c8d4709ec1368fa10c663e0a17cc2f90d461aac45b84e907aa00a400c947325323e5aa39c3d5005200641ef83d7291a3e52a2fd44d1f2d22de351945f116e51c606080b3026e06faa37c53b0b153b4e00a80071da55196196918aa8bf13dc35184f310f122de45b86ab0d4522de35184e9116d22ce30788b2a37b0f9485448b78d4646f427b88b70d460be42798029003221e494cc3df07ca17bc1e1918ea37b1a8c27988b7237a06cc43c51bd916e00a400c91bd10fe17bc1e19471111146f627b86a2916f1bd43518671018a03040338065026e1aac35088b7288a0bc417b92990cce132c8de85809e433c841ef83e520b53c8679183d71e4146f6a339456926b14d494448b78d4613a48de945f0d4651bc014801905f217bc1e186ab126a22944569471116d24d62f785e9005200641e19465126a51cc0fb8f951f2e0f5c4b05473924651c61cc8f94a8df13cc3515465a8fa22b2a2fc2f9237a17bc35186ab0052006427983c3289a248ca4788a48237047408d92c4a89b0f7c1f2918ea37b1a8c35591bd00ce04dc03280250032421409c8117207d46fe38992cd079546f60338f6a9db33b6404849cb859e24e2351d1bd20ee272c43c85ef0d45272e83b85f310de1a8ea2691bf13961a8c0338019004e51940f6945f21be0db410d911ca8bf085c10c836d21e951368de9472a37f41dca2849cba37a41dc35180c101663f24a3781bf113649a40338f7300ca3cf400c8027139607b47b382151f1e0d747d382cf11c546f683b86a305f20f54a09946f0d0e51448df926900ce01941ef90b122760d7ca3a91bd00e60b3c45051bf805200647dc83d71f5e17bc8df54139f920f7c8ed50778d460be49d9868728f651bc1809077115a17bc45b9473005200641ea839907863ebc1ef91c483f74f0c38981fb0fed41de0338019004e521483b83df227617bc10b81ed221541de0338f730bd251c2353c53b09291a8ea2686a30dea504c343926920ee51fca2f46a38d461a2435385f528f11a9e34480c30182019c03283010d5a0bc437483468d4717d4a4582f90186030400c80270bde07b4a4883dd07d23e5c7dd8f610d461a9ca3582151f1218cc1a0924ea923248ca47c1f70bd22582a46c5ef07853ae61bc8eb8a9170be445d94858bea23b2a3bc0671ede446e86d821b223122ee03383dd07d23dba17cc2f9117651dc343947b11ed43760338f7121ba086c88d54778bea23b42678900a89b1a1c45a944d28e717d4452544d899e51ec45649cb8bca17cca264935926a07dc4e5547191c607dc48448bba8e25214180947305f251dc45d4d4d842a085c7c748bb80ce44fc00c80270bde) (ReplayFast.packedGroup 6 0x199c9aac65b09954bf615f92c78aaa4eca95ec0c301821bec3768348a38f035c10c826d0fee4ae4389800500e93c7e06280c300524efc706d2bd015925fe8e384a7894e0f841ef91ac894f467c1f4919c86cf3b5c1a2c3e51d890afe1ea82bf06ce3c7c1a2897f07be0f6c1f08e0d094e472a706c2bf06ce3c7c1a2897f02fa383295dc1c7105938361ea83db07c2434c37b8e0ca1a73ca47654e0d80461b224bfc2bf06ce3c7c1a286f700ca009c3978e0d07ce0fa48e1919d215e434c09e910902a225fa706c02307aa475c76d83e5238a129c70650db842e1cda805d27901ae019c86d900b007e090c4108a4500e949e614a821928ed0d1678f8367057e0f541a292791f723edc1f18fab0dee129c6a78e0ca4f30d141ea92791ab63f0c1eb8faf094e1bdc7065279868a0f541ee83d91f5a1bdc93c52b5909e370a93cc4a71aae3832253c0290032129c93bc54b077d471e7cb8f9d07ba3e6a867c3d91f110f2613681c30486048404983c90e464d4c0ff506d842a50fa835c47526610d1603283449e83030c013823b04663d04780823d1e093d0611f82431ead3ca601480190cea19cc1e14f1f9e3e0afc7a0906b1f8a3e7c1eb81551e523ec2835c59506cd41969fe80a6a0c7009400c8675022d3d0678f83671e820afa24bc537092d3d067cb81551e593c7e1b382bf1e3e13941f28391004a006478b8f4a9e3f0d9c15f85951e3d3cb6272946c9e3f3c7c1ef91cd1e57054c794c4a528d93c7e8e391a11a4f12946934f19894a3c5e0aa81169a4f0554a3649b98bc60f0a45dc21721f50e061c0910c90cf153c725436786ce2402397c067227622ec89c42cda2160fa488442bf859a0afc791836710ce0d9c15f8f2320c20fa41668f411e463c84033904107aa35141c0903a859b0afc791906107d2418c2ca9064857f0afc1b382cd0e5d22d610c88b48e5f0f6c1ef872f20b9219e442807311691cbe397893920791cbe03390430703085c45a42cd857e0f841ef906d0b2a41aa15fcf2b057e26e417c42bf86ce3cac15f89b91e3a0f5479383dd1e82489479442bf857e26e444284e113890afe79484b3096e26e40338f1900ca3c546938f1d07aa016c43389c51e4e3c8422083810e5e0b3479682bf0b8e18cc78d80671e3222d42fb82150b863c5a15fc867057e26f2397c0c10166036c78d836d037d0e060328f15018202cc0c8872f1e3d0afe1c180671e32019478a8d271a521d7c02d82cd07023cb415f85d68707019c78c827b04da3cb43198f1a87034c8498d83d300260e0c1c092f505a6433a166c5cf04f64c8498d83d300260e0c1c092f505a60b34867c699137f1c0441749b98b2a3ca41ee8f26915b0e442cf85bf137226fc30385b486cf160c1ab88ad06ce3c9a7e0c7b5263648c4990800b268d0d9e2c183669f53128ca3c830e9ea7168c30385b68b971a7c4474367915a0d5c17c8fa90b1e1fcc9bd874702860d9c0a881531f390d9e8f7888e8237198c32b84c681db18d43648367061d03ae136805b26e64de4a1f801703e217442e580eb01da07f4380811b105e1a6444748ad915a3f041ea82f91ea6055428484a30cea51d47d14fc186ae3f041f08f91219d46e62d085b4956b09e455a50cf9f820f841ed88ad06ae0be403380272396433c869c5c31dc1433e4608fcda21a085c89f4fc1915a0be47d4835723ad3ece348947a9f53136c26784dd1336044c4474fa393a6519c92d48ad86ae22b48304f778a9e4bba456c35707b60f8482e88ad1eee3e8ca23903c9f47019c821821705f223047c8c69f10721fd42c749d3818202cc4e94f7780ce410c17c83b50b8640f410b88c111521a7c29e9240915b0f841ea83db20ba019c82182f91a8a40f410b88ac9eeb055ca334f5386ae41441ab8f7502a63d4a7bac357235a3dd47bb82f909b6133c089899a9eef0d5c17c888f09b646b27bac357026e13748d68f5387aa0be428484a51e9746746a4c3db2325351601480191a8922b6460935511590d5e1ea82f9045a0d5c7cb83e9289a467c6a4904f094a487a6a4c357045a3e5ca26806521361174231813901ca3d2c389871525ce4ccc7a9901b02da35248614f539f2e00f40484f4b9f2e019484d813900ce448c9e190f91273170ca2348d58b8609640f5435788b60f941f4822d07aa235409b835728ea0be406080b328ce06fc0bf83711b2649dc49c4f3fa37209148674d938ce61b221abc8d5026e116c1f4822d07aa0be40328d9302720d5c8584d93845a116c46a83e9026e0f5417c906306af142433a9475018202cca338356927300a400c85090786471246ac45b07ca0fa4116845d08c60f54014801911aa24e47a08d9307863cfa7a0c0c500ca13ac23a9413262248ba6c9cd9307ca0fa479fc1572389364e1f485c302ae364a789c85f0fed364e0338065216244ec831910b007a03949e187130e2a4b9c99993470316434c0b68091205124e61f283e908ba0be4447887d0d3e20c441c87fd0fea24e42c549d58cf21b3a4bfc21710d524e635985330a7621fc23a84af076a22242da85a3111923560a8886e88b7117417c845b099a136c26784dd12fe266c447854f02a24bba22dc22d1f72055c11680671ede019479c845b08c6030405981bf06be3e940c882cf04f209147a6816d02d63c34791807d01ca4bd2450c09d0875))))) (q (q (q (ReplayFast.packedGroup 6 0x9b441a8459069a1c8c9a981fd05920c223a8c06500ce421c13683d51e5242bc059805b003205b443690730ea21d3c03f818d0f0208ac21f82a7215a08ec217809e90db0194033908704da1ee406280c300b6009c0b6907300fe06341898161211e142ca078233215a08ec21f92a1069a398a3acc06500ce421c3dc893920fa070c13686ab02ae3ca41af886d059207f43ac933308b2398c7f944598486023a212c333015e22a41b389391b7a1aac0ab803d00ca109406c80750e264b9c22c94492126039474493b922de274c4368595059245ec45fc193023d116649c86ab115200f40338065210e4464072806500ce421c06c815710ba016c6de80750e264b9c45f913104de06443fb8459087e21f4805842f226d22fe0328067210e055c1af886d13a60b242ca811f032644f2436c35f06111096057833302ae22a40339139289245da1b3c333015e040c1ea8f2d06ce4894090c55102410d9e19980af1e5a1aac0ab88bf0272223c33584cd06ce22a401e87b90b32166c36483691cc638dc191816f1daa487443683090d3e21f416488310c22349440d90d1084a3ff245fc065237a42ba454c3d511523ca41b348a982063cac1b688a90d5622c60ab830e91530f54062802900321cbc79683bf07824c442e18409059a085c45f88a911620fcc8e983e923a93cb679683e907ce470a796d1c507ca475a795c7b90186154c701832327c9398e73189d29e4f154c12d4f2581ca3c86243810a9e2f042c2438d449e1b12841df4e3786420c8c06180b31c6d3bae19592b49c6f0af439a8dbda4f251dc6dcc21721dd266e00c80271d82388239ac0191b710cce05783331f2d1c8604081c7002d0cce39a8fb900ca3ce4072899b1f6e274c1a680651e720d7c7d2819100ce3dbc1b68f8904da0b3c09387430e420ccc36580db1b7a4bd4122807d1e9a05b47864dbd82ae519c6a787b9018a0304221843f1f763ed42c0851d1b79349e365834893371cd47dc81570d5606ec18745978b2e4eca39ac3d50e6a121c014801909263eac1df841309aa133c0328f390276039408180c30aa6266c78680431a4e3d340c3818b06464d1c39e93330122034c71b4d27899a353c3dc816f0d920dc496380c101663eec2cb81bf20ee27124cdc3d5005200641df855300ce3dbc0328f391a9e1ee49918fb51f6e020c21f825b1f1209b406d92b903163baa39ac0651e7204ec081899b0e6a3c346938eeb82da3d32693c1031336019479c813b01ca062c9a3873d0e164b5c39a8f0d018a042c0b0804b1f56503c7da85111a4e3eea73dc55125dd349e6a787b9018a03040c181810d92165c37585808e6b019479c80e51dd63d340c587351a4d38de9f28f88933713340329311099215542b182f9131b263426d899a9a4f010c0854927805200642a49276857f249c38f41f98cc612ba0aac54f024311d425740af824202bc78d80af02423c5c97e8d2702aa1aac1ea8e37057e15540328e7b0a121274265865503f13c3e1eb8f709e173c3c1eb8f0a9e2b3e1c1eb8f8c9cf7048405792fd057e3c8478a854d1a4e39ec78b4f21824202bc78dcf971f2a0f5c7cd4f1980ca3cdc1eb8f3a9e2f3c847934f158aaa01949da4d27804a006433a8f171a51049616481248793154c257412187920f940908023015e4bf48ce906106ce349a71bc4a30a9a14226ded2e11f45349e3558155004a00647d481168ebf1a4426540938486024a1e4c121004602bc97e82bf231e416c7628e812386110c06c815500ce44cc03290a9018202cc0df835f02d63cfa1c1c8370d3d07e6a3c8695061104861ef83db015e4bf482e812102aa3d2a090c3df07b6008c05792fd07aa418c8c986ab024214242518fa282433cb497e40afa5fa0f540148019015e0efc275801907aa00a405792fd1e561aac1df849b057e155403284cb0d2a0c2a057cf2b25fa009400c8f19015d03ae3d2834e815f0e0c3af82bf015e112c79583d51e524bf4266806700ca3c9c3559037208636f40c981211fca10c4217906906fe096c824808304da086406b805b238e4c8409b806d263603ac1e9801103f24bd212dc0c301660dbc15e863504b504863af83d51e52104c01d80d1079241242a9812106df0dbc71b412180ce410c06180b300b60af4319823b20de09ec09043c981a200ec033904300b60064013821904da0f24090903d0476170c0f54383857e02bc2258f2b25fa0f541ef8d27076a0e0c2c1922487073c941da838300ca3c540c9875f08260f5406180b300b640e406a80db1dfa3c6c21892250b360db415e90358646364a792c07d01063bf42178f249a4f3cac97e83d5005200641e184a10ebe3ca40ab84e51f4502be79583d51e524bf415f80c101661ee46939061015e160c0ab81bf244a519c1b88f2389421b22057cf23208e1aac03290350326110c06c806720820f5402d8029003202bc82f93210e664d2c9a987cf20760f0482cc41308d140ee2e1903b042e070c9e181fd026e0b24167830906be416281cc7330f9e11a2057c50b1e46411c03290350326110c06c805b015e01f403f8fe102da40e2823c067208209b413d90470c66419a82fc0c500fa020c7f0940f20bd349e7958d2725f9507611491e8a7fb0194331865709953cae97e93fd1e5641429fed3fd25fa0f7c7958f1ca7fb4bf4795904ea7c7) (q (ReplayFast.packedGroup 6 0xccc89f91cb084a25441c08e0322fa1cfc38992e71d120d42212c067227e0db48be821911810e06014801928b50cce1b489510646237473b88c084b7271496382f8845b02bc02582cd07be0f6c1f0810307aa01948e584c90aaa096c7c8822c84b7019426480c50182096a116c067227e35141c0410b9baa1cf2025c2cd015e040c02583dd07b23eb411683d5018a030403280290032132408583bf04b74c44a428580845b0b3402583d907ba3eb4057813b02060f54116825b00520064909948c84b706d4447422d809602bc09d810309aa484c0da887e821701942648f770aaa0be44c684cf09aa2712025c22d00920b3405783d51f860f5c2208faf094e012c493833304b6042c072805b023e4be439e807d0106000c3858f111f7e10bc436425b9ab622f406a80db1e22096c7c7410b87aa0b347e183d71f5e012c493818b1e9e05bc085433381820b2402480af01ca08b47e182cd08820ccc06180671ee60b3c7d3834900960f541eb8faf124e4af472d404b80920b3425380af01ca08b47e18441084a117c95c80c1015e0124072822d059a3f0c22084631f4e0ccc061845b05920d240258d5b117a064c0c594131e9e1b5c2cbc1710d91116e02482cd1f8602bc072822d0882117c21284a700b64be40c9845b1201129e0338f7304da09ec7c786331f95117e6ad88bd08bd118e2128d5b00ce3dcc45e805b04f20b3c0c892f908bf118c22f80d501b625d47888f271f1d109603e807f1e2205b47a7433380ce3dcc02d836d06be3e3c7d3826d01b60b3c0c892f910ba0bf443142d38dd61b22116c2cd045a3ebc1eb8fc2845b04dc6ad88bd00920f5406080b30052006411681bf28ce0dc4a2e42bf8cce0bea116c3d50092356c45e8927045a0dc41b486c8845b0f5449382cd1f86012c085cd5b117a165c364404b8882019c7b980c30182009c0c0816f06463c447a7823300fa03547c08273062631ec6d88fa6809302bc024804b021604e409d8f9c8217012c16680651e6a0f84850404b815e0124166806500963cd41ef9468809702bc02481391e36012c02480af0272350c38382cd07aa3e6c220810b28e2249c2cd85951f3e064c116841310ca1b240338f6b0186016c013818106463c2411980d501220afc7bd422d805200649a8410b87aa00a400c81bb045a0efc250810a845b154c085c049026e02bca3381391a861c1c92d404b809202bc09c8d43026e1c1c1ea80c10166010c0258f091f2a10940c086c90b361be40df4049859a02bc1ea80650032009c1998f3501ca25fc7cd83d708823e54116819305a63e0c085804300923c2446a8f5a8217042c36e833307aa02bc0328f3501ca3e6c166844107ae3e541168193094e1cf438580671ed6016c3978d451eb6070c00b837f1f3210bc78480d50d464ae2397c0651e4a3cd2085c33307aa02bc0328f3501ca3e6c16683d71f2a129c39e870b005200641df83c1090e170c7ad804902151b76253873d0e160ccc1668f9b07ae3e5405780651e6a03941ea800310ca104c43642d380ca3cd40338f6b0052006413680db25724a644328413077d08b619982cd1f360f5c7ca897f099a019c7b580651f3e165411682f9138a0b4c49882f1064a4ad44e486df0dba3e8417b85cf0cca17844de42d385f227147cf80651e6a019c7b582cf05a63e4c95a8699139220c436f86dd0ffa3e842e789bd115a1782253c333059a3e6c1eb8f9512fe133405780651e6a03940338f6b1d123e4c1ab8f9f0b2a08b417c89c5256a272436f86dd1f42173c4de85e10cca22b417b8801126220dc169869886670ccc06b82cd07be459c19980d1059a0f7c38383d512fe3d2c750901f1c0e1096014801908623c32199c2cd07be019c1998f4b224e4f0c49c90fa86671c541998425015e0b341ef8065213e03941ea870b266600f40148019106a104c2178091203d109605782cd07be019484f80e500ce449c38a870b0e2600f41ea91a501060dfc9f38f1721f50d9e072934686af064c9a34333859a0f6c1ef9192859b0ccc1668357289a46721abc0af00ca0b3484d83330272019c8918019004e467406c83570e264f0c9b390f886af0b3419980af00ca426c09c80e506ce467406c83570b2a46840c98443084a0c94973811f05924f14033912300b608641368f1286af0b3419980af00ca426c09c80e506ae46840c9934706660b341ea80af007a019484d8139233a0364072806722461cf4918870b0e32042c9e184871a8a43e2212c0652136019c891805b05e2460c13c82cf10c64be21abc2cd00ca426c1b3919d099a019c891855505f20d5c4e28425094e0c9416782f11261129e8b2918306c6252c1a9c353272e1a7a212c333059a46742aa835700ce22d489143678666129c166c333015e22a421282cd22f20fa48bb42cd884a0f541b38f29015e0ccc01e87b901ae1d4409c80e50eb21cbc10c826d0e7e1c543858939059a1cdc164886d0862060436483711a4121b60148019106b3c841df47598ea204e406b803d07aa1cbc10c873f0e2a4ccc3a98939059a1d6481383e920511d660e1802900320244121841303c216cc1e0475180ca42c41f490ae884b0f541b380af066622a401e80650d5624e46de8425027201c4849907d0eb2429441a8ff30ea205b40739072906b01940338139210e055c01e84598386) (ReplayFast.packedGroup 6 0x1f743f74fa5804207b27d1c64b0d913e4626884989f17009c06182389ef70ad41334f778ce24ce27bac0c7037d3d8e91f869e909f213c34c4f518b4a18543024f4d8b9e036c39b4f4b80b210ea7a0c3af08753cfe40b88570da13cee8ba91ec9e73413482b86cd20a93cde9bd8dc29e5b19ac3378b909e57065c0664f29856e2182793c81b1e4b20c46e14f238d3a47a2790c04911d93c7e26784d119153c6e33c92009e33170c1334f17a59e099a4acc04912b13c563368f0c9e271a143724f0f839607b239dc73b0da13c3630385a325e13c2e33c902a9dff4e1c34f4ee9860e3a9276ac4cf09a22dca769c4d109a6283a14fc26b053d3b3626f89de9d6f1a048f94e8d81b2510a744c07d216939a603093dc9cc70364766420181b20802456c6071159024e0708e68808b0114049472180c21c8271bc537285524ee303893a92f319d44bc4e23889a4f826e8c0d51ba1382614193d69c0314d494d4dff81aa388a1ffc44707fd20a613b8828904b00ec4124df38cd647d26f8c5492859221602c88848fdb068c3f648a18aa622826f7c607275d378e1969260904303444104c7b80fe020c7008dff010237cc9ad8df12806382432e865518f53756061806500521ac406293bd00ce4cdc05649bf8dde26fa291c1a30a45157e2ec855e91cf1bcc4734dbd8c2250ca4c7c6eb131d36e618193fa9a8b1ba49274d278b9e1c12692c4e71c9534866908f63043243c2690c215042e3e2a63dc5cf0bc2242a545c4f90b3929460e4820a93a722ac3a049c589f211dc99849bf866e42da4dec4f5099126e60ef860f268126461408210931b1ff43b14975806200740f647838f06000c0078eb692a31a346f7494b8392083a49cc66705ed24c61af93a8924f0db43ac47059da61c1246ec45503521b7c2c048d5838e3ba245bc68d08fa15d426048b58aea486a456c39b275d148e07f85229153070c13c81fc910b0934436c5c3039607aa435ca5100e62ada432c4770a55218e2d780368e7f19e439f48618df218da42ec1d1151520d607f852725091fe688d82191b711fb622885250b011eae07b933a8eb303840df82bd0e5f153419192e08dbb00841c2929c8daf03bc16e8e8c8b9706941a445998392084a2afc6570c9e1974331927b08cb0a04106445987c6108c02380d508820de4a1a87b126361eac3e6839d09a61192199c07f01d2062c96242cd8c1a16d212dc67b0b42264434d410b8b4203b64df869a815f221403284d1111e13242aa88b68097173ca0f404980ca0b340258049015e0f841ef90b2815f019479e83dd1e750126032804b0ee2012416683d5015e096c0768d2d0dba042c791922481db01943b883d5005200641ed80ed0666042c1df86dd1e450cce1ea83db0aa603b403287710e5d096e0578f75009103b60328f291bb102be02580af00ca0b3408580ed12723cba076c065009602bc1ea80490ee20b340858f29124e1aac27880ed1e66019c7988215113502be1ea82cd0096042c02480af007a0f7c3558065124e3ca43b881571272166c83f80ed212a035c03280672112085c0ab87710d920da473184591fe9042e0328f1907b60f7c855404b859a012c2e5833307b60f7c0858595239a064c2af410b80960124166833307be1aac0578139007a096c26683d50215157e2c180af066604e416683db04b6012c26680e50206112c1ab92130e8a13bc43f87ed111e157c3a8869e866702bc024804b04b6172c36b80650b2a118c16685cb009602bc024825b0dae16543ac85990b3603943558f1f06651d667d883d71f890cce225819306661b2407683691e2a398c1368f0b061201f406993488daf040c1ea86ab0d47048428445d18aa212ba2e5c5d10092012c35586a307aa096c26680af0eb200f409c87f90dae042e085923f0b951fe6014801913711d661ea80491e3e012c49c85d10d561a8c1c8825b099a019c1f58f711eca1ef441b87590b2a1a449fe85e10c661a7c7c6821511811d6679486ab0ff117462e887588ff3142436e94671e45174602584cd0d460e44057813907d61ef441b806700923dc435582cd1212174434c89128eb3096c437458f8a6e11c424a410b899a039444285090b1e121c08583568ea320c4116c53708e208b239fd26b0d9d1cde0e1906c8d470f5412d804b00921a8c794802900323c7ca3386dd0e6e3c8c1df47379e3e3ca490546a38d460b341ef83d504b6012c02489270b363ca449c86ab1e3e110403386c901da0da4731832302de3c0c78383091e823bfc06d826d0592218463d46a3859a096c02580af0092040c351921309420f547948f1f1f451cbe36486dd86e2274a36bc10324251a8e06a8043011a0f7c1ea8f2901ca00a400c83bf0d461b5c3558029018a4efc209859b0b2a47f41b4816f01220c2439182c925fe20f409381931ea11b5e1ea8de28d470f540148019077e154c0148019086e0efa253d38b0b21118e328864b0995117e0f385c488b7154c21c442585924d5a1c0c61f06ba349a199c0671e1e3db212dc04b02ae0122116c7d30929012e11681b507aa08b4166804b07be0f841ed91cb124e019c86980af0272008c02480c304b645f4701886b27ca095c7e6425b80ce44fc09c9448845b4b1c166822d04b60f5402583e107b6434c057813907be008c072804900ce0be42c787f90f4a))) (q (ReplayFast.packedGroup 6 0x4abe228840a8dfb2bfc785439f8dfa1ea41cf4ca796463c9a64ccca719312f8e238839508ba2f8c2c783f30fa652c495754d388e20fcc2678be3872a117424a84270f8a1f5a56cc555131d2b5656a86110c122b6256acbe30c162b52920d2410d3152a6a5486110c122c42a54cca10c162bf28f9d1f329522b2aa68c187299f037404f548d825a21228fdc47123f53266a46853d0a6a3262a46cc9b0a723332116c22d15ff5234304860b15fd2c8e59186090c162c02591ccb50c222c8aa66c55715c10a7e8d391b508920a7aa63d4c71459532e26884d509b2289aa64c67d0cf62fb2a63c4d309ae320aa62cce109b631caa61cbfb099e2f6267bc53b0a6e33daa5ed4bd1855530633d8bb6a97f0a741a74ed59daa2dcc5d384cf17213b56a5f8ed509b62d9aa5fcb6b09aa2e22a5ec4db1819291e5f484d517a928ee29b8c34945b291c51684cf147552ee2018432a49f2e945d48ba7249e1cfaa5cc04910f152de04b932308ae03327c8c53b1f213f1629b8fc4853f46cc8da90a1233e44a48b4914f234e064c14f54b58cf219f433d8c0488bf00d401085a908bd52ce26d89fea9632eec2ab8b9aa95f13845b554ad8aa2044c0d893f3030d52ae2288453249952a63088b80a94f14f429a8b78a94b11d485a54a3816202ec0df54a1810e02140c350899ae64224265549f830e03740df549d8a722c02a4dc38f006d526642087dd23f5525e33982d2a92b0ed4a49c38508152cde59b86090c162c2259bcb370c2233224bec45d12f9524626f84db24aa28ba253c4dd094d523ea4786090c162c1aa47cb350c22331aa46cb1b0c2232b2a30d4610da151ce2a8938788ea51ca286cdc31e4e20bc8f8850d270d522e0e781e6a913056c28d4cd38a7614d46694b2f84b62cbaa3fc385081d4936374924ca8fb19ec9ff54778c1a211aa3ac60f04b532a629e8535195151ce27484a8a8df51bc29c8535196d51be67b853d195d51b65f98c3b065a340aa35c6930b5e19a2a34cb7b0a722e520a1c0730285519e3358efe9963519c29a853d1961519e65c853919f1517622e8588a8b7516c60e85391869516e29a853d183551462668e4aa89347fc34c544783be29aaa21c54308ee12a4988838500ae0f02572c60715c950fe28084aaa87b0cb4849858506a2216c93054359a1214f465f54338a8611dca16c05900aa12baa15c32d2569334614e9214993f334429c8c9ea56318548fa92b127b1507e66b85391949327630486071939504e6b9840f08a63ca48e9540f961614d458654018cf64e229f0c60927c14fee1c893b78c0e4edc49953e1a3ea4ac49c353dd8c1e206a91fc399247d4f5e1cc893b278f50f440152738aa649ca9e2d22912654f0e29b853f16f14ee610585e099eb14dc29d8cf4a76b14dc29f8cb0a75f1ffc3d053a980b20f0a9c5c54d0b3940de81b91f4a70f185433f86cea6cf11c494c535187364c329a4c1df240148fe91f87d709294ce60ee9200a66f14dc29d8b94994f14dc29f853b194d4c7e29b853b19f14c3e2688bf695cb182c57252fd8a961672978c53f08514ba62d0867b24014b7e303860b158d4b6e4dc8a78a58f13445d152bd8d260bda94ec7a51ced4a6e23e88aaa53319bca0052798d2a04b42625277977a18545da518fa31e2d8a935d2e9159d493e5d486151745493634286e09e1b474c786523f900224ca91cc67b0d353c368ea840a915b184c31b47c78cd64e22214c39b0c1219bc42388271e1a1f1c3ff8429048222b2913c82b102e47d2581c6071605474e01a802123a5475606580b923a947d62d286150bf947ce3058609157d32ee41387ff05992c1665d860f0c1a2c1265dcb290c2232ea581c60b0c122c0a8eac2bd2279474e1c6838508bd47362e285f1077d46f60248922a31f18545ae517b8c12181c65951798c12181c65e5177a61a4c3a8b7d22d081544f62298636a273183412d500b8c12402a24cd31f093140f681e8bbaa26f29d453d8a770c2a4f62898c6071035446e5fa91ed1a0503b623880eca23348a42db50f1852218da4dbc5a30c0e26da4e9c9d3099142d635790b4a1a7434c63e84e11481434e26d84df145143460648348a04b40942c550b58d1a19a2859c033277942c62a783b7247142be18f8f76a15b20543ff8932a15719ac3368baea14f1bac85350a9864e3cea789c6e91e254296024896c92d301244b4509580922502849c32d1e75258e0248962a11f19ac4895089819204d2843c031006608e406593bca083031c0649040a0ff06841a3507d93b2279c3668148a0ef00cc0108116a0e719cc04e83230aa622843648f198c6a3c62837d395250a061a1d6c3ad1141417e014905ea027181c809506da5c61a6282dc4d120b61a7a834c30f1c2d419e340832d0da141860d580cca0bf03149de505d871a4ef282dc55310621f4c9135057a42e18da82ac6910981412634885e081db169433d80ec8f271e4c77d50478fb2200a821c4530516410611c803527793cde79b8854a07b0cb45a5503b90621a6a81bc67925b62052814c8310d3d409e30a87f0a0171694978488188e222027fecb5716aa2d645b08b631feb11c4440867925bd3fce24086689f9b132c260812b0a113f162388efb249a12527dfc48102624bda7ddc1311f6b12040804fb180b207b27d4c4cd09813e9e9e38f9c8fdf) (q (ReplayFast.packedGroup 6 0x1cfc95a833118072f2c30a8bc8978b463c5af4619a50a160430c94bd18064bec1838bc51cc61b3422790f7187a460a601d4bd2b223f240ab911a8c3304dc30c8c03099a5684183914121821b3486551419cc6110c03f818f1e9a44b48d18fa122da01841ee80d70f05398e8d886cd230d300e97d8c03060e1b3422790f72306461c61ed163223e30f47c94619a2821334ad083071cc646dc30c8e6ca2833f24a6181571806446e89591a1221f173c7314fc9a3c6443c8bf91dd23b645047e491df089230f62e7821522352fc604e822517e256242aa8c3c91731824337845d11712f9e8f48be6ab6347a45ed4c3d990a30f45d455af8a7614f465255598d3e2ef261ecbbd0d3e20e43fa8b850a7a162422e8b7497e332142c08c3d25f62fc288dc0d72ab12fc664c8c8517e220c4aa6911b1a3a325c6778ccb1a26534e30494d2ab5b1b347a6807f21812ad689691011f42428c8b6918d042a035c55a4f4d8d9a43dc8c1918722c63d3488f55ab843608547b547bba6f61eecaa68c97199621acad4c45d07d5569e8f48b4e90f301244b4895d128221e4ad2c32b1d9956160668165033a14aa4f0c3232b0a19cc145821d04720324229803524fa02b4ad283be9393267c4f084d113912a0634a8481058a19a253fca7f0aae2a02ad2c5510e552a262a891eb006e04442554a8395062a2261dcc9918763112ad1c7d910722ea48f78b74ab2f061c0d59284aaf72e145d48b752ad62e4aa62d57b18893216acb8c852989568609684c8909323742c081a7109155fe5d38b9d0aae55fa39dc73b0cfe2ed2acfcc97072a33ba93ac69524e956765c28b93072a2dd23a8c69f173e1d445c9559b813a50ea5e2cc031789566609682f0a9874bec284473b86561cec18d4befa9862fbaa5ed4bd182a30c42678c44a97b52f426a84d11821565e64b8cef099e344a642c4d509a23212ac0cc57182e13546194c0397ea300c429869d2b2e47a45f74c03a0ce560433f8c02ab2f1a743e9858f23d22fcaac0c32b0da12fd6195929097e31a743e98bf50b1e47a45f84bf5a3d22fd261dcc3b2b012f16ac88c3b17872f0c93f88310fa6163c4838bc4987b315c6288c33187a1d449375465a22e513c7c1516b858e34ba736d4651cd92a0e8f48a82a1ff015c08b4e6d9f3e462c89590c922d643fc06b944f038639b2731d0ff1f3e44ac8d091af007e513c7314bc3920e2f0aacac13325ed30ee61d85571889564664c9590ab272fcc5f28bef17b249645fd55919e6e5604622558f81e603d4334558d817203240df506183624182ac5c19b068d054e0a98186ab13151c294558788fe0e3a91ec2c103ee48f2ac2c63304bd560e09684caab03309461d8c3124b23052abfd57f2b023cdc5b98b91170649645ce558196ea2e7c5c29259172555fe5d3873f175155f62ab8cd518f255ac657557b982a3094ab58c30aaf31aac8c9556b88ba55aaabbcb5916a22d5c5a98b550aae4962abac67b18a155ce55581f71a154b862a692e0aae30194060834705e155be242852aaadb1a6c6e194c0a2870cc459d50bfa286458c18990beaad70e5426791ca9e6f3cdc4ea5569812a098aa0fc323012a0ad413153b5a76a507aab3c6790cda4edc2478f26880310049105565886e1006772840107e948fe5b884e1247d28e650184e116cd27b651c84d509b227b251ccaf109c227ba515ca3909aa13645154a3998de138451c556387324f12ab0c4c71c0a1302aafcb510b462342aa4cb9b2a922e021d5c54d075612c4aaec17b0875556e5c28539173d232e02488caaaab0894aaa555987be1c12aabc3df0f0555561f88602aaa70c3c17b55518b4617f2aa7c45324315536a5a8698aa97194c36440eb853a03aaaa4c5392055551e141834884b70e4412d55458ad6263a72dc6ed1cb5550e0ef922aaa83153499254f9836a24c2125d4f9049554fe42d86d0a65b1bcc283932caa7b54f429b8539194554f666a853f195d54ee1cd839918b548163769204aa73154425555378cd63c9aa9ac5570b1554ce2d285feaa63182c793552f874a0e3a844d0372111526629c9498aa5b1a4433488638b5a218aa95c67d269154963369524aa53283492a8b8ea693168c3039348909f19e44275527870616daa92c60f1e15548e19684df1e7547fe30391feaa431334977551f89ce4bbaa8ec0591b4d546e3ba879eaa33183c3038b34aa2f137c34f551581b6119aa89c6eb0dc9544637586e2870720041c1550f8dd642da856d0ad29f9438e871869e9623183c3038b10a3ff1a64871d1ff21c55436314870c9a8335043fd550b8206541a98fd31f19c14866045921899af14ec29a8cd6aa131ffc3f9550789d24bba214c3f30851541609c9096aa0714eca0755018226140c2554f3f9e7e53f2a7fc61515cd53f62d185fea9f70c0435654f98ef22012a7bc53b0a6a333aa7ac53b0a6a2e1aa79c1df13c553c60fb85d4a47f49545064b05899e48fa581cb03160953be26e8c70a9db135c5b554eb8c26155492654e985162542a73c613064a3512a72c66b1e154a7694e86b4a06f11446b9450d8a1a40daa71c3f1072210ca5f1c4cf17c549661ca845d099e49642c747d58fc21f542c754e180a6061a253c45d094d537e2a39324a9bb0e5494c54db853a518aa6cc5532649535e29e853b16ed535640d88530da9) (ReplayFast.packedGroup 6 0x4552353c27d0d4e064403f80e90626457c8b0937f1f0131068409091047a425a102c08500a6019c11d89631cda0efc2df83910ce6133428486951dba19a401b846f096611f410290a318822e4467bccf72532182c5dc4df3865630c2620c391010a30d430981ab296d1a9e36686a706563102353d1f90d4d30d634f88310fa637cc39f923d1712163c1958c34a47b155c353c6a7065630a2851ccd72146347491e8ceea14719ac34f90a31061335e66b931ea1471f4c24a881b0c1633b24b1c035074e083405b93f292b32564042805303a616fc2e1823b12ba027c1d389630ce6428a8d5c1a90991428e11d8941112e428a4b1c6b7250218da4aec0b7016a0d1a4acc053235653fc1d3924e92832564852908f009225044b0895d12c614ec92bc32b2519493e0428695249e0c3c5908e6d05e5493ea468667097548f630592988e231a54a46830f0e21477e11d93eea38345a487e823d229d46ae28481572b3146a61148bb8a2a73cdc7758bc4a28319ac34f8831249e56bc40d50b9896612dc0e74387a91a14220e9c38700a6074c06f809f085e0fdc2a986731c0d428e73681db006e3b7634a8ff281db19ac0764af195ea134457841d3870e074c59cc42f27dd2cd69f980b300a60214598ce6d12f12be676e873e95d72baca5e90a319092bae59c8c3d166a2c1c5758af916620cac30a91c108ba2c9261eceeb18792ce65938b39166e56bc815c66b296a40aa736c2c323bd2c8603380c32ae1298631891a90d91074e8a086370d821bdc0e945bb9f7e495c4bc41d3a2820e1c85c85c30b7e19cc2d994ff0aa64bb41d386370d6e074c7368a612b420d0c18385bb297a32147a68dc31dd620bc73187850b0e296c590923d15ad16ee1a185bb159d432e1958df294c305b45304e6d861e51948a78f9d22d243f48d391b504ee00fc10d85fb0edd16ee8da9189065616ea530c39114c205ec3dd4a61929e155453084bb08de2b3c73694bd21473bac7a6caf9164a133c5894e6d9cda564276eceeb0b7529862aa8343060e06ac39480cb0422476ca5e8c851dd60cac59a918d230a17ec8a444bb8d2a04b426341d38a1229840b6850902ae04dc4658053010a3d34a5b9355006e074c1a1828d058649d20e9c2690526074c5678edd097612d43344edd9dba4324731844322a21b348a990a323563e84865808101d24dfa8a8d1631f26460c06d805d2aad432686491510626462a9aac10f025612049aa81009e9b06ac2844a61896e12cc0b685550aa6055c0d5872901960d1c7a6927b14c13d361068a619e9a2b3c2dd832b1dd643dc97d8a60a9ff0e1c9f74589a98e1624736c5bb1dd62cd430a8b308b7753fc57445898e7e2cd45838b311cda2c94a4785a50cfe16242dd54c7964e2ce45998b372b5e51f28a0c3870ce618c40299141013e154caba80cb01920d1ca635591959a19e439f86991be620c43e9959106562b8aac8d5030aae1254585557580a6450404f85530c5e0a44a63c0ad1ce5450605b80b90c5d42e62e185bf070e014c11a80b70516027c97686370dee170c11a80b705120a2c13480cb018e08dc7c5885d00a6027c2a98031298e53bc9429575037e132409b814b221e476c6428e632282161c85c92fb14b555d62848157221e446c56754ef88fa5622a63c0ad02da1ca2a32c9ed14592c76592855716394fbe06e93f2a5f756aca3243878b860e1a8efc2c5006d471e02488a4a36f0a3c10651a9a50202b2513ca27144a137c6344a2789b213445134f4da196454c189918c9e73115439480c70c5d39b636786d50cfe0cac627485980c2471a2c4c8590fea47c429e858908ba105c638866f1081309e613957518ad325e5c295af11722e4cad18e030c7e125245ccd1d192e22e46774e038d3220e45ba87f528b90e1e04e838726460e142a89495081e114423b861982da14aa1c3c3230ce60e1c30c8cf9a5c22f9e18787068c3318648ef838706461544339830f156b1c1c70149e18a7a48ea3ddc19d293d18668ef838700a602744f080950b7e3dd4191825f0c6e1eec30c4449a35246dc2248e6c8f771adc11c81d71f164fe42a88095010a25e423a8343061a4fbc3dd817b25dd1fce1988bcc8f77129425b84bb1e72115c88780cd1cc6062422187bb0d9a3d3404191848f772ad47d081392145186611c83910c311c4617b8cf905e5186635b81d727f208942a8809d12f211d49f7861902f612aa30cc677061a0d0c26684b70976309cac48cb10c321eec3c787f32b6248ec5f3461997fa1864388523b88ba1642887d12b2342443c8db51df870e014c04e83230ce60efc01a818323c6097c8ef823925c20a2405651e38c6a0fdc36451df80a602741df80350646097c11c80c7012a06fa8eec8ab026a1322516d4c7145a53bc66f51dba35a469c8949189233e3e748da90c704f6173c0c68200870f0c8c1c3825f0ce636d631a83f71b69463e77594632b253106621861518810e1e029809d070e032c11c803524aa0efa8bfcbc51e6e2d82613cc57184e311c62a866b0a7a18248154387a4aa0e1a8b6c6091839446e09b8157029a233476e8e63156a110cad64cf985122fc60d283468c33344465c83f319f10e1e9fc8251044a014c04e89e106460e4433983bf247600d41c38239018e09a414480ad25c218dc35f8bf10c323f260b6852e987b)))) (q (q (ReplayFast.packedGroup 6 0x25c66b8c8515da2f2c192855308664ef406580c9057a4a140df948d064a0c1c5684aeb864e3022568cad1217d29fe1498051040a533a224cc8518a90a4e68182931172154c22448b9993255da3b7d4cd15c50a4e0c182930893074c2e2809b0b56117c32b8663086641741fa8fcd24590a4e0e985c5030619743398e070b66074c2f1820508be17142d58d030306195c33188b90cae198c31b86c105260d0c4ae829f0336560c0df429f835216040658346852708dc32b86650cc605ec0b68293099a2a3410684c10aaa1eec263948d02962bac1958b30852705ec0b694d10072006420782371a260a4c065958d041a5234183844912b229fc196876f23190a4e2078237052637cc107429385263aac0d58199061e142414f4d13846e15542c4832b166222c484048b9993222e23b7d1852292256459890f70bf609dc3b748b98c26344c22a88b89a27184c31780c70b0222e67d488b89a07074c2e285ab08be081432b8c8518aa154c8528085013600dc331843307ea3f3262accd7166e519c5de4c4f9b8630f641d87a522bd300e56694bf14f12f2e642955910761e941a78ad194f60a74567445f840a074c22f46018a8e370c61e88310aaa1a74ac4852b07e2056c3008a63180518066e188311026241c56a8bcb0c022b42576cc5515da315c628860b28f92986a988a2a840b074c2f186730646027462782050a9a1bdc970865d0d621714207825914c218da546c0c701964c62102c2050b56313c04c809d010a2a342408fc8951b08142e0809d189e081420785ab0cae198c1918673151a36d412f4a8d8132021411c8f8b018e032c01b85811f9912062a38a8c840b3b540e985c504aa09640f18c4f0132025404e83230bc602143398d1d090208125fad18923661b348da44818d62151c364863109012a362428167204e1d46957852e8ae73bac8b844818a8e1ac423e8669204e1a542b98f211a05081612c8255013202741918c99081e02143a89577040a12047e44205810a060c5308a8d12d200dc10293031db908161a18307065608148c44a8d810a3bac2aa8a8d0caa37546894a8d8cd21a541a1830712962fd473186cd1f2645248b19185223e51342fd821915191d4664c808d0ea134760e985c504aa09640f18c4f013202746988d1ca04f151cac4852b0816059c9164d318a8e19840428d310ae615dc205872902ce3f2679080369a63196c33394ef1f9a45ba68ec08d19321d44abb80851a3a25a401b8e6d01f20d0c183832b21323e4c8a49163230e03cc07e90c1209a062c09c957f04d611148a84d1d8cb6199c77585551e42344e7e68036989f0c8c3398c4f25c2314e38381b5061d313e76a867303a6178c2d485c504aa0964627818300520254191808518a61ac424186c90cd20e3c31884070d2a340e1a1894b05265612677c1650a55325e5ba8d03170a33bc68994d31a39314e23f808d013a32643a89577071e35cc06580c908a60d1c88d8307065634c48c64c4f8b52074c2e28259006600d404a809d0646178c33986670cc2196c16392e11f92443c36486312236313c26688ab098e15dc09681be989f027464b8c27189e531461391710aaa22aa627c509298615540ab9171182a314c8138c4ea2e32f1439f4c97813a02346f983f10aaa455464b8bb9176a4f845c151618f3e457e1958350992f2ea45c2959f192d45567758ba92b3a325a88dcd7308a237ca887c6bf0a8e424689e8d729f930c8c33092e10cce027404690910c6e1afc7e48ed519321d44abb88b91a63440c6e18eeb10761b346985103a4ee2ee2851d4b10aae425e30a8b98a1230c8c0c18a609173432cabf475197522e14ace8751117139ce5e88bd509a22f626f9d4c311552a3e5478aab08ba2a420e9c5e303a533de3498e6d0cd11fce19587f2988347bc603c8390fea48ec5c24b39807a01da102c5090256043c0b6810083a7074c11d80530ce6081406f8635013e154c21783f71ce52cd61938229180d08160e9823b1672081437b86370a9a19cc0c08a6094fb2e4c2c78b9e840b170c2df81d3047608149918385085e4fcc05b80b912ba4efc59a83070422256453d8a7d14f608946208a78894f14f42534c419b8620c434e8a6723d2299259ac23b16692f3619594bf24ca0c6a5e1c69d26012ade3d28a83865652fa53ecb3112c70cc41958a7c840b074c10283b523bd081610283070686170c0e983911506258c5988ab7065637cc5e68c450842314a55bced5187a155436694ef156d2cc68a490f7047a458a4b1cbbd04760c1c029839112c60efc2a98bc3190a1d424b1d4b50d3620c433585c3074e258c59b8959153a2ab429d881a9507081418385c303a608ec029839127f2256411b8035077e154c04b8a79047608dc018830727f225648e3822515063b545988bc382da253a598c343156e184c11a80c701964a142c081bf23b6446c8874ab797ea2f0a541cc8515062adc3c7937b2a99256697d8f5b289e435a102c205010a014c0e9823b076a4fcc05985bf075225740568b308d4f11dcac4420592b20814146958a840b02b402981d3047625644b1808500ce39b42e185bf0722081405686730d2a19a4237847d1daa1a9a61ac32b29791a9e11d885d2382428c18782e3026e310484086a719ee37ca353c69f186a20c43e987df0d4d42068b89103047a) (q (ReplayFast.packedGroup 6 0x3cb45c88b61174e14ec5da92571771337e29d8b90996f32dc66f853d194532de29d853f196d34c62e1843a9a27381c8dd4c038656300a670d181232e1b348cc4cb9a02e37fc7c9445fa12a0cac22f4a93ab5e338429f8cb894c3022c53044498c7602ac22484370bc61a7c4188a9310260fc476e4a9d8a762a72641c6b11a25302e6059147202a090487a4c278aaa162a605cc0b047a090c8084c0ba00e08fc8744b3586560c62549cc4f0576178c8b8855501560aec31d844915261a7c418847d2436056c6f98c0a95271a7c41887d31ffa0fc421c839116aa163c5ab48b9859602b459a877a88930aec2f1844911722a4c59b8d3122812a4e45c82bb089236d415d85e311721124698917e91730aec224869f0bc6474c45c8c27298e2dd441d87a510721fd473b8aad19062a4a5fac187243e371c5fa48b9a55e30f445c4fc9a52229fc9358aca987b30f434f4fa99b8e061a2c4c5891839320ead7923a98171a745318b3a8ab3156429d853d183115662c585910ab2156c8a88c830fe24664811842318153d3605880bd05793bbe33986350d921ac49df8d73074e10ea76ecbb717762b3c2d282292525381e8e786cd23a1380e179948d061d37461938b4e9b6b3bac698c55529dd344e736893c99f3059cab7493d88fa24f266ac7290a5930d68e9840a8dfb032c37e48b9917211f46f948b988fa1802224cc99089118ee2a8854d1172321415d94bd0aa614cc6538f4d291e30d41a88d350f3e19bc31d869d19d632be1148316994f19ac6428d31194d22e62a682bb0aa615442a385330893112445c832b19f12fce8b19017048643da550cc7919fe2a8466a8caf17e60e540fb912e92a70a741114895818e4afa37ec0b905790aee0dd86f906420d3405586730576154436486b10dfa08ec15b8bcb25aa098c0f180ad26b608e4a019087208244f498a826913ce4a1416581490f7216042268c7b269e0ff415446fd8df219cc19085510d921ac40db81ad0eb61bf44a982cb112a02b489e8affa3a64ef244ac897112a08fc053495380fa1ac41599295258602b40a4954f24324ec43dc843d08a21f0403183fd01aa170c9b987af26661dde0238dd08dfb1ac432e877b25da344c0568363166a0b2a15dc6f9064202ac33986fd0eee1b2435882bb056e4b5413180ad2082421c0d9906e857706cc0d68509057622f4165875b28ca08fc05381cb046d0aee35886550cbe0aec15992c3015a486422884c08eef1bf419080ab0eee0adc0f1826304720a2c79447778dfa06cc2a985470a661ddc2e186f91daa3cb42848db512a6523c5d3957d0e11254e31b861315fe329a3bbc1b30dfa05c42a9853306da0d8c4a99465145a532c3bb4953a52a14244a947778cd6077414a8a2b295208a43bb4d1da04246b48ca8fa70846318a5f1c19f01ee04d2591c0311ddd1bf637c8321015619cc5e586fd0d9206cc28488bd0eb61deca32824304820b2c05382b3046929861c280368dfb06cc2a985470a6602ac1908bcb1e5a29845e58f2d1a3a2f2c7968b2317c649fc41c87f50dfa162a591cb2329ca2e9a57fc73f0aae2bfc7934db59e5a3472689c40f0b520e142e24cf99e5a33e47968d1317c7523c5f14d3189a252a47934d1d966e3bfc64b4be397222e0c5ce8be316e5344e95a86fd8aae1bf2681c01f006a473267ccc09174d320e366858a97970adc13341d399be32dc1ca8c828157074c37c867306422f2c2a886c90d62197405592ed2826335e056835f0e0d2f2e0e980ab03062f2a62ac28904712986642946514c228b2604cb231e152f368d48acc97971be419086730d92197438385c526462cc259ac89720c908be2fd822e8157074c0c180aa94fb1f4cace8a7c81574e0402886f9064219cc36486b10e0e029c05581e7013a504c598c35f015902ae58e841106be02aa58ec03500621ac494292a901922c6e9df80ac96330e2c2044a478cd6432c8519469174a2dec3048f0a840b14f4a608e0283a7074c102855108ea05ec2574783948e136c739461998763264a36832d17f6155cac9458998220e54615445f9196471ca5f9094840b081433981b5030233e21c3cb1b0c2a2c62149c2f3029e0bea102ced50526151c358820503a619cc1c3845f0b12381c02881e70f0611f430c4ad1852218ba53fcdc3105e20ec8f887a5128352fc89b46198a8e18623c1c6b10a4214940e781c90d2a12fc85c8343060e42848d69189233e431c7ce91692252110406b824488bf0144a67438783a6178c10289410526117c04285c50b561e0c1c349419282232a2c4c54708650e1e1c386630a8e18642a38555255e14bc2c4815b22fe3bac8d48bcd14f10e1e32b86650cc6021485283870f07025c04d80370cc6151c0b3852b0aee1e0c08d812b037d1e0e33286630a1212e40878100870f08dc61394c70f06102c06580b90192114415e8347041a2ef434f88310d3a234c2608509070e053c5988b352b4d1e0e2a385290aaa2ef4613808d22a9058e0b1819902010a4e53f85530526117c10281d30bc61e0c7fe83f108651e0e568805103ce07240e680312702025c3c14aeda1462e9a3c1c55308664ef41fa80cb019210f422982bd068e4a140df8137291a0c1c62790c906562c747319163230243047c9918305420a640c7805d07ca1e0a568c05103ce07240e680312702) (ReplayFast.packedGroup 6 0x99c13181cb0d7e1dba0e9c3070c323384550918b0aae074a14fc29f0b7518ee4ce8481006d0a7e10282bb10f205d49fa81e514560ac405582950a66151c2a68c9718761b442aa8137053e1e7431d958b2b311e7623f8307244a49e2368c32b069e1e748f886d117210a7e2a685470a6625a409b829f0c7649d4acc8e6d01760d1a31dc633192e30ec1a186191282463214fc54d0a8e0c1c0968a470cce523414f863a948f489425d4a2b8b8605d405583230b7e340c1f549d395d6315a4a7d11f042e3e4a368c6d30cfe33fc6478cc324b2342a2acc553064619cc13383eb006218d436486b10e0e371cacb4205840a154c055843b040a170c2ac45bb82ea02ac4e945598aa605d419182bb015619cc132826727f20ac41f581d70ab22ad22b9cd730159156618386d11f5108160ba80ab064616ec4be81e303ca0aec33985c10b86274c0da832304c608e4145828904d2032c0638f8b27f2022411281370ede1adc10295990ae611f42ac894f0b13059ca4d455988fa3b542058033058e19a42ac8555096e28aa2acced5243615645498ba918822dd22acc69f10721fd4418869d14aa33842ac85888ae73b5434f88310d3a32642c08a7d17ea2954abb42059daa0c1c7d4948d058a4a1449285550ae62e141028ba8945715ccabd49d3864619cc31a91e30d923bbc3838451270925f631c82650112099c33985bf0c6a340c52786c89283184c14a918f0aaa398c3668cb919c121e60ba832301561f561f5878d8b56340a2ddc54d1daa0aec29985470a9a16ecabb854d0a8e291c775476f84c608e414586368da341fca46463b8a9a4894264463984ca099c2e282b10b5608e22ddcc8514fa40a2286d2e31b850fae1328267056208e21c3c7d5110105d62f181750dee0e1c266863b015614341f58bbd0ce605d431d85bb05761dbc1f5c1750dee0e1c266863b01560fac286c59d0ac655921f5c2bb070e0fac33981750c76133431c817d25dd0fae15d83eb02ea1bdc1c395811e1a3a1459b866b276a206c3cf81b506aa27b414e8a7a87d705d437b8387099a18ec15d80ab07d648842ce91d50ac62bfa1f5c175070e133431d82bb0ce60fac31c850d02fa4c42286c2bb070e0fac627850c8d4f08a412346398d4e4b82286c78d184619ac5ae8b570a1a48fa1f5c1750c760fac33985bb8d624b840b784c38ac6486a1f5c175070e0fac0da8a2b0c1619ac793845fa7862e1c29c8b7687d706d44f6417582ea18ec0558fcd07d505d61c38175190a2ef4a488ba882eb0e1c266863b02ea117c9978ed488bf05d415d83870c7602ac22f8b61159a1b4476a445f82ea0aec1c384cd0c76130c23b93110226117c0b5852e88bf0eec1d4847728521ac495785bf08be14aa261cc4f2979117e3f693b3098616ec5f143eb9daa0e1a0bac2bb070e133431d81751c9618e20bac2bb070e117c1f586390d761b041c3863b02ea16fc1c384cd0c7611d492a92ef02220eec1d482bb070e133431d85c310f225044be8637043a18bc05e8a8d051e2a2432d81da92fb22547a68729099216ec09a494181921bf431b8f3923b905d6266817525dd117e15d83870c7602ac31c876f08be13340c394ad093e56344e98581034e48ba22fc3bb0752021c2668dc310761e9422f8a8900624a140cf81a309911a9e32f84ab1b8e1c1a31cd4bd1932329c31c43878bc619cc1c386f7057602ac353921d24420e9c8ea8ee5277e4b842b1816f27bd1a9e1c386a7166e1bdc15d8f0d177a3a14335955b1dfd1dbea47876e8d4f0aec1c386f71e1a1a9ca478e850edf2d841958b9d176a2e0c5dc83f325611a9e15d83870dee3c343b786a71d0a49fc41d87a5105e47c44a0866b18463c2c5ab853916a51a9e93f883b0f4a2be42aa86a722be1e363358ae715c22ba456e86090a191dbe1c386f705761dbc7868e848edf0aec3b78f2d2a7a523c5b086b50f4a300a3b7c38705761bdc7868e850cf219ac8f98f0b2a924f0c64f850d170d18066188c15072a3092224c23d069d0e1e1c3863b0156112421d8601177911261c38449177a0ed4300cb370cd62e1477f853d17510e1e2f184490c7602ac7e682bb070e2d841958c030f3a47c45da8bb924ee4f621f5d1d3081d0e1e3b78387065629fa1c3c63b07d6112415d838708ee12bc08a811128521ac493f883b0f4a117c3c691d3255e00dc30085ab0b751e36353855522fd1dbe31d83eb08920aec1c38477095e0454088942924fe20ec3d2845f0ce62be42aa86a723a600dc2d58c830c020cac7e44387870e3024335945b1fe50e1e1c3876f15f10fae22482bb0c7602ac1f58acd16c218e4368c32b08ee1b44353852f0aaa056c3c68c028da316fc2e1942907760ea433994950dfa2fca31cd48f28de0cac601879f0f3a206c8f886390da22bb436943eb88920e4415d897d07d61a9c2aa915287d70fac1c38c09a4fe20ec3d2882f23e225061958940870f19ac57c832b25220e1c2ab949d18110fae93f88370f7a19aca2d83eb1fe73c2c611c6110c16308a4bec2bb24fe20ec3d2844907220fc48af88370f7a20c44be83ea97e725a4195925519060c3c1a18bf29f9b0ed421d497d96b21f0c5a98b510a7a25f252ac15b26010fae56e8adb14aa2b8c22e83eb00e649544f54e078d223fca6dac19b12ba06fa224c449177a112415d85e3159a))) (q (ReplayFast.packedGroup 6 0x276e198867d0d52276c6e14c09872a14fc30691768d5307dc60443618d520d82837c1c91dc10a96786821b0549419623a84baa0a719d435885430d91409e2ab89d4a0471b1c13148578aa2215a810cb1b070a02b280ac4752549350629b84710b460e6c16683f31a81404649d84d52891401e909854909ca3ff602b84a898a30cc41608316979331441988bc89a4f11346934ff9851608e255ac68303ee2ad27f9d1e9064e4db27e6c6ef0ede1b927e4c1df175d3f065a381df1571259e2fd89669e1b00fc7864fa9807e01da7cbc211041a0b9493d4f8b805e0f027bdc1d904653dd62858f3988a24df2791c1d10b910a969e082a49e3317643344f0d843601d277fc2790fed3bbe01d80769d3b0fc42944e4b803a392a746c2c106313a1602c8037075207ba731c08100fe3fe2725c033078134c601a803322d51eb63d687269a3b0c8caa04d0b83a20a1c1054d038332527a416c00f002a20b267fc55f27ea171267cc385255d15062a085670a55338614782109997150c45a4cc781ae521c03c4cc3887e119a0f7c05903dd2a2e2a486f7151532e633693ff0c7a4462367c67b0c2a1b3a1c6c6630a5614bc1c692ae964b1ac4a6f49f188a210224f7ccb913e213444f749f796262c9426989f69973137c26c8b0c90af47ac254480d901a215a550c5a31002205c55085b6996f485c43a88a1013a0c8c1d78267039600da658c3f50981329e02c8a60992f15d4a774c8f9a2e18346634c2783364b025fac05d27ed226693d820e84c30224042826111312726223837f07950d6e1b2835b0d9125560c9812690cb150c4324945a2520b3c8c4492181ae01e243bc7f5184d21ce34389011242244c26f84d117ea21dc346887290ef251492a887690e72404490891309be13442668695276615544aa942b12524954439495593924954448485b9bc6216c8af492192421a1c489492380ca248c4de8872924324845fa89551e4126c616089b092ab155406080b300ca26f40df493f8a7a206a490cbf50d2a1a3449f89211d6e255249fc6950d1a19dc8f38327065624fa62bc44d0386210a620c551219930ee1148602982b1544089943e911344e44444c0985820b52603c5512489300e26d938324dd2ff629d84d120492fd6062868d01822ff49d98bf50b012ff634686910d2a1a1c06180c100ce238c48d89091e4213d41a5833111360c2c9a14bf58642192c6ea854724b52fce3468065166f11f459b4bef89ce51ea59bc57509952be6332865705ed2bb67b585cf1f2d2bae27993b2956b0b0419382d4954329540ee822504bd2a4e0fc85c4951b1104746445b813a116a53fc6072aa129f62a8950094ab181ca7e4a4f8d5e525a499c607126501160698044898715042614a478a8e33e2515c543265d1ab634486f306021ab236ec38b0db907ee03081fa821719b408549c380be4be2426c3211099267602f8fc09087173c421804a92fb0f94020807692d319b49ee44998cde126215ac66d10350abe15a82af0199250629c8826910f15244e1462d8d1618b437148799d4a1b22356c5070d5921ae02b83be8fe345d434d47d58c4e480a3cec4030a5115be2b78e468f070a149e8476f86760ce40664749a0a63e7409c90a08e77155c9304725812a3dea388c085011610e2368c087011614ba31dc131098d18e609882f68c33199c9794601a94e51a22ddc5370a7e25ca0bac54702e912de29b936685770aec26d84df10f50aee44384e112bd08b62a3863a840b20c411694a882eb56242978e9d034603320a9c78317dd02ae05581530aa23f342f1815302ea0c8c15d8673040a180425b870725c112de05582bb02ea0c8c0a982050c0218e40f181e50aa219cc2c484b7164247ac25784a902261c1c36486350c62098c9fc85bb033649f22ddc4cd02060bc408c84b90b762dd45d4816b0a5632c4603869f199621ac22e8f9a8b7716ec5b9927f107227fc0a0c749028118062a8830f0226055c25844b79e4205d40558323040a18e40f182bb060e054c2c481e50aa219cc8f584af0952044408984cd006e0b1c38385a90d9219a431a8631096e098c112860102d6486a300c343060e18046588bbd16ea5534620883117fa3c8c62346018b762dcc4ff8b3d16d6548c5a845bb8b7646bca268f9e8b77398c3f8944d0d9a3e4a102c1750646054c0558551075208122c4c5512942044ca5142058ce6170c78c82670d921ac420783f682a7178c0a941d3a5b202b20a9c17506460aec0558153061e08142a981d30ce62ad413342058576054c1878175064602ac339820512fa078c38392e10d9218d413182390ab302dc7ba450da72a0e3e0c3829f832e4a12102c2bb02a60c3c0ba8323047602ac35f85470a9a0a7c0f1876f049a4fd41c782950a1218cc10294bd190a1434516438fab1a35ca14fc3230fa908168a791a7225240847ce91b504e6071c2fd872482a702ac0a98553087605d405582bb02a6170c2ac41d38aa634c20a9c673015605d419185bb036a0a7c13381e504c6072c9fc8089044a081415d8239018e032c144828b0b82170c0e98bbd08fa25a40a98c832b3224947d487ed071d054e23e8969060e180476a8d1d02a61fb42c44601a43633840ad860122061cea0e9ccb727f2325c2c081d32b321c447d482c52509074e1a181d28b7702ac0ba8323053e) (q (ReplayFast.packedGroup 6 0x19cc33a817b037e35f42c1808f1d421c9c3e7846b07aa0f941e18e948253048c33989751c2e00fc05480ef1ba6009401580310c96194c158823b019238240bd82f51d2235f410580d1011e38f43918217059e4d4c45440a9804a00ac329865105720ac40548163019902a6236871902460adc3388129061e19cc4ba8e1722fe3a8406c80e3006600740188675056202a2236c0f70332009401582b70ce204a41878df722fe3a94361864b0d8a0ae4158846d037d1c6609182b70ce204a4187917722fe3a94012802b0d86192c36282b9056204e46e980f70a2606646fb958d08db1654902818704a239841c9c34702570c4c74841298252194c3288162825304ac071867312ea048c09480250056485c38c843d026e00cc00e8675072638a46d08dc5007a11b41ea80770e261c7497387cf06ae119c716841308a20f1471284151c3d11b621e86730c9619d432883c31c3e0f944be871d0f9e119c20a87b31c490e4e0718673024604a415880250056485c38c813722fe00cc00e80310cea4614054c393078610f433986710c6617dc23680a90e263ea44be834587be3b12054c6710ce617dc21e92e70f4e1d4c2e3864f0c964ee4164811f0152064c0c8861f109e22bc1ef8344915f19c45b947538b8e3b4475c8ee288db171c2364393824600fc21e80e30066007401886730cea0ac411d83d500ee1c4c38a871d25ce4b743e7846708260f1431985eb041a0e4c6f48ddb1b92173c2364393872639141ab84151cae114472643938ea600fc02e8675042e070c0f08eed1d8a0e6c1c988af002d3bb61ab804b1da23be420a84511dd94616091803f01c604a415880250056485c38c8137006600740188de1230a1c4c973918b1dae0d5c77984510bd63b9c106808306fe4f9c728518b887a19cc338867507863b1c2fb85c71d723b5a8c2c1230066007433986751f520f541e18ec721b70f6c76b471981b2055c7504129826e45fc091867312ea038c15b8e2b007e3ba4164812902b2379475f811f24621c6486d807701b23bc286dc12300660074339867507aa0f0c76583e51de13afe16480a90146064486d8ebf05be3952774c6711dd145fe3258651056e133408591770256131a8bbc671061e36ba70ac0d91c291ed60858dae8247355c15b801d062245c40948033006219cc32586530cea0ac409183c30bd60fb41068d5b05ee05443da4123a2ee0adc1588d4b062245c409480310c96194c3198d63088a048c2f5820d05ee34a60ab81511ab61ed60858d2882470c448b881291a5a0b2409b80e30ce619c42fb85c71a9e0de41e687b52462048a8bbc01d006619cc33a83d50786352c1eb8d4ea2e319c41838d42a2df4e6c233516ba7f24fd413243118ce20c428b4c035004250528aac6c30ce619d41de8059086e0e141e1461d84ee18728a9d2b9133a454600983caa29f0cac5095149937229a228ec42d0a3a3ce20f7c3c3006a07ba8a3c01f006a0f0a89bc609293144be303860f11b526ee00d802d03da25ba4d4d1ed249647a247ac8ff11ea14d48a58902934b452c4c589bb0a6a26a24c5c54f076a1c424bbc54d079d25ce4c589770a6a25ca4c5c5390a7a269247ac8ff0a7223d24b7c085011237722ddc5bb131614e44b74cd58762349205dc6b1017e02ec045808719a926de33689b6a09b153466d4f0782724132782c72326362722780cf05225e3c0411e8f06a25f08fc1208f589ef302f405d825d06813d5e25283c29e0b3c147ab82431ef141f62a88321149d07e62a783b503f24bb23abd44912650f3e3578756855f027415b86f910ea48441e792d5018e032c145858120f90596191809d02ce059401b82af279a21d2157c2af080610da88dc5751ac13766195953f22bd372e52288208e171c2c03a4cdb89da396a407c6c501120214131825c8e170394956812288db37846ed8dd901b23ae2085c10b099a192c32884c6821b036406b8e868217042c0a58d4308da203c75080d90216052c6a1803d026e01dc38a870b0219203e6a183e91d4111b6085814b1a8600f44078137020619c433a849319b611b41ea8ed488db3a5475080d900ee1c743e7846b087a11ac2368443087e104c8978ea899b7052c74a84cf1d4204ac0a58d43026e03642c380771d521c4c9668e9713923a6c88d9136901f06d4085470f94e22e840ef8ac48a2f01646e583c289231c3c407448983be2b02085c671021604fc6a1830f0912136426f867503762e22244c13f0ce219d42448cdb1721122633881bb06230c3c6a1410b821619c4507410b899a19cc338867514063b4c5048a070912124426a914713fe28448a486790aaa158c50285eb1416370c95a810b10621f7c1888516a2931b0c35e859c953f2a7c4e451478d86396a3d4d2cd0f51450621783c4a2371144217911a9db303544e484191db144de36286c3030e1494acb512f9d36446e36186730d8a19d41c2937d078a1494a70510f8b425042884c0d912f9440e30393c4a1d31f5468047f18cfa1fc2866c57d1c8d3c7e6728f1f1a0d432626a90c898fb31f478f8c6aa193136c66c4cdb8ce2134c5d34a3799b6137c51b4a4389a2136452150c78d0653c2860c6750646494285fc1df1ea5428e9869270a1333d941f091089b83007c6e04ffd9ffa4bba84ac54f076a12a23c1c4550f054206346857f0dc9) (ReplayFast.packedGroup 6 0x3f3a152c26b047a34f41524bc997923bf2694cdfb1fb533be7ed92531fa5330e04082752641312e10b8fdb05c63f5261ccd2f26c1309e25c8fe6980b09a4135826d04e23f5c7ea8f231fd52f265138fd901b6086c01f80790e264b345e48fd51162309a5e4ca271fb2036c10d803f00f21c6c3c08713259a2f242e38c05184f3fac22989c91fc530167ec821b01b609c49fc82a7047a3f5a5e4d40b1fc6114c4fb8fea978f4e8c77e8a27043600fc5164b0986ba3f6a558c19b0eb128ce1b68fda945b036403c4a2787be3bf240ec9471faa072406d881d26361fac226806313ee171c9fc93e91fae0a349f58fdd03223f3c1078a1585c63f6a4fbc3df089a0f424f7ca511fa51dce13b8772871709fc15e824d26b63f547e986630cb20e2c064845308a23fac7f085e11fd2391c2e783471fba1b3455882171df90e2e1c5847d2779274e16f8fda9337020495d497d9fca251e4588efc879b173c226931b26a60f3400a804a9163036c13d8219115f0f7c69347a783121e9c7ee818d03223f447e78525254d1e9e0c48d691ace1b7c1ad83468b9711042e5881d0f4e4c6c3e483cd2a2a0ddc20992ae8b9711440458067031209c406d84410c3e1b2c45783cd26361f34a8a846b0826160c95787ed00663f440c6818b1fba3f3c14682eb019a172c0de8134915f06246b48d6706ee4abc1fa85450a4a3f440c6818b1fba3f3c146835b05d60d22390c7211fb5210e7ed8829829e3bf41f08fe68e4306243a5814b01ee3f440c68fdd06be4dac4984069889a173c0e3808104f6018442183cd04321ec43db931b1fb207c441482c900d24c840a588ae80d301a439080e30e9522be5f18fd1031a3f7407094f90125176e19182308baf176c2eb48a98dd61f5431b4825904a3ebc1ef91ca904b0f5c1ed8fc28fe728b451394cb09c2136c51947b58c1e183458447b389b2137c66c4753865630b23a1cbc9064e301238ccc01064e312a30ec32b06622f1a2bbc32b179111ce1c9832714410e4e8a78a1486cf1fcc4e94345a3da30021a0c57702550bde17b8241047a3fc217bcfed047e41ea128c9ef13ed06ae73692f282a304cc34a84c48257151c67741298dd64202091c5530865043e06c8da302c502a615b80a9062234a40548d4282171ed475240a9824619c415b830f0296054418382c9026e043c12880a9021636a46cc816d1b3a30e43a1831303e236cc16f8e5f1b49042e0918671056e0c3c0a58157060e0b2409b810f04a202a401f805d021639bc6f28081038a039475f811f0e7a005c1bb86730cea026404e83c51d960de476d4123821e094405482b905620adc0bd812922ee39840d58dd3024606fc0b6819b025637da091c583027200fc75080d902463a9470a84411d2d06ae730808500ca144c0cc958d02da43a41c98df6825304dc087817b04a2021415c82b1056e39846d7816d035637dc0858ea5029a04ac6e98df71cc2192c3298341068e0b2417b86cb1872019c95587430faa10f472387eb1d5a114430e8e9a8247160c2ca8ea9088604a438987c920b2048a094cea903264b9c1b341238ce619d47d4897d07aa0ef474a410f856e043c6be87b302ae048c6b3810b1b1d048e3388dc6821f043c454812301b2043c36280a9007e19c415b823b026e0c3c3d9808f0e464c6c9a58079042e38f4319916b1d5a171c74b844507a1048e33882b70252043c11d88251b15043e33882b7021e3b5c1f08ef111623a82087c2b707d20f7c3388edb11623a5a054c10f02461c6405483e5068902a638c80d9021e048c12691690ce6503415882b701521ecc09b84730ea636044be871d0f9e119c21e8443088236444cd93d08ea7043c091824d22d21c6405482b70f6611cc09b80d90ce601640f681c91ae218cc6ca844508ce360c3e685cf26364d2ca20882288e719cc33a841308e61c9e02c83c488e704dc06c8d8112fa1c4c31992cd1b2a11146ef8d8281531c640878123049a45a4339940d01520ae415882b70476309c393842308e619c43a9472781b219c433a8947104204dc393830f272a22ba613c0d90ce619c433a8059078a104c4a38821026e1c9c18790ff115f45dc3e7813908ce374c21e85128f9703444a347198f961c62454c23b10491f2e091810f21b60d1238cc10f0e32362a3d9c671061e35f238cc2b704761c623a9c30f1d291c663388825025304dc1878ea08247043c15b823b1ada04a40914473826e20921fdc67120d104a671483df1c41043e319871904b238841ef844108e6094470782b11c6204a42368e250bf60dfc087841307f6119a087c6730cea0ef408783ed0bd605b40bd8e2b041a37b46d0813f1c1600f407380770e421c52236c0530ce619d4236412984b209447078e3104ee1c6471083df088211cc040808505620adc70f804106f21d4c712812900520314450840a825304a422893d08ea710540b185fb07f71f2c71383fa8253192c35e86e11c5a04a46138e1a8253017433881950fee1c4c094471984b238a2239c25901b238a21a2c3d522aa0d14763412382462092236c3852281048e338812282c71054661412980ee048e09b9068821f19cc33a801f08e502a633882b70152048c087830e824702a4091812901a205ec6be4129804a00ac09492170152048c33989751c2e00fc15c82b7047600cc00e810f087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f62101c38101fe02847f4802505a23f647f2804b1f9e03ec7ea8ecb0b923f842e782031fba00ac9e88363144e3bf422886fd1c46085c7f187b71fa61fac1268d970c350e067f28fe101f63f5476585c908150b467f080fb1b0503fe07d8fd51fc2012c7e785c91d9603fc7f585cf04063f741418d8f1fb103fe07d8fd500963f3c2e480e305220a2c7ee8fd703220b3c6c640fb81f6028c7e880ff01fa397a07dc0fb05023f646f4804b1f9e0a347ee8191050e3f5c04082d081f7028c7e880ff00660074012802b006235a46b3820b041a176467b40a1806202847ea80fb051a368c0508fd500963f3c0c985c901c63b2c97a808126b63f5a142c5c7041903ee7ee8fe101c6012c7e780fb12aa1d149ce92ff01423f540c9805f0b923b2c97a8cc31b5103ee0508fd50592012c2aa80a31fa203fc018875f041d028607d8fd91fc20a147f585cf079a012c7e781930b921e6c1e980a10eba080c164838087a703ec7ec8fe1050a3fac2e783cd1d960f4a1e6c04b1f9e038c13f82831fae3f7416783cd12a90f4e7f082851fd6173c07d8fd900963f3c0c985c901c61e6c6b48d6704064ae47ee8fdb026e0d743ac428581f63f640258fcf03261724071879b050a3b2c10992f505921192109c03101023afa07dcefd1bd2012c7e781931fc21724018821901ee173c7f580fb01023fe47eb40fb80963f3c2e481931fb6038c95c92f5026e4eac16482cf1fba0d7c9e740f79dea20b41e940a3814603ec7f5802500561e6c1428ecb1c6603ec7f5804b1f9e062c03f8fe100be172421e84530e663f8c7f2939d06fe289c1e540a380963f3c07b8fd504263f6c1678fdd0592028c3cd936e8427028c7f0802500561e6c1098fd91bd2349a109c43d08823b42051c0a301f703dc7ea8fe1042603ec7f080f71faa173c0258fcf04fe35f47eb40fb9d9603ea232c2cf070334a47ee40fb9fc203dc7ea80fb042725f47ec40fb80963f3c07b8fd504263f6c1678fdd1fc211340c585c900fe017c9bc87eb01f6173c3cd8380842736bc7f040fb9fc211340258fcf031601fc2e480e305923b2c97a40f78062309c07b8de908ca3f6207bc15b184e03dc01880fb1a4d03de7f0804b006211347f5828f01ee084a613c031184e0a344e9820a984f3b2c7ee85dd184e3f847f58daf889a349e0258fcf00fe062c07185c925e9309e1648d0b1b5d175e2eb80789337086449085d7800e07f21e6d2b711a90b462e480e300624bd407dc2c9041d03de1628fb4809703dc7e882d10096028e7f58291051636bc7ee404b81ee3f44168804b1fb20a0c7ee827f1b5d012e0258fd51fb603e407d803105c6397c107404b8096086477e404b9bd20f347f4844f0146018407b8fd100fe1724990931b26f207c47f085cf2896012a1e6cdc71bd23bf4051806101ee3f4403f85c926423f842eb83cc81470b4406580b701ee3f442e480250056028c0c7818d1fd23f746eb8e09051a3fac77e8fd91faa08647f08d270baf0f8461342d185a23f82205ca271a4e3bf2168ce6f1fba376c7ea82d113363faa168c03301ee03e407d82d1005600943cd80cd1ad2359c6ed8fd50bae3b8c0678e6f1fba01847e8807f0b9237ec36f8fe9031e08ac3f48df908163f8a6fdc79b06960b847ed4df9831e144456886cb0ac1266e4be899a85a30b446ed8fd51cde3f7477e821913373f6c6fc8fd885a33f847f28ddb1faa3b2c6fd8fd7087a018407b8fd100fe17244cd8feb08aa114c7f48fe3031e289c168499b838e10f407b8fd10b92012c2e7876113364e740c78eed1fd20dfc77cc4511fc53bb64118efc88174ef420585450a553b8e6c88fe09da34e8c0664ecb9bca3f9275fc2391fad39be07b8fd1006208e46d74ddb942a376a72fcd671ad21a4478c4ddb8062082a2e4ce5f04d200c41058e5f0b923fac13e8dda9cc3049c91989c88b93397c13480310b91397e7ea82731fae09a46fdc0310471365e2fd8fd69b2b111413e932096133f740ca8fe901c23f740c88fcf031a3f4407b879b02960db40df85632509248610c892082bf0f7c226815f032a064c7ee8fcf05062c246ca85c71b2d365614183df089a36546cbcde50f3635a46b38759029a3f9c2c38dfa9b2b173c7ea82eb1321057e1ef8de5089a018c13b808104561fdc39992310e264e740af8d970b9e3f549fa89911fa60b2401f80791b2a3f3c8a889549b2f020413b844d00c637946cb415f80c63794399939d02bd38c61eb931c845f09dc117499d933a0f2a6f2c0d91df91e6e7f0879b1bc938b61eb8dde9bf74d8c1e8479b9fca11043cd8fd5032e066c77e8fd11fba03641224ded83b208e26f4c0d71df91e6e0cc879a9bb7274c7ee479b9bb63fac7e7879b1df9376e6ed81d11fae065c0cd8fd106263f726f2c1991f9d376e06385c89ba706948d54dc7889a3f823cdc05f0f3603647f2479b83363f7413e819d1fd21b3422781971fa201fc0c487330f36187c2e393f91b5f0c4c7eb4da9801e3f5c1e985c727f1369668580811fad368e164820a9b3b03645fa4d9981c23f620afc5c702bd365614093f50422312c7e94d9188823f92101c19100be0b3c3ae932125ea4d4c00882028ebb002c006875c9b1f0a346c1c97d1fa935f6134828105063f547ee81c7059e080c95b883c854f09ac11e82a69ae311047f04d3d826a) (q (ReplayFast.packedGroup 6 0x1743fb93210e264c6c0e380fb03823f647ef812504363f4c9f481f19fc2171c1e641c7a74600e20e0c0151f9e064477e805d0072033c3fb8713016602c40258d691ace03ec7ec8fdb05b60b9407f8fd302bb2f1c7f040ff839230e207dc0e10071028e01c80151f9e07cc7ee8191019e012c3cd8695048a0bec7e88667250a3bf401c80e11fb208649d18015019e3f8497b83df021e149407f4015807203847f080fb0e264b340ae8fd901463f541368efd04324b740258fe508820f2c00a81fd05921d2c7ed415d9dfa0f7c7f240fb9dfa3f640518fd5043200e4067804b0f3603ec09a8137108601ea07dcefd1fb2028c7ea82190072033c05980b1009635a46b382c90d2a05747f484bd09723f9c1f0838100f201ec7e9804101f6073c61c8fde82bb09b477e82190072112c9d18a270816266c0048e590ec1028e025879b0146285409a40a39fc204b409b8fd90072033c05b8efd01461c4c78689ee814704b409b8fd90072033c05b8efd259a3f6c4148a511fa6086c78680a30b8e0f4422685dd1fd500e601c8fe0824b01041f28a2c81f7012c3cd8137026a0b747ed40698592012c3cd8137023a34f201ccfe500d200e47ea826d1dfa08646f4879b1162084c1ef84411fd603ec7eb8089051603340328fcf02ba217c08740fb80723f5477e8069043209b42208de907be1c142e388b11fd6084c07d8fdd052204940ae8fcf1c76021c7e8818f1fd2057e36f8ad082bb35a46b3818b1fa218c40b78596824b00e47ea808108823bf41ef806904da08646f4810f80ba36fa07dc0391faa071c04084411dfa0f7c034826d043237a402e8dbf08823bf41ef806900723f54136821901f607f43b092dd0e2624840048e5881f706440ae403980d237a477e805d007209a41478287051a3fac7eb8fdd01023f942228fe107be03ec7e981c9103a043c2e3861f0c361b342fd8fe91fc64da42e58e311fbd043e77e80691bd200e4134828f1fd60a1c7eb8fe51fc20f7c07d8fd3052a1114040879b1fb6080c0ab88610c6e166c0df40fb807e086c03c871b0f020a9a01ccfe500d23bf43cd8d691ace3f8422080fb0b8e17742ef85d91fd609c4087803904363f4c7ed881d24a62944171861f1fba0b6c7e786cd0cd206447f482011fc611442909218807337a477e840b00720024020803f10463f7c7e987b70b8607243c093d303d5043e77e8713259a27da07dcfe100d21e6c1068125132901a60348fd8814301041f2810e80d302847f081c11dfa1e6c7f28de507be11040348fe328164c6c3e680fb1fae02249558fd50c66119c7f593ad04f6175c44282171fa503ee7f081c11dfa3f940348fe328161edc0f8822f01f63f5413988d502be08040aec2c90e423f3a07dcfe103823bf47f280691fc6502c3d88e2701421e6c07d92ab1fd6021c13b83ff1fa20574100422f80d23f8c7f08efd1fca0f7c050879b045e3f54140899501f64aac2f589671fd508be0e08efd28161ec43b681c704e608043198fdb1fd62c241178283274d057e2208efd1bca01747ed835d1fba2c241678cc326a62352034c0a10f36022c9558fd51fca3f8477e86331fd609ec2eb82171fa601a415b8735248d01a677e86331fd63f9413d85d7042e3f4c31a8d691ace09347eb815f1fd201a4364825703d24a3c2e1843b255d01a677e827b0bae085c7e9824d1fae057c7f48fdb08820f7c6f281c10f3614747ef83791d7201a409b93ab0b2606fa126c27f28b102867f081c11dfa35a46b3843d049e1b1c1b785c90c663fac7f2824d1faa157c8b585990bbe17ac2f184651fc611447f4815f1fae0e2c050866888cb3bf41ef8de528164c6c3e6816308ce3f7c20985510779093611d843d1dfa09ec2eb82171fa609347eb815f038e11922ebcefd1bca22ba2e4c2b706dd1666685883304c90dbe51986fc849f3f846b48d67049e0dbc37e424f8476070421e8efd1ad2359c3198feb1fca18d4364824f04ae3f5c7e981c502be11963b98fe90bf63be21b7c36f1fb5102e1ef8a2c838318cc7f581c11faa173c7f043d387d2161c7088a2c86672a7c03c41c19fca171c9fc8fd70f3618cc7f58277050226547f08efd087a37940af8fe908a23f8c1bf85fb1dfa4fd47e9803f050208340e0899100ba35a46b38a7718963f3c7ed83331f2e148c7e843cd88820f5c6b542139fc23f5413680631bca10f44a38feb08a611547f18fe901060dfc51392c900961e6c0c98fcf1dfa27243db939d03e21c7403d85d7026e084a092c29503922f247e940a38096028c37f8fce81471c4c1e68fdd25ce064409280cf016e028c6b893a2879b02dc9f48fd3019e1e6c16f8a3f054a3f5a1c0c03f019e01e4168c21b1b31084e164813484073f9c1f0925312963f741718fcf275606448a940ff81063f8a07dc28f0bba2652051c05d147e16647eb8fd3010209d401f92e481430b6c7ed404b9fc23644012802b0f3602847f480ff04063fac22a80cd27460b4407f82031fd6084c0508fe91d9603ec7ea8fe100963f3c02f85c9004a00ac3c18a271dfa3f646df80a30f6e4e740f8871d1336047403d40a39fc2289c1018feb01423fa41688efd00963f3c2e4805f01fe3b2c1098dbf08aa028c7e8803313920f2c7f183790a4a10247ef842d0f4d0b461018feb01f63f540508fe9004a00ac3c18efd0432) (ReplayFast.packedGroup 6 0x172c26685db1772135430d8b8e8b9715a42b685db17721bdc30f85cb10761e9431b8295121e24449238b5f0ad61e5c5dd461f8c26176c5dc85550ad63cdc5dd461b8dee152433a85db177215ac2b48475177612a46e18bb90aaa20bc41d91f10f4a27549368613064a18dc810829506d60d545af45dfa0da2d7a2edc56311ce17d434384ef0bde176c5c785492a0e051c0bd95648bb717bc5d685e9176629dc2fa8b710ad62eec2b18b9b0d0e15b42b485550dee243c48884710a6e0e642ed86130c36283426b84950fae200445985de8c371554343856b177617d45b88a770bd22ecc2f78bad0ac62e6c23885370bb6184c2b685690dee243c48886ad265a2d2c5af94db0bbf415c56545db8732168433f9345092a135c50686ad265a2d2c5af90c7101a378a2ebc4d51811172e93f856b1775049609291d68b9350cc6d3415d863e1be40ae459b8c0e183c57445998b4a18542ea45978cda19bc63545938b5e08e22afc5f10155149e2a784a886df12941b742f780ae3d5a176c2ed05ee3fba290c0e1037d147e26380ef2ac10e26358945685eb1a2493482ff11ae26fc19b85e909720bd417882c3236d07f62d081fc87030e04372414788ea4bbc2548057078200cc1c483850982131c0d38147267604d436b80ad12f1147633e87c688cf11042334491808e0e743d6809088e7137c93f44658c2a54ca212c301083b13dca0243ff8a7a51721e8c54f270d0f36303956287271dbc09487d48717177467043818dde0dd43c186e283a311440e8436f80ae41dc1e142ed811a0bdc83c824321190b9e5b2839b16cd0b96121823f21a90b7634586e485b735bc37242d1864e0cc460b42a7882a107442542a5881611048df429180aa4e32147c6a90922431a143c5ff0f220c5a142c6f1178109ee30686091a3109de18f905284a713d4263424f8d1a5442126c58b0fde1452125d4490b79091626893fe8463092c2db422f835210d2109c54f2649082e37b91fc84071bdc99a42018c1a181c65641ff972e29bc56189b9173107f61cd82cc83f70edc1e441c983f634040e481fb8cf22e7a0e4c621039107c621d843703a30e149de41c98cf633cc33d856b135626b433b9204838f290c51b41c1811611449e54193a13e414409c8f9a82771d2409d9033027e3cd209dc13d02763c720aec2b706e9049641283e51f71047e23b8679262212bc26683910ead03fe23a909481f713ac97740a584523142051ca630662056c965884e80eb0cb4a5f406987222282025c3a50ba100e6332865705e5005622181950fed004614893d4801b51e415e400b885e51fa003c393066211ca002c05314c1000e001803901c230147ec40039dc600440038fd50006274c01c8efd252e0b447e94003800e3f540088003026e3f6c16f8d648007071c38d87810e264b3400880071faa03ec7ec800305ce0bb47f080051fa6002c7eb81d10462176c133400b8072033c153400580724e8c05b80b30162012c6b48d67039203fc7ef82850799000e01c8003002a3f3c0c58fd10022001c7ea80fb1fb2033c05b8efd0f3600147eb82a519dd00160db9356800700440038fd5000600547e78039019e3bf402e92e5000a00fc4e18fd305920702001c0151f9e00e406780b71dfa012c3cd8d691ace020c03f80a50006002c7f18fd100ea1c4c94292e70a3e047c1ad8db0800f00447ed835f1dfa1e6c0038fd3038600e406780b70022028c0ae871325ba07f4164800d01f63f641528fd703fe00547e7812526ae07ec0c58fd0801b001c7e981c30146057438992dd03fa3f6c0088039019e3bf402e80690fee0d7c006415d800e3f4c77e803f014600e40f893a2800f028c0c98713000e1d849ce8efd00724e8c7f083df1b76102a003c0a30072005477e815d2746064c389800700223f6c1af93ab026e07f416493ce800f3bf400381f188163f820c9c0111dfa00547e7815d1fb60d7c0518039019e01746b48d6725ba00343fb80690316064c3a68fd11fd23f5c129817110a22572006c08100fe00347eb8fd1084a07f20aec0a30072033c07d8fd902ba0d3438b80a3038d057607d8fd90146004400a8fcf007202dc77e879b024a05740c98fe927463f844588d7f1fd5071e01c93a3019e3bf403d8a271fc1057607d8fd9002a3f3c42c8efc824b00547e78039019e3bf4040807f014a3f5c7e884252565028e01c8efd04323662008c0391b32028c77e8011043608640e38fd303923f52008c039019e3bf402e80151f9e3f740c8812526424d4c97f815d1faa0b3c0f880111d3d07060e48039016e082a0aec0a3002a3f3c7ee81911dfa017401c80cf024a1fdc38980b714a205747e9412581463f7400a8fcf007202dc059804b0102020c0068fd71fc607047e981cb194e3f7c0e381250e264b740f88a511fa907c616781fc838f00e405b8efd0432082c7ea412580723bf409293a28383028c00a8fcf1fba3bf410d81c11faa0b3c45141c19b4a028e7ee80a31faa07040e38fdf009602047eb81d101063f8c01c80b3194e3f4c00582c9002a3f3c07d8fd902ba1c4c9738e9e82bb057401c41c7807236640e0807f1fa2020c7f180811fae00e49d181c7259a07c49fc41c79dfa0f9401c80b91ad2359c3e493f91fb6176434982db0cd2545429384131631070600a8fcf032200e406780b71dfa))) (q (ReplayFast.packedGroup 6 0x9d4888471990e651ea30ec61d0e31214632d86530cc2199c6f647498c1a1d222ccc67f0b31094e34882528d4f182c353484f888a5452240c03109011c961908724875713e41d54849888e272a13bc6f904ed210e2208e2c8393160c0e4425584aa498a41fc0d11ddd1cb615b872c906713ac832482d8d1a4332414c07d1cc5209623a90069047067c953481d8c0e559a0bac47d02e91fbe3038f3e8fd71bc49d247ad88aa2122214c53708511eae29d8b048903007424047a7867253a2057c4cd015d1e8e358893c8f370c7c5e547618b06540a3a6c60721591cfe161946a8e6301549334705847e20fa36bc053070a10bc1e046a9851641d232cc659127118c60ca86cd0e610496092882507c20f741ec8fac824b049431883e707c63eda318d1c307d23eaa092c1252389176ea2f919c87ff04540888862870f1bdc97e42a7851a084210fc53d0736134485141b98cd6134423881af908e12dc3f282a70a2905960dc8bb9035e2e941c38b8f09a2087c19281650e090e1e10f832503722ee40d78ba502ca2d7c92a8ecd1419087e10f8bbb0d1a1bac0dc8bb90cd606bc5d284350dca2ecc2aa85750cf62e6c29a8c0316e240942688b8f0f124e245c0860d0bb5087e0b28b5f065605945af81b917721b2c4ef81b91772087c0b28b5f035e2e9426884df171e283480a8b4b207a1fc2091c51507e2048a125c4e9028e2f020dcc6f1037217d45b841b983722e040d78ba50a7a1b5a0dcc387171e154ca8381b902fa092a0dcc3ff0bde2eb4336882b1002206c1c38b8f0c622eec35785e9218206e45d946318f3e05948af8b5e87ff0e1c5c781af0bde2eb41ff8ba502ca2d7c359860f15960c8c8608b250d5e2e6c5dd832b0aae1e8a1c3c5f516e217bc5d6855307fe19c40d78ba5073218c43078acb064602749088b250d5e2e6c5dd838707e210da318c5ef175a17d45b88399035e2e9429d866d07fe20ac94c88010c8616d230dc6870aea22d478987ab11a5140e28194fa87ff06bc5d285f516e213742679528873f16842d3839e87031bbc1c042af8d061aa20dcc61b15950596157855506421be41ff81af174a243c488873f03722ee43188bbb0aae2e6c358847d29de151c523812b0a56364c5d6874d15960adc13b913d171e1d843068b81013a21d42028165179632dc00f805916e23fe411c8399051206cc2848d128ec30ffca72474d9b262eb4a928bba8c6306e45dc873f055e155419083ff121e24443d687a7131e1d820dcc2af06420ffc487891114ee18c43d681b9159518c60d78ba51776155c31842af87fe1cfc1578acb0e9a2ee453b81b9837217d45b8860f03be48ac1c8839928e62e3a3a6c73f055e2b2c19083ff0cd61d343cd8bad0c1e25a44188f0b27fe49bc5dd867d17662d2c3dbc621137d1e6e34b80ab0f4e178c3b0d47d17651d3639f82af15960ffc2f585f117662eb433d879a8e7f06bc5d2874d16e217d439f8bb8855f244448787ad035e2eec19083ff0ec22ee433885f5164a2dc415786d717011d865dd83ff035e1d845d247ad8d1a43343d6868d219a0d7c0d6950d12a11eb615b83210df20dd40db876e8f4f2b2c8f9860f0aa6293c5d6479b8c1e4ffa3cbc1cb1ff11e462bc8e468ee70adc9d08bca8edb1544692475f866e0dd23a6c1af174a136c26e875f177108860fb8220843f15545dd8679043d1b4e19086f920a5177e191932487ff1be4190824b835e2e9429d8535171e414c5cd421f9776087c1258bb90bde2eb453b83ff064a177c369832b16bd1b4e2fa8b71035e2e9493482ff09d205745c78acb0a760e6430795428bbf2eec1988b4a87ff2eec10f8bb304962ee42f78bad0b4229dc2fa8b710de219c436988530ffa26e44688acb17020ffc0a4921087ff1bc43389211013a4b62125c24b16e217c45d683ff14ee2ecc0d78ba51776177c39fc4d109be54a22efc73f24de184c41887fd13723ca456543ff97763bac5af424b87aa1a5c05585f6843f06bc5d2890f122217ac2f485e316e22ee453b8bad09b61cfc93f8613106220dc41c87fd0ece1fd41ff8b810eda1acc29d8b8f24aa2834039821f03e61d341c8824b1166077456585df078d1db626d8761a70649fa10fc221043e0a540ee81df15960f1e19183c68ebf36e4506475d840e076a3a6c47521620f24088886320911d2629f93508e8b14fca6e47218d2211d426047178b42431a382c9df16bd172e717819b21d106be2e581af121e2444373c68d240906be0d781b514191b5e2f785e9175a187c5d941af835e06ec5af41b98bde2eb20d7c1b9035d187e33685a10c1a48a446841af97661b5c5dc854d176617bc0d78b810c3e2dc42e58bad0cda168430688d1100220ac29c853f17362e3c91184fb28851b5e5dd81af1702187c5b8869709c249fc41880ab0ffa2eb432bc5a111a106e630f81b90cad18c65928b9a83732eec1958b7109c2277a0d7c6d7177218c40dd85cb0dee243c48881b9035e1f5490286e70c6e1a3c9ba46d78b961bdc27792fc8caf17a45dc46319776172c37b92fd099a06ec61e8b5e8c3f13b42e586f72715186e4dc8a76840719d410145df852a0adc2ef45db8be22eb22e5c5db177219ac37b890f1222187c31b863116e217c45d685cb171e158c2b585690ada2e6c5dd92170a6e2b2c3078f268b97172c266861a8c63) (q (ReplayFast.packedGroup 6 0x30c496405b804a019c032805a80df009403380650aaa016e32c869525ee0d7c15f402782b2240429d891309be19ac00c867d23da2ff44188837105e20e43e987670f0a1fd42c88443004e0b040fa810500b601ba082c11d032a354202dc86907aa016c2388e370b1e1c04082810710de0df42d3839f08c24b12037c86908861554032805b1366158423e87e9099608ac348806f01b608844eb40278662009a061c47d10e6132a013c1591202244c26f855723da20bc3c285550186030400c82c9069619f416082d7004e277c0b593fd24360af2013c2c9284e009200cc913004a06cc190815900320d7c0f3890109a214ec01286ef0d1a009a14dcf630b15079e01286ef1baa019c03281e712521a3caa582fa83cf240443f84df23da20e43fa80250dde1a345f986e5130e15549894019804a1bbc0d989011baa0194a22801910fe24a426f91ed10721fd43468bf3130e14d42c5855509961b94328835a80332404268853b004a1bbc0338873003225641b180278d3e1b9443b883880330064013829b03cd0af603389db066226ac34891f683eb0b040fa832f05a90a8e03284cb0d22276c445429b804a0c7c6ea8019004e3b04364415983760092024c2f90aaa2bac7904025804a05649c88048824f150c98340498be60122059d50520950126024850502b200946ea80c3018202cc1888f670e32249c7c740b3816614140ac80251baa030c0608219042e0bb41fd89268167012428281591baa030c06080671caa437c3ac871922390126444850502b2375406180c10be61cd4831875900920bb410c821b1ea9012606181591baa141406085f30e6a418c3ac806700ca01247998f31042a3cba024c0c302b2375428280c10be61cd4831875902f605ac44488e900ce016c0248f691ede3d147818f5505460a6c03f818b02d21c7c3fb844121b9012606181591baa141406085f30e6a418c3ac80b302d6009415e82151e8e012416482cf12623e12024c0e903163e242828049024e398439e8d2125ae0584285905e857b030c0ac8dd50a0a03042f9873520c61d64012816b057a23a47b08f591e860a8c14d807f031603a42fa830d05924bd42208f648e6b222428281591baa030c0608065205e237c18887590e6a0854a4148df827e04f410b902c919704fc09e90308e6b0194a4045f3804e0af400c85f303d90af60ac80c1016606fc15e8159004a375468e830e85db2224282806705da04f487a821722390bb6033806520f6085c84142bd8166232c06182bd11120194013873511be06041198f01181604f417648df8a9a00940ac8dd5264a0c3a444c88902b217d4a5c45f38be62222460c441079522260ac830f004921be4b685eb13ad141628288c10bea471a224c327089247a2282c0250d2e0c3c0acc159004a0c0448985050cf63c840ac8065137a20cc2aa81b512022ff447b45058a0a242238cc067043608547b947038c121f1a282c5eb1e4105660ac8f20843f183410f41598e06009209dc60d0b4232ea012cf210a0a009409d8159111e21fc38c854909f21e248358fb319aa21f41c8888911151c66012813b02b221fc790850189ce1c620acc159027623da0accf210a02044c0ac413b8a0a244c012886f027606d4480413b804a21bc79084d10a76019427a89bd02b215540819242804b3c840328025003204dc46f84870275237e09b8f2100ca009400c88df0277045c09d84ed28e1237e46f8f2109ce521246fc505122623a447681371e42030c06080b300ce01940df84f912c20b241a488df128a428246fc0c301822584164834911d2019c46f813d1f260b3c7b549619642238a476c13700ce01940128019022e267c09d8679099a1a64849883b12521e9484e82f08cb3019c032865925ed141e25290fe8a0b141c5908d1f09e614142838b210dd21094a5c45058092141447648a595a243e2282c5071642347c28294708a0f23a406180c10bea141c1a48b070bd2229419690a4914b0124033896126862292583c5f52379141e68f86e90d0a0304583850705f2155416d4b078bea52e4a3886e90d0a347c060859505b52c167c390cf1f1d2b462e791009597086c7b94a9f80ae53820acc06502b129de144885094c743ac35590f48a071a242814a51867e04a21c9c3930ede093a523c4191041290e4998a37a65229fa519c2291a09289e191825e942b021c79546a78ef21a9a506cac1157a133c562499d8646099a007d153001e26724fbc07d01063ffa242c6b10cd2120e2428483006d11ae222846a8b3b06742ce49ef80a207b24efcf071f25275603f8d2a93a719d46f349cb89aa134457a49c394f626b60ef8ace933711f4262497d8dc61e0c3724967810209ac99048499092399c4e442318c1e0a740ef823092ab068c228928700664efa4a3c947197a184459549478c1e1834583493daa322cac3058d16927324e4487c90f29da2e2249cc9ff140e133c5014911864e37f455a490f89ba134c5b348d58cda440a442c4e901fd07c636381f08f170c9c3c58884828713740a1477d808a1df499348d18cf62e62458c66b220522be00d8f8a90b7133497787f28adb16742aa885a82a315b40a84347868e0a0c87841aba72e370a05ec0bd1cda1a5494181aa91470344a104885864e3a3242fd1f127b11d4e3a98ce684f3158c1c3427584f2) (ReplayFast.packedGroup 6 0x2d4437b8551187a13342b642d1967a19f406282d110d2226c3c594bd18223adc34c85550aae20c4607869d0a8e26c490d478b91d231a495a85550aae1e2c633815b0a8e486a474cc3d09a22daa44dc86916a22d9c0da8c3d09b227fa43bc50917c61322434c0c516e90da619891f1267e49842aa83691d191e0e2ab893486d3056c43242cf8aa60b3a168c36905a22efa1b4c32706562f6a142c54909f6347c1b486af2649031606285510dd60a143578869057e1a14125461b83b208da16ac66d28210a1643486eb018a23b428182d50a86186c14242d590d21e0c5b6889b0bd229a45a882d50cda23a455e8877253923b60628869050a11d453e830491d32bd463f82bd1901238e37588df8cea301a469c4350bed21f635786eb218121a6434887c91371bac06286af218121f64ff8783113621f406248cd84522952454cbd50a6a2f4a43ec6eb0d5e21f44398ccb02de274a287c50f2025226e3c186af018a1bac860889b05aa2db244dc89b16e6137c5b5489ba8ce2dca448c7fb10222952447c4750e69150623b931102d615020fdc2292025040608081fb006d15f62be80cc911b1444424488b8dde0d8c3b348839106222c20c84152031222e8c884232039220e80f91a5083e464a23dc551262212ac258847b08f20a7c4414889872212b2441ca9f078121fe57a853515e521f65b588778a6a2da2439cb6b0a7a2d92437d0e302c921a692a80c490c70c8c9824857834a132a3f4c1cf1f611f565f18d028f07221c062476fa5d22dba1c9c82d072512160ef89b9053a20143b491e48033006424244838032120a398c0190e611d9e00c897c817b006405e43ff80320ffa1c0c0190701070600c81c08eb300644314735803254b21c9c0190725001600c80048e330064653401180320042386c01911511b9e00c870c8d4f006467b468b803248da32cc0191d09192600c88568be700643b745cb80321f522d3c0190f0508b600c822c8b2f00648304175803205d22c8c01914c1162e00c8c828ac3006454445278032481228ac0191cd9141600c950c8a03006446644618032361220bc01927a10e7e00c8e08873b006490b438d80323aaa1bec01922e50cbe00c9246819b00640664037803200da17cc325049d05661cd8a22818b0cbc0ac82f90d5e0cbc0ac8547018a53640b788b4818b1abc34286710dd611f42ba911b192e3c4c06289cd05de234a197c019065e05643468575280e20b40db8fcc869718343038c60865f1bac0ac832f08fa1a342ba812b1be60b6a197c31102b10c5600c868f24090c4600c90d90ace1b9a17cc3210d5e151c7bb42eda53218fc9ff42cd8a7e0e6c10f863d0c7e4f1c16641e789b2079a15fc32129b105665b382bf0ce2056437585970d5e48445b68b690a6e2af42f4860f16de209c3ff9148857f2d9c5b4815905da0afc2cb8ed516da0b545b9853708e212dc420882707221f749bd926f16de2b6409142ed82b20b7637586af2422192c05483c710ea0b5e0e5828984723fe414486e2859f0c8c04e845b030e0fc4a4442bf82b20b3c5b68b690a960afc16a80190a6e11c48a59299072249cc2e542d58c1e181c57b42cf82b21bac3579211013a566c054913d1dc90afe2668e5a837306e47a9415982b22d9215ec9b903be0a740dcc6a7100905665b381590b2e2db40dc81f518ed06e61cd860d0a7e08ac88785e9191905662cb81b918b2006462d853718be255c63185f70c42263c21a8325035231843038841267e0564320867d062e4fc45e7822515de0cf44168323242e55a4066424da59e098a0dcc597037231d4633953b0a7e440c63b41b98b2e14e4126860d037231bc63883f3108e1f94a008c6d131e155428a863f0f8d06e615e898f0aaa18346a0898f0aaa14e464981b92a8a320215ec5970dd611c41cd860d0a720af41f985a31a8224cc15185550ff6200430986e10fba204433b91fb0c060c5432442bda21e3232151c3f31485093629c859718d6322c2388c890c120fcc89b92090aaa263c643867b0b4a36b4805422b87360fcc6a094eb14850886268946683eb0e6c29f910283cf1d248144159848a340462e411d8cf61f1a083c543071904162b3935e818b1a14374812b05b5030e34582dd0dc20c9430983170c8a17fa057c3a50a4d01261b18ab0804b006404e83c705620ae42a98187142a566c20183eb00620a7a00cc0250376012400c406f86f20e72033c37918ad006600c889a80b71be4860401980323c82014c6091fed0066033805b00520564439908f003214cc48083d50616223c5f7806f10fe220c057855310fa030c44885570cf23fd4a7284172481030e238802511ae1554904888c80b700a40ac8873003214cc4808025026e0c2c5f7806f122623dc47d84df08e2154c478805b11ae155412680c187e6059202dc0c50182160402d406f8a8e0062014c15910e6006436185330d7e24046ea93770aa6151c0618913018a00a42048bef11ee238c478806f11f5030e01280c50182016ca22858080df13448f6883110721f4c3fa858f286e1642033c1b30049006600c81590a01019610a8d36804f3dc47b282151f19006601281b302b224041ea80191226009c43f889100ca15542ab806f1246220c23e82a280cb19e45fe402791ee0564480891300320194013891b0cf22ff42aa855700de)))) (q (q (ReplayFast.packedGroup 6 0x7e427086970146275c545c3ab0cea21f43978a8b06861ac481b80ac93af07e426f8b588e93335460841f982ca07e44fd874903f2275a5ddc60b1571275e59d869f10761e945328e7715711d263a481f90d2e275c3048b3f075b0c8c2a983ac93af1a5c0fc8749061a275c5fe9467064614cc54f83ad875a29023a4c1f917ae2d1c34f883110261ff430385a32a4e24cc5a081dd07221d245dd4bd78d2e0c340fc8bff06462f5c43e8b452b4a2d3a5ffc1f9167511ee2a38bee843f11ec49941f98d2e087c18681f913ae17c4055882d1a0238bc3148f7906f9275e33987758e0e1cba240c11502221a2a17cc99119c218da0fcd0a903f10a3614a863305f20d3a0fccbff043e19f434c88310eea07e40ee8abb0452182c12494670b860234299843b13ad07e610f8697061a178c0fc85f10156142487e8a67180644a41088ce1051a093a0fccbff043e1a5c2f880ab090207e497681150222262c345448197a2519c240945a97ff42a434b821f17fa0c346038c090a12178c4a585c317fe299a604c5f1043d301e19186730be202ac35786eb05ba30163c6937707d5300e10b8f9c97ff44a40fb8fa718252ff61918bf38aa22fbe2f88a4095eb086457a4bed91421644acd421fa1521a5c186821f16b52fa603995a8843f19f434c88310ffa2fa440986070b463d4c49981dd0722116c10f8bef09da2fb25f7cee91d4e1cba10fc933072219f45f6876d16b22d4c10f8b5497db557c5a94be996b63d4c5edca6703be2aea5ebc70704052956114861514a92f4e29d8b4497a3182c56ec60915b912063468481068215d409a891294774ffc1228a3a933f267c5d44a8990261a7456f8a89045225a480985330a1e0fc44de4bcfa83a27ca5e5c3f1192d15f62bf857c8eaf181c3ab42ed872a0bb25e4c0c518e51d5e8ff85a30eae2f1e0ee839108b52efe29e851c9777116c59f42cd89a20b32012c323004911ae06d846a8e0b034438240f5893e03d2240c03309012516376894493ef01fc4fb404b88f2012a5dcc6bb07d5048e29a8122976714ec82d4af18cda209a147c683051d1b7601986dc84971a1c12542458a7609121e9c0d907a50a961ef82a4934b50a44d247ab8c0e1eaa431d41d13d1116e431955508b5272e57889cb09b62c325d6d0110c7e4f5a5d2cba509b2135450b4ba5943213846064b9b9932519a518c399072e28c251ec97328cd1c0626a84e11479122e33585a3276e122c3804b8f9a2214ec6764b8199ce14ec6844b71815a07442654b5f97d614ec5fb4b1999ea2c62287c2c1283a08a418e850f18512d2e3b08b4b045233d25a5c22916312cae11e8a54964353dc66c4b1999a63372167c391059d2c5e2a48aa6954b14ec5524b11974614ec5c64b0f99da30cca0e8b1496132dfc29f8b8c852f1b0412f425984b20a5a544ca8918652c1e53884d114d92bde5a284d116812bd61368cc6834b06943724af38afe3582577cba109a22e2a575c67d0cf62ffa3a1d17b1a0915de2bb874295cf06dc1c94ae5987e14ec6164ad9868215d416d4ad399d213446864ad1a58e2e32496cbf909a22fb23d9c7b312592ac62a89255154f1a4427384750a3e547a550c67328f1287ea6b8b890a7e2dea509ca1f14252a7e54f8bdf0a7e2fa254fc53d0a762f7254bcc470a7630ca544ca8915bd18c62278630943f287c05289ea95130294617459b8b362b946244a6196222c3c3058ce2949f221c0554a41949e02aa51acc4d0c162b9a511ca2315de182457b4a238c1618446304a1596ca14e45b4488f8cea223a4f7c54f086d277e11489a893b7138426a8a3493af2d6429e8b528ec31d84a078537162d26c69fc89b0939b154466a433d867a18a4a8749bd8aea3a6237dc54d0df649124d9d1f50aaa3a7207ac0f521fd26c6106828104bd26ae553853b152d054623a84e502a106a60d48580933f0cac5ac49878c12059231dc6950c7525f628a897892db13ac07f49618d2e02aa4a2c68f067e15c437249358c120fcc91349318c1a181c660492d9482134451a492987461582491c60d127d246e01a802103d5244e23a84ca868311f41a04773863e1dca390c4e70e4112ae33a86690d7212aa484c6750d6211dc33448f184f632fa1a5c8f106963222480c5510cc60ffc25548fb84be27bc13148958152225247bd2df02c923c61a5860918bd23b62a88ffc91d3136426a89fe9153209427283c120d5172623b85c89137235c22a89be8f17158c94d473b822200da2e4c6750d62172219ac33501991cd623f87348cbf02641e040a381462dca2b6c4e5231111ee1c8836989ca41aa168c5631335028e16883210df215b40518369099a2dac39d8113188211ec32f89d28e77137c4ff4369864221a493f882f23e21e2c1988b6b0e760da45b4478ba4fe20c437c8bd717aa1e2c358827713a62b4c5e7853d12d11e2e5ea927f105e47c44188bd31152409c4b486131e522b4a051c56d1daa15b43c5886924fe20bc8f8833116d61cec5b4854724fe20bc8f8833116d61cec5b488310d3a11f405148778c0e2a823c5c56d05a203145ed81b31ce649fc41c87f50cf22f545e88bfd262e15545e9854710ee486a2b6c1bb05a111ce112872c85a32cf416888690ada1e2c6089255142e137c2398eb7105e155c1b48c0e8f1749544ff95a516d515b659e82d110d2) (q (ReplayFast.packedGroup 6 0x101c06649f393e63daa509c139213510e62a7843893f344a409e908493eb3dbc1ec8f6c93e7448c1ef912693db27b46a68f67043243d24f6d11d1596437a4f5cf67221a0f7c88549e580ae0f0a059c9e5043202ca4f2d0450272422a4efc3bd0249275e2e1812483df170c0f749cba1ae40241209110937b3dcc89a83db227526a651b8f52800700f401d800292fb13341f383e11d66086c882496d8f821ebc1eb87b88bb7176c4b68d491f3525ce0ef81b892db51341eb8f94916b032c99e43cd8cda0f32321c66f105620041cc85b50c864a62168c69509e204b416843158ad60c523a8c6b10a8e364a2fcc68b12f9158e50085391409143e3fe88131266538c53f440188020e1a0fcc47703f20e142974497a6ba1d64353448b937a22d42028167006d11ee3479512800f001c0b243d38ac611f482a406988860f4a003c007036a01a2184c1df02a70a740dc406982a601a4003925505bb2f4c5a04251978e24ca0a9c47b12e60c24034869704a20b7456b860b28ce1f1c0a9867b0bce24b2128c97308f601a434b82510916519c3e3815309a2179ca64448b80d22eea128c32308f60c2434b825088f725cc0348af700d219ac34f88311036181c5a3430980d2001c245830900d225cc24b847b0c1201a43e3867b0bc624b224bc06928ce182459f430980d2001c184848ba4aa2a7a23dcbdd09a22f7a1d5d30f17d50c2603483090d2e19ac4b9882726f61a6ca33867b02a617ac49643098c0e18245f042cf8d364dec578406980d20592122c4970b1e040c16740698612001c23d824512da19f4034869b10621a7434b81b504a217c436080ab0ea20eac3e3860b139642a21d5d41d0ec10c2623d824505bb1a5c1d64245800e06d492a806905ba0914303860b14c22c7c26890a8848b001c03482dd036a495433e869b10621a7428e848b048a0c24a0e8b1e861319f41d583088917001c0da925500d20b7433e869b1062204c34e89e5287a14d458786eb0ea22c2c2878cce85bb11ec03480070cfa49540da848b05ba19f434d882f23e22e2c5d08bb109a209144d485f920cd122e303869b1062204c3fe80ed8b464edc5e38f5280d3001c23d848b12da01a434b85f1036a094405594bd0d82178c3a882c10cfa275c51d860b146a03b457049d795be30ac614860b0a6a14723a8c68d15b1122e034859b0cfa001c92a81b50d360b043e38831105e2b942458a8880d31a5c03483ad08f509462a98bee80d311ec003867d24aa06d43a8869b106201a461f8c37185a11c412840698ffa01a44994751864650c433e834115460e741e381dd0d3620c43fe8f5316b51c0e2d28615218d11ee23d81b5000d11ee23d87030cfa001c92a89d70d3620c434e89df13ca1d44a0e8b0093cb507458649df8cfa1a6c418869d09a22794a0e8afc88f7001c92a870313be27ac23d84d50ea217c462e447b8cfa1a6c9bd86970cd6326c304894108f633324f5c0070e0649544ef84db09a227942f88c5893cb18245df49df93ca45ec4ef49e589a232744efca1f0a39275e381800724aa19f434d89d7106213448b689de8e0742a400392550e062f4433e869913ae277c4184703800e495419187030cfa1a5c34c88310582275c2f889df0c1229042a385e3183603b461049df8cd6206c122853f1839275e6158c190c1214f43e3496f92de0e74a0480cc88f70c8c23d470392e619f44eb8ae50e06307a4ebc67d0c0e287c9ff4973a4aa001a1d5c60707564eda431cb2129ee14dc678481d8cb63fe453b86e28eaf50a44b947518c1214fc28e474981b201da247cac10a762b121d5c48f0f8d0c2633e869b1062204c4178a1f0eae0b044ef848b1581096e335913084a302745d941f988ee1d44432400782ca001c4fd81f909b209440038b4084a307e400384e10aa2094466a8b3c84a307e42a8800709c2137c12883690722221c5a393b70cf22d3a128cbf717aa181c5538d2504b62fe2003c3ab0612001c33e81f90e921a6c418882f0d3a47c4128881d283a27b482689f920ce18542f389f4903b07e4003830907561d24128867d0d3620c434e87fd10c62074305851d091e24cc5e7481d93da27cc826881d13f1218e18483ab1405094633e869b10621a7434b941d04a11d261d5830903f22e9450c904d1442001c6e188310d3a284a1d5c9d703f213645aa83098e920c24003867d03f2133434b866b0aa2285c34d937b149e0ec41d58a2b140a47cc4a08a008e930c2400387490cfa1a6c418869d10c51d26184800713d62874a9589e48613275c18481f909be1384003867d0e92152466a8b508e932b8c3a4860b0a661f1a184c67d14361a6c41791f110621ff40fc84e106120da4443839112662db45d88b1720ce18545d54309861207e250dc1f909be2d6433e869b10621ff41b4839112662d6a50cca1909a2286a184c4df061214cc2a7917b0a392a2e50184d1140d285e33e869b10621ff42668a0709b611d44ff84a907620e444998a08800f001c4ebc3270fe10c2626f867d0d3620c43fe84cd08ea12a41c889331741001e34b830903f2275c50b8a19174a134450d904d0686001c7488e930e5d285e34b83090cfa285c33a887d0e5e0d0c0038e92942f154450d84db142e33543b693fb1439275e0fc84d916aa07e426f84e10d2e15444eb87490aa20c8c5458a4093af) (ReplayFast.packedGroup 6 0x1be449782ed11c6503415b82bb06760b5c36d8f2885af0adc37c870d05ae507a497c6f90d2e16cc17688e3281a0adc15d81b7116a0044794492d9062241e3fe88e99ea60592471c1e905d9231e3078ad890bf4d0442f87fa915b3ca40f4447b864a11ea455d53714ed227e764883c9113171c2fb42cf8cd60b3c31e941090ef53944e18cb8903b261c5be473597522e4c1668b848a8723a451c4159946205621ddc5b3077505d601781748907151c24141d783ae20720fcc54303f1012696180488b5f1abc47144798b5e1cd2057c479015d040602581008c6309f4318411f8a86047a392c6270a0910363468b3680930a0c02442ed85da0c84392889b067a10340d6896e881b00341768725113626fc30987b7036606ec20688891ae621dc44f8a510a09227e4638165113e1e9a43bc00d160621dc65494670f8e137c4974889864206b42a3850528522662392c2ed0dde1a5c44482b724be1c9415d833b0e19229e3e88ae691130bb412e8ae689331264a3348778e1e2c7c6598cf11a0a28cc87347bf8cea52923d3c22904b10efe266888885db0efc176800d176229ec5c281bb17520b345c986f9056e1cb4860935b0f4d1ef6794861310ed1e9e50c82ca843f087c0b243bf85da0efc3d381648f6b22b481347a79b8620dc18f86f9056e22b443b43f38c26241a1dfc2ed001a2df41df81650df20adc13b90c1172e42441f987be877f00345be8dc3106e1ef44188813171606ec5d08aef14e61cb40d9822514120efc5b681650c1217ac7948bab0acf184ca9943bf872a2fa2176c00d077e0bb43da8a7b170a26b40dd8ba90a7a28a43e342ed877e159c0dd860f1b8620c433582ed0ebb370c41887518ffa42fc0b2463b9b8618464b488308acf370c9bd866b157e18340dd915915890efe0068bb1001a2b1c1df81bb16fa24b45d043bf8c222df21ddc39b072e2f22176c93f14e10aee190942706e908de1908388840b0c8c3a8411b8bb628d201cc53f09aa0bb2006c5e30be2258435786730dd6003419190c1180900360068039040a17142408757119e28f408d42058f4e258401c800d0d5e081411b84cd057618ea11bc3bb0752258400687a7023614543578ae2840b495401c411b919e1d7201cc00d046e25843d3833d0d2e1e3408d87f30a120efc10285c5041a0c3c331803911561b7c45342058d2e1fcc1c88204877f1a5c006811b0a1222dc4b0411b8f1a003411b89610f4e0cf41df85670b8a08343328663025a523408d92f70dbe1334453c6eb0d3e2e6c41d89770f4a0a3431b4567877e00344b087a70ce60e44102833d0d1e1abc26684bb105a199c2b38e4e840b1a7c1028b9a8acf006c2cb43bf92c21e9c3478791186a325a006c00d0a9a336c586400d961a221c3d38b0d046e1a5c0da868f0ade0cf42a686af0dda40d44a28673062a006c01780b1077e2654006830f0bb6229a293d0d90ace149a453c959114d28f63e3867b15f925de6118add15d11fe63fc8ab51ec1120633184810ba108de2f887a70d2e08dc26689610d5e06cc4bb87f305761544a2892ef02221d7a31dc4750c761d7e1dd83a90bf108de3d38961046e18cc4df42378bc608da3aed42914791cd6161875c84c31cd433384ca846f1a5c54f87a70d2e2c3c190823704ce2c0433982fd0a121be445e9376846f1a5c3d3823706421be43af80aa846f2c3c3d3869705fa14243c680ab046e0cf446b820d036e0674130870c961f1a5c4bbc32112ed27564ea871e87030cdc347838096030c8c5f9815d0e5a1e3462a493f927e29aa56ad2552966281a3d3c6970f4e001c54fc32117e524b629e95368f4f001c34b878d125a1cb43d3855e925b2c3c2f18b01153e2b544964b0f800e2c3c3398b0d246a060c3cd4b0f800e2c3c190869717e52c3e580867d23e6287c3e34b0d8d2e157a585c2c106392c0634b89770642001a549c5510b8a120454947a78f4e08e24bbc67312ee157a57ecb6f09b62e8a451cdcb11452bde8c1918707be3e4a363c6c704cd2bc634a8669098e0b8405647018e0231cc26c8a2e95c716fc4bc494f929e43da269c4d31535071e0e394668d170c94a874261810a27b413040198d160062130cc0b04c1071e08e81c695c300b401785b0956b1fe47b782151f110b4e35782d291231bac31b4247848e546ca5f425991223d4a028c05104b125461578717064a184c4a8478790361e1c55a492d925a519a56fd179191d18b637783390c5906f60de857c925b24b43e34ad983be28da09dc39b02752b5e23e90b49597114c3704aa7881a225c3714a4983361b92095c57b0255102e01f840a89e315ac278492f8cf62922278c4f12b411ed63da892e9547327c29b853f1955122ea03848a945318f451b4a258b421752496c67b0cfa24b2497ccbf0c222cb2432c66d221d05665128159145114ae5f184b910c9120e49784830a55147606590d0893314741d5448d9056126494c880109192a2663e90c91e3d293e52783dd07d23ef2527cfc707c2476251dca3b149e339253bc51d1801233ea1c8dbd119d293e1ca8399197928ee1cb8399194528de3369118880f357445a81a9099505d61a0840702e9218e4318b4b20262c6251ac08b010a220c4ab4a21aac200cc6584a1da11200cc20747359c0e1cd401b4a1b80660f0a50cd34d0f31285e2d585c4880f))) (q (ReplayFast.packedGroup 6 0xeb2431d041250d1dd604e879a8ae711c43d541d78ae61b220e5c6f926b60cf40eb889b11ae0a2455382fb034e072c1c6879a8ee70cac123475986ce265430e472b93be0312388c5ef01891a9e89f917d04323f0a344c5ef077918c629289f08c5719b454f449b89360f0a311c4e1127e1e244344591a3623e841ef91a28b1729e47e48acc8a4f1a5c2934565864219cc35786ef2415149e5198ed4895b1544125449f8c2a181c42f449d83ba0bb2241c331050d000e1ef800288af19b45b6440593d642641f483dd1ec10ffe2f7855e87931a6c6e1867b19210efe1958b5086971be411b433583ca078c01b40e581ca22fa103c3050d120c3a001c00300ed07462c5813481fb19a40e780fd0e3105d68538575206d059e9cd846682432f6c5ad411f932a1a4c92a800a8227016402983ea8017002c2d9812102260bb402c892f0bd60f02089c11f0d2e0c3c08986750ee9044e089811f02ce04841c8887d001605d4358811f132a1a5c18783230aa219d42d986c908ea1cfc395863511f628a49ad8665209105d634f88310ffa24cc41c87f50c020b3c3068201196a54d46644121822604820b3c5512a41047e2d9800b1606044c0b381750b6605940e8853d0a721c3c521811f0a4e270a0e8c2cf077e519a0bad447157d059e00585b31606044c2f58167072216f4400883702ea28cc34f41758226484a0b3c4ad099a21ba089c17d0226044408a800b132a19d42d9869702ea0e4424f84a502ce0c3c0e887070e7e16442f5820712fe115c1a582cf10e6159450a420782ea127c4ca81130d2e16cc0058167061e074425283910bd622bc48085e112fe08241a582cf06fa21ca0e8c1130d2e16cc4ca800b02ea127c0b3830f0cea1544383872a82cf044408a867503a21894311816682eb4a7c2f5811302ea1a5c2d9800b03a20c3c3838675099a176c1a5869f28ce20c43fe887302ca29a43978a8b1ea5074645682ec82eb19d44ca81150222127400585b30d2e1894311816702260c3c31086230c4a04542d981d1006a16b40ba895d040e12e4ac38d7302d6120a103c5dd05e105d63118625022a16b401a81751ae6561a0e8c49d02260744a5184f91151074608881150cea0ffc28a80370d4e081c58d8bf12579059e176940d03d221e449787731636025419a400b8cea002c35884770da650a4858800702ce1a9c202952e82cf002ca1486d3000e11dc858875907fe059c56a400b8016198c2cf886303a224041ff83c907220e0e266838303d724cc0b241d18aa2452c388858907220c8c897890305a9002e23a90b10b66265444b81d10016566c0f583f7117107462a890ed08ea42c42d98995112e18ac26686750cd21a9c16283a500962fb421d818504160b4c34f88310ffa059447b8f5310ee290c29a870e8017171c35b891b04124d6c2ee8637014e1f0438389e701020b7c0a4800b11424f92005c7b900c6074400589d90eb60354318491b8b6617842f590430c4618cc9de8875074a246c3bd896d161f2a2c53448978cea00d439f8207112e4ef4586c6230bc1225e056959b112e07a423c4aab9f323e7c2888f48926b14e449a44d389a62aaa233c3d708cd2c0697392cd089645441ab4afd833606747894aef9f0245741ed915a848f0a741234ab592fa2ad41ec8f8695bb2b740c34a1b803a286a574cf5d08112ad655a90ee889f0a9c6708d44889b113c22691a095c7448c225912a8c734fd413144ff89fe49a205ec1310c7202f410645ab8b56078c2e24add832e148231cc6950c712b6633886af0dd2484256ac2c51f752b2e67c83ee955b11dc35886752866522a1dcc66f16cd0e9e1d383b90a292a7e3378b8a924719b44914a9d99d614ec6874a9b955614ec54d4a8b83be2af2543c32316490e0618f8380950b2a1429d8a8694ef16cc387853b091e077c5364a4394de077c561448d8cda0e642464649a9e627a231cc2c50c711866099819d0c324bda2b0c57b11ad13ee2738649076704541d985d0896313ec93443b787322dda09dc66d0a7e04ea057c0af0ac20edc08a84b0947b337c5d34a39986214ec6224a35871a098a481c9030a6a23fa519cad509be52ba518c12d066e186425d42538d2e3b541298ad08f532a74556422d975214ec5c9406f8f5201ba0bac175045928a662a935b05e528661cc8397183126b61f88391148524a600d802f07861c42324c9290c91265615d80068137027419183c701364e824c3c32327420f1a4c2c6970b6617da4b1c96314f5026e2a9809b1e9525de2a9809b1e811e7699b94f5171118ae05785608af311dc2bc879c85af42cc94242bb85760b5c19086f913a6483c315870706be0db4056913d204118ae2a9955d079107060e08aca85770aec37782d70aa60c840d681b3036e26644b0888b0e190d962bc862b13090aee16b855306420aec04e897706ca0d8c96c8875078e484477b81cb05223b024bbc1b305761a5c185815c90f324bc39848638df2483215dc1bb036624fc0db825d0df20aec45a8363002218da15dc6f905ae06cc0dd855306421a5c18582bb0566218c2f585091d4e21e2431c1ad05ae06ec12e81650c0e06dc2a985b3296a1a6441887fd102624cc1c8843312ee0fc4431902a92ef52ec06649618caa3e8a49fca8b09b2137c5c4492f806a3e9236dcdc11c96001216bc6970b66) (q (ReplayFast.packedGroup 6 0x4dc7b5803b01fa44a41f4813f207e03d40b4c6dd224a3b6489140f5826e01148908f6b01fa44a409f903f13f21d0434a80ef07d2402401d91231db2449407a81018116448c71e8e3f09821cc4129841319f103f64f990091ed600ec88b80fd21ae25640b48a45145903f6022912101fa44941c2805907da170c0f483c11e1e21d207ed0091ed600ec20c843f011102d60778506811303548b78090808b078c80481371c7a011405a8049011102d607c842301aa45bc3bb4089a23e021c04490bb06264442022cf6b222e402405a84230e461f344108045109e08ec11f90d7035644b205ad31b016903e62228443225a169c89540f38846124206ec07d04663fe411d912d011e09f4995400f801e0b72067d1090e2602e696680b59086448a007c00f2242449c89180b9016a02dc1c6900908460bda007d127001e02c62209122801f040489380b5001e02c489484b9224642140678f6b151a48c42ca8d5521764dc40d881b70aea36d2067c13702023dac09c903f01e6141a058c00f020213347b580b113f204fc1748741207d02c60078f6b020227cc05c80b5016e0e34804883f0e264b9c05890851aaa42ec9b881b70aea41fa058c10105d203e40d88e04801f0404332865b0cce27cc89380b9016e02c471e8e3f223e037480484171ed6445c137800f2252033c0c690bb2246073441f8713259a23044e48377224a18c407e841304a5073609f816b207d033e7b5803b00fa04044f980cf17ea25640e69368801f447c05880b9016e105c88b826f01ba40247b5803b00ba01f408089f3019e12e489190850322003c3998bf502724e744ac903f1392073407987192249040611681012252449c1a09121048e11648914247861202c405c82dd016e105c88b8f6b13e6091c3e54341861202c405c82dd016e105c88b8f6b13e60d0420587ca86830c2405880b905ba02dc20b8f6b020244a48938e3d1c7e27e409f903f01de12fc25e8d2f0e62094c891430985ba449c209830882030374804912722460b744f980b9016a02dc0588e3d1c7e165420b834104a60bdc89083ed0202170c89280c50b02142c42442f7a24e033c23387cd2636210a129d11721ae094c522804482030e141f6859500b2170c9d482f7018a126c1e087ed097242e4080434188260b7406e9009224e0c2620c9125084633e489042dda24602d405b80b922560e348048309224a0b741a0440b8476090c11f90d7222201644364341816a02dc05c838d2012038488b8247016a02dc05c9127071a40247b5844313e6033c8b788208613449c0709117016a02dc05c838d20123dac4f983091e0a291a184c0b7048f08ec121823f048e435a16ed1270172104c21194932241094e7b589590816435a123d075222108b606e900883c70f947b541ab8d524442075c6e90d0a49346f586e2818703ac28281e302ca08a47f9829d018617bc0d540c381d60b240618007153506ae07581e302ca50743c787ff0d66123c2d183410b6d03ae16e8253045a157c24f80eb0186078c5c78a9d0356370c29d883b156e30ba0d5c0c303c62e3c54e81ab188503ae06181e301d62a5c1848b8081d7030c0f180eb048e19e46e1934910762adc572424781860cac51c40eb83c603ac114824681d7030c0f186791b864d2441d80eb15c9091e06181e30d6628e444b81df048d127e06187a91536313c542422d8bd217bc1a0822d115a26ac3d480c3150a0cac24f88a8845b030c439822d03c62a0c588848f275e26e2129c2530ac217bc51e4561891e078c11d8a7702ca3d4c3fd880510221582129c25302ca159c418883b102615822b3cb070d3d15863d28505213a078c11486b30ac1094e0f186b30a0a0a7412988311076204c3d2834f064a05941148561886a543c2b38b1084a71e74129869e8a0b21cc061ca1f115e1a5c3ce832103c608ec28280c311721be41c481e90682385c2f582fd127e1424715434183c608ec53b83410e1d030e37c88af0576030c282879d03c61a5c358832106ca2d7c5c08791014a4cfc2f5882f151249fa1b2c6732415030e282879d03c608ec45785330d661594377862d06ca158412e82bb16be1e4433e822920761bbc1b2862d0d3a204c061857b0dcd1586190856103662664373450591721e7419085330df2258490786d1117e23ec11683370a0923ee299879d0da222bc0f182bb16be2bac5c082c10d3614144188791064a1a7465748bf8df2483c3ce88af1b8620c4417881323e205943678b1091731e743588533154122be51e8a1f0f3a1ac415f48ad954a2a523c8cd050a76338a282c6f90f221b8c095850491532aa429d8a988ec34b4c1ba448f97420d0629d8b8a83c7078c50f4253899a22da0f1c761147a123c0f1809d075a0c8c29989952862094c45481dd078e0d043ce42538f3a0c8c1d69431013a14cc12981dd078e0d0621b840306820e72129c6b325d2094c49f48a98d6621ba129c47d025a094a0f1c1e3075a2e820f1c53b03c5225e672853b1a0d179e19e80cc83cb179c05541e3875a2e2a00cc1e303ca00623f7cafd037d0a1e2d186b30fde19041434879878e1e5c43a47618ce21bc443c87610a66177c358879c8ec30e243b048798646123a43bc6b126491b3e29986b313661b3a0d5c1ab150521ce5aa853b16b10cee19d9080908b145442243ad8bde) (ReplayFast.packedGroup 6 0x1dc04489bf216e281c50789fd064a0d4c26d893f0f1227fa044c077140e0a5434788710c6617bc4df8d4500de28244fe8325067e0d3c3cf896913d220b41ce4077867a1a3c43889450ade0384066406f8b06030c43e8535140a160c061806f02ca283c36989fd009e27a44f1864902a501be03780770aca26fc4ca8a0880ef14d45028583018619d435784770c3642c4299800700ee28242e480570cf6282c23c848a80ef14d450288710b06030c1da8481155a4bb2037ca010ac614f40828a0680af1a6c418881302ca168c30389e9187605949db869b106227a44b4853307220fc420d84331401013e2f78a08809311c4122404395da3e82015ca3f1322097a009c2b7063e0cdc44d88d70d1e0cf40ce81cb1469004614e832d28c100261f490f28007182c11482c1090500064f991270012000c892912313924e7438e8001207e00ac59c8f6a801f11540af400981b23daa001d1270006448401580090e26033a004c00301724482001c003001e4022001d12701aa000481f804300560024894800322420f8c249877701e61c8c009873880070024894912701aa000481f8043011a00ac89183dd088202242098419224a022c1c280110c623ce485d850b1ed6013c0014011a24e448c2209129005644ac2c38e151ed500268938001207e010c0158f6b1bfe44844f9800908320044892400f801e000473d800100ae014c21783850be20f12007c00f085e4fcc19183ed26461b6c27484a1148100461f691271ed603544f991230882000481f8043070a00ac54680770e9e1c4c38a871d259a4ccc3e783cb002601bc84284b92256004485d818f228a0244285841328fd00461c2912313e603540158001207e010c03b871d0f9e110438992cd0796004c0379085033e12e489584b500c601f4045800f029a2f8c0248453019a00441348015223d012689184410056000481f804301aa01dc389806300fa44b4024911f04fa0052024c02b000240fc02180d500ee1c743e7934b1c7a38fc02482ef222e16fc2358e89018a156c517406f80562a3491884411aaa0d5c85d912b283218c202bce7b2645013e000903f01ce1c4c38a822726660584007818f031a44ac88f84510a020e7c03740019c7e38f400080572012003c027809300ae402400081851c7a38fc10540938e5e027a037d1110e0a445a02bcf6b0076015c8908001005605ac2619127036227cc00484130832103c89240579ed600ac6ff9126801320fc0688e1c8003024c890912700de002484280b10001002602b80ef01b900068918001031604fa000c0b52252449c00483d50056000407187130e923daa071d2cd25ce0f2c009934681bb051408b40938126449a067d1091ed502d600484f5224e00241ea80932242449c7b580d9224600ac0bd816b201242ec01d883f0e261c54113933301224e6420991250a0e02d4071908503162c040b08f752255024e7b5802b02f6024a004c02b001244847b580cf224d024e6ff9008808b256c4b584d112bd002600480f100de487c27b90fe8013448c01591291ed60f84022912708820364004939d01b90026209912300de00ac4e483cb224a002499180771c3a4022022d12300de00ac4358385224a011404940f1a24600ac07780f1210a42ec6aa92311ed600ac546912680df448c08380f92252449c243802b1c7a0f7423a81ab01de04e42c3912b02f605143a084bf1ed6402443d806f007601148908169224a03f408041aba24e42147b5802b151a48c46aa813f82d642ea09cc0f92252449c1ee84870056138c3ed8a8d1ed5041e1ea80f92252449c243802b1c7a11d43c49123182a0454088876d07463dac54692310fb6138c2c3912b02f606740b59009217601146aa9125210a022c207810703a101be4218047084601ba07cc4e7224e13ac252912100563dac1f289fe81eb090c45140dd8e3a20fc049c17b201101161f0837f088e46fc41f402ba24e448c2208063005604dc0078e3d1c7e05ec0b68183207e42ec0738f6b13e6036409c813f007a42148948199008a06fc06e809322420de425c912b1b56447c1e5807f0f624c6c96b93211b2a0584134912d0a220e34229912481bb063c25c912a81273dac03f8e3d1c7e0d6c1b5911f222e0c4c13791111b3a25642e18254808b00ac0bd903f1ed604fc8948181030638f471f8d9a80570114890802b032e42ec0ce912b0192402489189f3012644941c293de81271064446402b8056024c4fc8f6a812703d40159085026e38f471f8f6b027240fc0498e810a41024e07a83730056421471e8f6b027240fc71f884c805740240cc8137039a356481f804301ea04d401580f901aa448c031809303564492049c199026e356481f804317c642ec09a8031001e024c88f818d0626444413f80dc8127066409a802b05060d8c1cf80930a3a1a3437681c0839b4024022912101ea073481f804301aa01f409b8e3d1ed6017409f9129096a12e489189f322562b8c76c912501160e140f18049223e21140ca827500b21fdc4e5939283c7402481f80430d2a066409b800f1c7a38fc13f846103b2114c0f1836301263404ac541e3a23e065406e41cd81ea01148909009026e38f40d880fd011644947b580d527321c8c98d912313e627220d8cf6b00760e148929123035727cc76c40fd80ae012442240f5a012))))) (q (q (q (ReplayFast.packedGroup 6 0x182440d4139974e19ec34d88310ffa1bac03b86af075a0c8c908809d174202a413381dd11d1047643e8076816336e4503407780ee2e8c05885e9174d01de0588ba70bde05945d08ac5045216cc2d280b1174e29c438789b9057a09643fd8b590c2618543c28807175201dc4df8b4481632b14058860b02c902c609c8ba301620474299813f0d5e04e45d1867b158a05942d2869b106220ec11488130f4a17fc3098aa116b2001ca878325297e29c208ec139023a2e8a0a2c139013e0aea09fcac50d2e04fc09c8ba30abe02c60588ba0827f183c2af8ba08273178c5d08139168a19f4562860f0f8e047c06141398bc62e845628a710e1e04e43db8b59053a06e40b241398bc629c45628ba10eba2ea204fcba3013e04163038164813f4ba40ee8697013e1dd42d9870e813f2dec08287b71746027c1cd85af171104165bd81650b4618345d38ba9093a3c6a058c70f25d1027e5d3867b0171024e23a84fa80ef431ca7382ae80df013c03b8a0100de28240278057141e02c4503853d0bea04e44ff406f94020144503853d0bde283c2f889ff23de4dec33581650c12209a027c06f02be0514027815f012627fa037c06f1402054c2f7813f020a282a044d0470cad01be0448a0102be01ba044c1530bea221404489fe8127027c049816482a7283c0a98145941e02ac02b8a08813f0144044ca0900ae283c2f48a0b0112278a037c41300de281c02886f70a92282402b824b141d01be20989ff00de0ffc504409382be27fc0a280570126283c04f84e9117a084a04fc057141e27fc0498a07140615cc04f8877140905160af89ff02c2283c2f785e91412282c4f18169011205120b4c15f13fe058450789e30bd2282c2f7808902be27fc0b08a0f0bd2282c2f786f1140204142a4824a82c3015c26d8a0900a2281a0afc5f5141e054e02b85f114110516503806f940214f42d9806f027f282402b85e9141d04165048057141e17d44ff8a030a7e187a058c1050161015e34b8056816304fc05889ff0bea02c44ff8a010c1a19b4507814522724dec1cd89411406281427c854081631abc5008657100220dc0a2867101621cbc4f44145a472283a09cc397020f23540b241058b6601dc0828a00816301440b289fd141208ec4f180dd02a501be30f8a0a80af02c450880571416188468089950d2605943358a0700de20c434d869f0c7e133426d893f13fe1c843c488b70aaa28049048a0480df01bc12d816480df01bc6808a068163283c02b8a0b0cf202e42f589ff073202c202bc165141e041c4fe80571422185486540578cf602e402b807714020e6c43e8a02820f283c33d81650b46181c4ca9201247207744188813020e28444df86130bfe0894466872d13d1041e50792391062204c0b285a30c0e19ec90081dd020e185423985fe820f283c33c8056820b1abc504860d020a041c0ee80dd063e051450185f513fe0e5c99282850f3614cc2f48a07011a282c22e842b1192195a083c139020a28240838145140505364668164820f282430689ff072e16f43fd88070f0a04144f1810713f6254409f4145827604fe2f48a0a827304145048139140604ec2f68a0a827304144f18a090c1a041c2f689fb14164d043fd8785100e2542083c87105fe13fc258838113fe281c0f480dd08ba43ea082ca090826283c15d82ed002607a2080c5fb02c903f630a8703101a419a07cc6690a2a226206ac1650c2a2ef2028c0fd0bde17c42e180510a9648740c08a4080a3153402840a784521dca028c1bb0bde157c028867306460f3a028c0fd0dee014431b85f10b8617bc33983ff0c4e0f3c3148c35030206d418780f91106255c1be405181aa03f437b85830b8617c494a86330bc633fc02880a71b26095c72185ef07fe1b8c85b8101000e220c2ed8c6281ab03f437b85830b864a5431985e319fe01440538d9304ae1bf461a40a78d620fdc96193ed0f5e1f040a480a70eb61e6481b842314b20ff404080d500c240e2080c1b5040d03f62f780fc816b2e0c5de80b5173903f62f880fd1a0202aa07ec55f0c52189c07e800d22960df207ec55f0c4e18a448b837c81f3170c18785da81e70c3c4bf40f18d2a380a077c2171149039e7e08a6481c7270c5d840dd8c922822068c2912741033e0ee825881734edc0b240b5926a0592049c0771422024c30a8a0b0bd2283c33c90110163047c50140938d8a1aec36092110161022650481650b4a01dc50886150cfe024c04488091062174c6e18a0f149e16443558fcb07be4782049c07702ca282450886150112202441885991b8607cc5078633141221e40f4864912b21aac20240778d5e01dc0b288910c26024c2fa89ff0bde282404f9325064602c64f486490f4d027e2a785450a96280c5028573140d024e03b88910c42282c3098a0f0cf6283c049869b106221c403b8165105a29443868553012e49cc287843714120e1433983a70b7e2b5c9de409380ee024c50789951412178c04f8a0b13f6278c18581f700023384430409f8126001c507409393f617a4505868300ee17d44ff85ef13c6113c50481f70b42000418288610c2617540b2880901131ff4287893b0a9e280a03bc63300ee27ec04485e91a8a282c4f1844f03ee00041ae8304811301dc4fd8a0f132a28242f189e313220c2c50581f7000101de31982950dd6) (q (ReplayFast.packedGroup 6 0x3a439e8017038607142ae879883571ac435b8475035606fc1fa80ad001e0fdc31b41bf8d2a244a0d5c7070d2a132c358865d0d2a0fd405682df11ba17820cfc69508ea1294263419b8d6205ec1c28cb082f71c1c99d80ac81e70454063817b01e60adc18740f3864603ca0bdc1310646509408d80c7011e11d433a8707092e17da0bac9b106c20bea08dc9cd0aa20c8c52080c789d211d4a39808f0d2a031c35b865d0d622f0408d83a5013a32c40e9411b88ea19d4a3f8af0818f0c8c2a89324816f01141ff40b5816a2ed2047c2c3011e02dc27484eb09ce2094191811301320fac02a86a2816f11d4476408f811e1984860408f8cc20c8c1018323011e1454a1783730b11023e37c82c3005e20cc0ba86650cc20c8c33a81ab011e05ec05b80c7026606740cd885105e2067c31c408f8d7e20cc0ba832308ea023c0e5816d016f06fc29080b7023506ae35f82c310660c8c23a81aa82eb0b14161832306e216240ba803683570fac0bd816d011d05d61b886bf106605d4a83830e82eb0b0c01786bf01260b14330869502ea0e943af84a5028d05d635f837110664e1c18740f382f6099a077c39d04cd023e3dd9595293d011602281f5036e1abc33980190b7e2a040d5833d0be201142e1875f0bde00344168b730b2e1424079404381de010a00cc5ef067a01140ea868f14a207d40d58019166e023c591882d1ae606dc2cb830f038d023e41686eb06460e742d58095011d00662f7804503aa04c441681ab003204b419e8a510522071a00cc68f0ce605d461a8d7305d200620e3c0450be2176c0d585e30d5e0a14157833514460af406181c6857b11d42e881150bf10abe2d4958685231b9c18742858bb62dca0eac045105a1bac2f8868f0b8a17bc33181d5090237cc36f824b84c218da0eac68f105a171433285ef067a178c0ea8a510dce380a0eac20d27d2285a0d5c04503ea025c02281f5105a1bac357867306ca49cc2df83a70f4607c208dc85104c50116022811b0bde17c44c580c30d5e3b54a33907324b9046e2f78916808b01142f785e30356245a022c6eb119e497c0228425294501164678323285e0a542f88085005a0fac92f86eb0d1e1abc33985c10b8618cc37186e1064a046c16c86690966275c4b5894306a61efc02241ab83561f1c33d890c824b168446340f985761eca047c28904c5011e37a8047011e29ac0dd80b10bde17d42568a6914da0ef4ab540d180c23bfa023c5e9008e1bd42f785f5011e12b41de812516dd02ce9b28f28811f1bd433882bf046e483ca2992690caa0c0c5108b30808f171ca29830324d201bc07c85f5037602c402382bf0f3222f40fb84dd1679011ea298303037617d42f785c701f21bd42568939008e0c84a29836d02fe05ac0bd80d113d9011ea29830300de171c07c85ef0dea17d425681bb127222f41de92690ce20db40d689ed12ea07a409a823b215e092c0598f3d26ee05c47b98faf1e223d3c0fb804701a6227c04740f98d0e514c93486710716113c10782111322007c0168031006a075406380cb03764c0c3a580f908fa1604264427d92ea4e52134c9bd13ea0f9c1f0913284c30e7c3b3425b86ce2bda12cc74322f6183465a425788ee049c36b852e84ab1bb42b88a4884a7172c06686e3050618da125c24b29023e3a125c8cb016503d610d80f4848f22ec7cd424588ea147a116c6ab040d08ae10a8f5e81d718cc6a2828301d5089e8558cbd19f6345c49a8d1a84273acc58242078a9a396a0fac82d14a2179a0f7c2ff0e0d029e30580a683c714d42ab94d483a31a4c00540118d0200420e6c6b110c5072e0cd8618815f154405741c189ba27820d8c5450af106ae3ab80c2833f1a44130418f8cda07d20c5c47f098d05a6191896e82c301640f7415fa1021c9209cc05116d903b630380ec813f55cc5fd407780ee00e40588ba7027204dc5388029168a0aec1858ba10bc62e8c0fb815e805302c45d3803902d200a404f8ba0805317c401c807702c204e40588ba702d22e8c33d8b6b09c21a644188813031601dc35883ad02ca2e540148b7a831701dc01c80b1027204dc5d38b6b0df20c7c6c9818b001a1e6c4e98431031d062e0588139026e2dac2e1818b031f1424092418b80ee016c01c40298b4a00a20b4c5e301622e9c01c87b71752370c41b8077056e0c7c5d087bd02c905863098f288273281c0d98038816300e405885e900ee00e409c926902c2252c51f872c82c301dc01c85e90bea2dac5388073027249a45d18b4503ee04dc37c87991ee6430449c415f82ba0a9c0004139807201dc2f78ba10d5617d45b58a7100e619c437c831f0e0e1b2409c8b7b072e3e540a9c4a1077904e633880390df2484403b411d85fe0e02024c7d30fbe012201cc16502722dac0a98ba702be2dec304811d00722e2208ec11d174605842f18ba082c3054c5d3811d023e2e8a0afc153174e04e40b2811d17462dac03b83ad0a4e2e8408f80c3175a2e220a9c11d0bd22e8a09cc11d0bd62e8a08ec5c7027204745d3956d10761e945d4915f16b104e608e8ba90bea2dac2f78ba102ca185409c899f27b2214c3fe865712662dec1c883d082732dac06183cd1711047603b813915b204e42f7816516f604e45d0811d171208ac5ca8a8700ed04e65d3866b0cf60474061869b106204e45bd8165027f) (ReplayFast.packedGroup 6 0x2d62778046815f02bc48a88fd016a01fc04180811df61f8c40b8321018e23cc2a98f7702ca1abc838891d120a3d442f2890a818f011c266808300fe3f141ca84f311dd02be0578914816b011c27488f8815f0c8437a8671071100e607981130072031c307823b01d205140578391016a14d45cf8a2b099a270c43740af932a247c33a860f28ea0b3c5db8535173e1ac423b873f070602ba074c0f324aa044c0638413007203cc307823b0b6601dc0378b63123224743118ecd0d3e20c441d87fd10261e941aa82a10532047c5db9475072202d429a81651dba03a4194861706f60fe2089c03901e6031c08981150236331429e861124aa545c526411b823e03ca08ac11301e600e4063811f1a19044e01c80f3018e16cc5c29475072e0e443b68868807319e430787c7022600e411d80f3028a370c418881302ca14d452a811f1731044e01c86d301e500e607981131b8620c4417881323e218ec01c853516ae11dc0b286cf023e2d72089c6790d3620bc8f8860f0f8e01dc088cc3d0b0a264a079c0c3018e183c03b953704422e4a063c0770c1e03cc34f883110761ff434e88130f4a044429980c30a7a031c08f811316fe4d042249255167e01bc1aa8ecd064a543c30980e8822726540b288e912660e4421983f1202629fc11e86130d160d3a063c0770a6a031c5ab816504522f2c809411181e6184434f40f381e620c403b84df00de4954061896881e701dc26f806f0b66136c062923924aa03be2f58ad081d3059459588e8818f0aec03b80c70d3e20c44b485af0185031e26684df00de0bf451840b5a8ce133443340b3835a1b9a051c6750a121fcc752406d8382542432b406b80da01ac534405b802e0c8c23a855124aa02d4051921300b61a4404c87d50f76132a04cc551064600b40638a41016a154419180a3035a00b402d8691030e027492a84750ba2484c43e80171c96095c09a80b31225016e92a80c7002e0c2c04c870700b5026643e84750146174405a85510646061c04e81f90722484c0638017000e2ed4a3780e915be0262051c0a3005a495407780c710fa005c02d830d000e2dcc1a1836723123e4c1f49186814703bc43e80170146016c1a140a381de016c2528323005a154492a80c710fa005c1868a4101461d648c08f9307ca461a077d25510fa005c23a80ef09ca12943588655080e02b44508a1c81df1ac432a8a21015a35741a188b5098a06ec0d440c7a4aa154400b847509d21a1c28f9506816b02d40889255002e03bc06383050e0e18d486040c7816a05cc1918267022a0444043808f006e098c077801726ae031c378802d0aa2290449740c7a182073405640b5816a031c01980ef84ee0a7a063c02d08ea17442a895070646031c0778a41078103be23a85d10646007c08940c7816a0adc23a90b1013a0eb44c340b5802e21f401680b50aa24954909832301d2031c04e8add0ab23c5c43a40e98aa2541c01683231481031e2a8925508ea1744909802d06460f040ba942d15ba267205ac5512a0e001c92a830d242611d42e883a90ab2065c1a4825b014502664328226812713ac295840c80bf0c8c41680ee805b00b400b8ab0805b017c016805a811f4e7c133405f8eda0ec42fa90ab0f12017c047887d0169023e27393110eda1e240b581f880bf005c003402da4aa139c00b865508ea198432e82450955005e23a925500be139c3b680170d2a131c34a802c802f005c33a811b00be1db434a84750fd1017e08d805f0aa2023c33a8695002e11d40e7811b285a07b2047c01702361a5423a865d0d72023c58680e920de12ba047c01708ea1ae408d8707011e41bc16f9021095d023e00b925508ea1ae4047811b013200cc01a86b10cba1abc34a83230bc218cc7fc8ee104c6484c25786d70f5a024a04cc4750cba19d406380e9277e02642728af10e0d03a6358865d0d2a1c1c58682df05c62dc2063c6b90cba1a5423a8369095e02648378b0c81331ac4357869516364efc0d48fbf012705ec489402d8262066a00bd2550236023c34a84750cea0264016887d002d00b6016808515c22ee43344017802e1db41d18475076603a40888093018e1a5433a803701e62f9c93d40f38126031c04786952aa6005c3b6847507660e8c0748111006e024c27380c7011e1a5433a81330336076434a8e030eca289a074c4e71cf5024e33a80e90d2a005c04784750132046c4bc8ae10126076439640e9802e139c047869508ea197435c84ab095204440cd84c68133005c273878908ea4c24390813101321ac481b817a8133005c23a86750e7e024c08d89ba802f005c08d80c7064611d404c86b9095e2f9c15b82670dae335a04cc0e9011e11d433a935d0646005c08d80991bba097c07981758cbe1742079c3230c6a274a04cc323284a03a404789790bb211d433a873f01e6223c04c827f18aa1a5417d82f30266249a04cc3230132099a079c6950262315417d40e98236017e06385f6802f045419194250d2a11d433a801700be03a493d873a81d303cc34a808f05f6005c4bc8af9064611d433a84c709460d84364405f811e005c4bc80f306461a5433a80350b5a062c25186c900be2be434a808f064605d202fc323002e023c4bc85ad006a26c200bc0f30646067c1b482c90ef61ebc3b8804d00be06ac01a837707d605cc63d8411107a))) (q (ReplayFast.packedGroup 6 0xf4c08f93b5033a319464a818f1791067626a8ca519da0eec458419b81de031c028869f1b862db427081b5149505c62f58159aada03be06380510d3e133434d867b0c7a0c44aa2904d0ad6221c27880c5070e276c2708aa302b224c416a40c78d2e03bc0cd80c701de066c34d867b1b8606740778171033506762f88c908337066c00b869f0d3619ec6e1819d09b6067c2f58b33007234520cfcb6d00722bea0cecd0900722c9a0cdc69f0d3619ec6e18697190a17ac56940ef833601dc022869f0d3619ec6e184d109b603bc5e4419b8d3e01dc26f925500dd0346267864280fb01f4068410f80fa043a00ac07d0029065e03e8bf4831701f439b418780fa21620bdc07d1cd105e603e82ac82ef01f4990417580fa0aa205cc07d2541002e0bb800b0b6603140bc8b7502ca370c33c883101720e44587817b023e05d20bdc8130b46181c22d41798a9a05e42d980c5079220c45ba8b6702ca2dbc0f386150a1e2d920bcc5b3018a0f2441887fd043d05de0bd8179023e05da0bdc1370b6603145ba85430cf247fc0b24179802e2af2005c00b130905de307876e8017077434981370b66031448388311b861a7c00587008147060c38393770bbe028a015c94b005505d61738397076d05a62f48b98828b05d40b481450dd21a147a686fd04c105d60b481450d9603242d985e916ae2b0c0f48a4303fe29bc402829d0ed2088c0048a6282d708bc4c741698d0a17a40a285b303d20bd4227816b0fa2222c4ac8a6e828b051411681748253374c09441458d9621f40a2409582d2025412641759a3e1b2ca2a84ef028905ae3558046828b2e1c06483990186041a08ac0470fd503265cf80c9022a03142fa8b9c822b17c43888c7881930454064411b84ba0e4a08ac8ff15cd03260648b69022a17c45cb411596f218342d9811503921a6c3e3883108be1ff443e811f03fd04565bc860d0c021f1c2f588d0819303240628b57172e17ac5cc867b247220c441d87a502ca181c3e385330a1e184c1468890819317c45b440c787aa02aa057c0af0482090c72e40af9c1e08fc709408388e21d12040c2b710f23ca203fc60b08c901f608d8177019225ec04088310f8601fc03e899681030454064816b015d01fe08d8177019225ec306807f01021ff434e8083072216d4322831c81071f7c04187fd022a046c0bb80c912f602bc063834d000e4cc46f884fd12ca195c0e8890a810705dc064897b00fe020c2378477135e14e428d4115823605dc064897b015e031c1a680070072270446c82cd0289032608d80af20e220549bd87ff0d3e24cc266839101924a7c0ba40c9815e046c83888150ffe24cc1c880c7069a001c9bd869f099a370c40c87e500fe020c06483690f1604520bbc11b015e031c1a6800700fe020c0b29071102a20649bd87ff0fca370c34d869f126613341c8886702ea03244d08efb09b20724168889282eb020c04080c31e2905ae6e180c913b9051600b89968237046c0a283ff139d046e0a280af02d620549bd8dc30d36274433d811a82d702bc0a2816b121605d44e88f25018e01fc0408bc282eb02bc0b8c69703c905ae04180810b4a3d4430189d10c16182447083ad1305051648280af018e0d3400380f380a20112074d05d20910326057869f099a081a063c0e9015e23ac07980c711d602bc6e1891d0f6e0322074c0c701d202ba08dc5e3121504564da8efb134103ce15d80c7126e19f434d80ae81d3178c064d2391215031e47580c7019101f6041807d0c1a4c2a064c831102624148388164818f20c406386731026020c0408051019226fc3db861302ca242c2d28604819320c401486f90fbe01fc041891d1c0208dc47e40c78d3a01fc0408b0b11c902be48a80af01d223ac063807f01022474980869d22c1031e06380c901e620a437486af0ce24dda079c6e90d0a2a9a064c0c9295603cc29281a305ad03cea5586e90ce23c4c0d082d702de0e22064c0c70dd21a1403f80830102032455390bc8193031c06486e90d5e19c40bb81790d9103263748685010601f40408aa7201d031e06380c9010601f44fb8d89064605c499240c981e601f40638081022a20a46bb8a870646536406440f3822a2a1c821924d023649f40798115249a031c03f807d2002400c7fd86cd1239046e5439040822b067454380c7023640dc3438671010601f40408d89201e27dc94293710a4600c433481150b021ba4144411580fa020c040900f019611542c981151215046e56c858108a250ea08aceaf041a4032089c32304ca098c9ca8adc818f031c63d81130a8e177a089c1130dd2031c63d809d022a430406188f911fa01fc0418efb0cda1f94a3b88f2822b17bc4824113923a0c8c59280c718f61bc486080c3013a0454089811b12e2262433788410c1a17bc4d3411b91d601fc0418e010fce1e540409300822b01fc0418081129a268c5c487932601044e03f8081267e044c4a493011369044e99f87dd00fe020c04086470a35032641186710d0e4f8c2658ae9019220d2063c179018d03a62a680e9018f031c2ef40f3a082421c94240c7810601f404086b118f603cc6bb80c71b1103ce63d8b1d0d6202740798c55047202b40658d7281e731ec95180830102373473593c912aa39c2074c0af11d6231403e8051120a17a448585a104622272063d0870399) (q (ReplayFast.packedGroup 6 0xb8c0bb8d4680fb02bc00a8d5b01ce34b40a78d571abe110c06d86730ce219d41f68509077a286c2c18413267611a437f8d470f9234dc0ca807c802b02bc03486bd0c6e19cc32586710cea194402e810d08c6063c07b819707aa0f7c1f28117077a286c20984c103063b7c73f85092676110c2c18eb5002a11a20cbc00b00d2192c32884c107da065c74b8e951cea0de402082a50436086470b85cd0001065e034867106160b8417181971d8a39f47678eb11c8a11041378195021f0864087419780d201040cd8edf1cfe3ad47248443032a09bc10c81968337010402e80690882210c1bc931b054a05ec0bb8e8b0432395a0bdc0691c82086473c417780d206540bd817704de38e207bc069021a19c47788ef31d423b5c22580f700160fb41858ec705c20b8c6ef8ebb1ca24c6c0bd40f79de6112c75080691d0e043433986710cea0f541ed8ec714361bfc99d8e511d7608641368195111203da0c7c64b0ca2063c00584f50981063e231864b0ca213040a78182802b1f241378014822f3b1476383df1a9502860348e871a7e028474140e78232118a06dc069021a036c69f40bf813a1c9a057c4cd0c9619442604065815e019469982191c15019610d8064815f01a469f8e13042e38e2054c069015e35e46b6823d1ae9019e6a58d4f1a66019c69b404d8152352c0268d328153010401f8e1e80d302a41b680690bd6002c7508e9707be350a054c0bf0152225433883070ce619d40f48e170b16048407380452a8e038c1968e90817f192c3298671017e0a0c1408e02817f02a49244069817e01a408b8671015219cc0f483fb061e162c070864b0ca64e3c1798006822f02a405f8069022e02fc3258653031e0d8c179418f81520acc9f241178ce219cc0f4830b1a86385c000858b042e0aec53940698366045c05f80a9052a01a20aac1550015060e750815587be3a5a034c6730ce219d40f4830722e217dc0008ea11c2e13d42c580e7007e085c0908ee9008a01a4a3180e2822f19cc33886510bee040627a84ba817f04049fa82810422042c27684f5099a02a433a8117008a18cc05f867305c60bac25c8e171d5a3a4475486cd01c502fe23185550cea02fa08bc0a90ce619c42c583fb06da385a085c6730ce217da080c28101520844106801f00624f9432986750216045c72192d080570cac69a400b8056002c5b740c58656155c35a92070f06078c3ca864102020c5a051c6ab0e0d002e2f4800a8057055409c81830056055433f80c5001617bc22b8b6d06461bc40b286070336063c15b81b30376028c3b0419b801617bc22b82ff031f0efc945402b967a0594015815514d203f45a8402b8b8e060c191802b14d2055400586710dea08dc0b28b3d16d207dc3cc88df24220ee449a8b648307002c2f780c516da29a40928abc82e31dec46f40c5818a0556005871116e903160aa80c50a66002c55e8b3d02e207bc857417194d2002c5a885ef16da0efc09c867f0d664f6442f946110aa08544058a2482ab002c2f78b6d0b420cc4534828f027318540b240c5801617bc5b68a6913721fec408800b0bde2db452a816480172dcc06281390b66002c4ca40c5818a2db40aa8b7316da020c05540c596e619ac4ca80c726f603140828826818b030c5b980390b6605c443f86d3018905c60618b73002e2652062c0c516e62bec6278ada80172db400581b500dd057e443804482ab03cc055411b932a030c24c40458106055408d804481d31354074415582aa0c8ca188095867a0c8c04a41558cd6046c06180c71062206c07988f6812b07d44168a510572025208dc083018e20c408d833d0d1a15bc028832328620df208dc3110cd60c548a585bb119e206a05bc311071a3b949104083800e0036006812f01050036041856501060034a118ae681071bbc19d80b7036e020c08d40b78376020c37780b70366055434686e50aaa016c05fc0c3053601da05bc083277606dc0d98339064202dc28085f3071a408c02d8998816f06dc05f80b682ab016c07c40b78b963ca2041c0130b5e06cc4df833706421bbc47185531332057a02fd58d0a2500661ff812f00be170c02880830032001a041c3ff0dd60eb42f785f100a203fc1028b7302ca2e0c76a8b91173a1824041409f969a07dc53c405f875a017c02880b680bf17bc09783070bc6017c9fc838b13220a5c31b405f801a17c42f785e300a20554000809f02e2230c19180ab04ce1bac3198af300bd05c60008bb503ee2f645f2845d048d05562f885ef0646060c520412f825e0ffa09ac28b227a18ba097d25f15cd03fe43e8054812715fc42b908080ab41f40288045000e17bc48b868d08ea014402280550bde024c07f92550a3d03fe2528a92812711d4a9c8051008a41f4183800701261a3435784750ce6178c44c85f100aa1bac275806f026a12e407f86e5025e35ea09ac5592492064c4ac8a8e81ff12e40d2813480ab11d434686af0ce6073c59180550cb21742049c6af0dd6274c1da8051008a20b40aa80ff01262bfc0c2843880ab0154357948a82b3031c418866b103503be3c488e281d3136c5c440c781d206ec06340e981de031c37b869f099a1a6c33b869702b205c42a5838704f210042ce83470ad20e3431282090c6e380c07483f70ca60604105417182e2066c0778dc302b2031c028869f099a) (ReplayFast.packedGroup 6 0x1cbc0b281490bd24a0484b810880cf00546cf8a8280cb29bc01b8145173e05940328ac31486029a032c165006e17d402d800b170e030c1e6405994de00dc0a28b9f00b203f40b2405982d200da02bc4dd001501362fa8037809a2e745cf804510fa03fc4438036809b01345ab8c4f173901365ce804d00b2020402680570b422e740068b9f0cf20bb4100933880af01945ce804d0576031c41888130ffa00345cf86791732047c5c381b300ae079c5bc80ed02c901965ce804d00b30aec06388310ffa290c474404d973a00342af8b96807f1234005403d8732002a01dc55508f500de5618039172d00d62f78b96802b077c4a9401384f632fc7a98cc8801f01a435e8637002a004c03e85eb001d004e00980350ca619c401b80f101b500de03480131cf200d4720826d1a8e035c0bd807d07aa19cc33a834d05561dfc9a589211cca01ec01e8e1b026e09f46d940138ca61b1401a807d002a01a4361864b0d7a194401b882d0aea413412780930c5200fc01d8375071a10dc02682fb0202004c25c8078809b005403486710616203c0de403b806e00542ba803f00fa00ec01a83d500d2194c33880f122e20c1c0868ea11cea37dc0008e971d3610fc137818d021d00de03e86c500d219cc33a803709da0fbc02c8037006a01940dd8653006a19c40788962806f01f401d864f0c9600d42f5801500d21b0c33986530d8a193435e804d05f6069c25c813100ce0fbc87683af074218dc01b84550e5211b409a93a103b501e601a86730ce219d40f488e30b16019403784d31c55019e00a84b9034e01a435e8637007601f400a86c30c9a11545658728809b1b14034864b0d7a19c432880e306ea0c2c0ab80418296131a01fc3f1002a01a435e863708aa184c01a86730d8a19c433a8045277a24bc821806504be2abc559858b135100ee01d803f08da005429284510346021c03e864b0d7a0fbc27687ed04a649cc81b403f802a00ec292845100d21b0c33986c5007e099c047892f12ea102438c843a807f005401d85250c96194401f8823098d00fe00a803b00fa19c433a84ed0fda0114566867500fa13b4061803b07e200542aa815b0a4a0f543f686cb019214643f087ff0ce201142f58bb50ce64b6c5d7403b802a00d403e83d50aaa01a435e8067007600fc032804d0c6e043430980790e3a1f3c050823b008202a419980af1c4101060208069002a068c35e8637051611541c6403f808201a435e87970c6d00ee02086c30ce619d405f80690d7a01f431b861300ce00d403283d5002a155401d8e7f1c923884136803f198e08ec057403b80d2019c086816d006a019403e83d501520ccc01d803f1ad902a601a806500fa0f540348e831c9a38946c3826d007e090c6634067808200d4112807d0bd6005403486c30ce61af433a8067072218dc3098455043a01140548065017f24bc9c084370e4d02a6339867115661d34557406780fa19c401a85eb1aa60f5400a86c30cea352c054806500ce358c22a821d0866355c0228415152102a66a780691a7e19cc9c081e91a4608ec0698ebd083e059c6ab404180d219cc36280e70c26010405481e902da098a054c0150aaa01a43628d3304be02ba020c0410d8a01f42f5801501ce003c309855500d202fc12f80a9015e384a054c0f7015203d207bc03d007600fc6b681731b4102a603e83d515ea05b405440f5806a019403e83d51c8238d41378e0b007e08f466340bf8d8a01a4339867500b3016449781e9017e4e82020c05d00fa00d42f5801501ce003c30983d500d2010408683ef01ea03dc7248e451ca23904726844104de10540bc81910972372207bc03500fa0f5400a85550ce6192c3298671043209b457a892104761c6c0f4878105560d3453c80af000e0a4c1fd40f580fa0fbc01a85eb002a039c00783d500d23a1c73f8e7d1cf239747418e39088209cc20a8179032212e46e74041807a010401d8db702e63602073c0690d7a18da071c6730ce21d6201ac07d07aa00542aa80690ce61b1435e86750c6e17ac2e68613236e0be49fc825f003e00d40578d331c52384c71093db1c1e385c02e844104d60b8c16f8dc51c3606444b381792636104c1e288431c3d02be33986710cea162c02280ae81b70c1c74840af9e6e038a050c07d07aa01a40508e7d15ea3912050c069021a01f41ea80a115ea39340b18e5080fb01f400580af07c20fa476b40af80fa002c6ab83dd1a9d01f603e8d4f001602bc6a583d71aad02be08586730cea01f406d80af0a2e01a435e80650bba18da06dc5c70ce619d40348d3f002a1af4029846d0c6e355c1e18d5308aa18942ee80db087e24bc69b8d33031606241c640af8cea19cc1de841300fa145c69180691a7e1b1469982670efa09b41358d3710ba34ea03ec00b00fa039c00586730cea0ef408b407d801601f405780e787ca436a057c117001501f603e8edb015e19d476b922502a902be2ca801480fb002c00a83df1de2165433a867300160f7c7788413002a01a43388509097204dc7438de100fa3b9c1c2846d2752362c07a8e2880fb002c1ef80691d0e1af431b81370ce619d4361892907e2111c21b810b0bba01f47288189030d01f600a84550c4a025c0664015802a350c00a80e71a5a02bc6ad8d4f00c6355c6af844301b619c40a7807d1a96210c98d830b05c2)))) (q (q (ReplayFast.packedGroup 6 0xcc05e4007801a0ffc00981bb000d004e026800d0072031c41d87a51762457c01c8b5a800f001c03c8067001a00dc0248039189e2d6a003c067001a00e4009807700521e2404e80250aa61e6c21d8103000e0e4406388310fa63e44034402980ee004c00682ed000e031c41791f1005220c401c866b008a312409f8c1e808b031c41880390cd6206c62788f0805300e4022401380ce00340098029001a019c0098037018e20c4191866b009e00d42a380bb12ea00b4061881b00f602744bb93a128760ac494a84030b2e044a03dc0391039013e06388390fea00e402784d100b601a66168c4f19cd013e98b804980722ec201bc0c7105e47c401c86f9056e035c01480350f6a2ec2009c0070132004c02480f88027001c04c80c303ba00e40278831105e1ff48f888ab00c21be40528013006e0962033c067018601a447b815880d323dc08d40678072019c03480ef000d019e33580c726f601dc03386d3006a23dc6fa4067818e20c403b882f23e2003403387890016136c01c800d16b600e461e8bb080cf00e43358b031036011629e94350222307a006c00d02be01da006c04510fa003403380970b3601ec04180450f12031c41d87a50d2e0d4419288d2812f011403d8083067a1bac063883110264dec34780390cd637d440d8035134a11dc09581b101fa42c406683a50a2a025c4f7890907e2167c0568b290bfa184c12540ad8106031c41888131876059203dc083018e20c401c866b1606206c29e8b7c80cf0154022403980ce016c01c4067932a00e403d869700ce314c05a40678186019c0829537008a1cd203dc06705da077449680c680cf2654063883110261ff401c816511d2181c2d1825080730594033803500720aec063860726f619ac03d81bb0071019e033803881370fc4047c529006900e60568039013602c440987fd011e059449983911ca60fc40fd40ad815a02c604d87fd0b6619ac0228551016250a405c8b0311ea206a05cc085229610ec01c83911266236a058c5b3132a02c404d88f7017103fe04b89ee81730c5401c8045023e1ff405c839124e607d207ec55101a6049c0c2843a817324cc59740b1932a031c9bd809b0b6619ac58180b11246250401a831100ed02c62d98b03008a047c04d87fd16fe46e455f839106d200e204dc831018e2652047c0b10cd6023c08f80b9189e2aec5a9809b16b902e63358b85159e2edc04dd23928ea4dec04d408f816202e45a98b850656023c53540b98172313c5aa85d70736002c89c85eb16b902e65c9839b0a7e0b3a058c60f015b2aec6278ace81370e441cb89410016271401a408f9b8620ec3d294bf157d01260d98049036a265492a80450c3a2d6c4ca804506a21e849bd804f0fe20eaa024c1b3036a495402280c30cd6031c418883b26f61e94056804909a22d54413835106aa1d4c14a80391246181c04792550135023e5aa8045011d026e04d8ca0815b06d403b4049a4aa06cc056804500922ec40da9255018e20e43fa80c3053615540584049818e20e43fa9255036a030c14d8555009202c698b89250069012692a81b5008a00e45679255036a030c14d8555025a1a5434b8049133611f427a94c2809349540da80c3008a031c41882cd006a05640248607199102b65aa8045187a2e4a047cc4f1629002607380b1099a011c2678b550bde2e2c073808f018607a41ea8a0d0c1e0a7415a87630f3e00541468008811f1c3c26784891715018e27b83d510fa2b64395406180c60c8415b825f26b6099c1e3823b05961c1c3cc806104da4d34358834d06be05b405684111ae640dc9758cfd087a02e2031c1b30e0e0c841a6812f06be0524056836d00c6002c04786d712d9023e1b68321015a1ae4358808f04c6421c770838e80c71ee403186b104760b2c13792eb01fa35cc81b843d07fa05d207ec6b90d621e2404e8875210e143207bc6f9010d03c637c80f081eb11c429d81ae81e30c8c06440ed959e29ec5a78b63090a2eda074c0e901da03c411e910507c2441a078d15707c22bba076c0e907ce0f6c577823d221503a607680e9047a3e041ec8f7e81db3d7c11e8f7c81d33d841ec8f6681cf13bc1168d1e81c709a44f687f9156a25f41ec822a801f003ca8e40db801e075a06bc00f046d034e00782d28193003c1c440bf801e1bea05ac00f0e5d02be007820a8153003c69840a7801e3dea052c00f2421028e00793768143003cac74093801e42d2043c00f0d9101f6007866880f737d403b4021803e00842d84079932a01a2026c04d000d01a60268b5b168e01a403c832724aa434c79d407980f2221c034407997622d1c03c807b21a6424a03dd25500d101e65a3832d009a1a5c034800b036a0c341a1806f09c215b2034c04d001601a45ad8079036a03a203cc0450c3a45d40274069808a2ec45a3804d16b6002c4ed909280cf003c1a5404fa4fe0d12026c2bb168e00345d88dc310621a740268ac7014a0592026c6f9001a0aec5d88b47056e0fcc31b4037801e0c8437c82b70f6a0e2401ac035006e17bc5cb804d0016013c1cb8037008e13a420985ef077a019c22e957880cf01dc05a803680cb176c005404f96f200dc02380a3057d00d65ab8037009e00d202cc0290186133c24a404f801e016401b8145173e0d345a18a6f00ca1ab42fa804f001601cc19580671586) (q (ReplayFast.packedGroup 6 0x2004944863d0b69027e19581bb009d02560148094812f00a40034095803e154c01d80690182153400480070cda14cc42087dd0aa2012401c888100ed024e03b8ed3009101e603c91a4811300c4057403582b600d2042c0551eb5020e80f9167048643ea03cd1af0a224312039c013017501c602d80ba80db004c01b804f00722adc402400b87ba002a033c3db0015018e1ef800a80bf0f84005405980e2002a02ac0730015014e26b800a808b142c94240358a5a00d2020c531006900ee2a3803480631ac401a402f8ab2017a014c0090abd0086004834680370cac00f85350f0618fc06240138042059406380bd0026007c1ff90ab105620041ff800700b601242f5893b0015004e00d86b1002600d2010c061009e0ffc85580070072007c0108035005201dc19580b51d8605940178539050e01a4112863310e900be195881b10824a2c4db8853267e190436a8511166900a6010803500c2013c1ff90ab0072007c19581e2804305943588061009e0ffc85580070072007c195801b103621044db928b10a64cfc1f88020803708ec05a801b0185008636a86410aaa032c18c40138a6e004a00fc1650c161824303803700d20eb4003401d80120ffa00dc05b006d006600480aa8027016c0244009802600242f788f70031002600985ef064650c404a80088033002405880770032004c2fa85ef00361bac357801d014a21f45c58425001601bc5bb806d1719007600985ef003a29cc00986eb003217bc00e8b8b0a06154401085f500162b1c0378e770f421d1ca858142803b0074336802100320cf400985f500160d3405886eb003e2b04281806f094e2afc92487ef0c6e49cc07f81650c2626b200fc021053a25cc0b2401d8cda008400c80130bea002c00d86eb14da294c53a850300de13742538a6b003a00d429a8709007634d200ec6af0026536423b80fd0db20e440b283f123724ca40fd4019802617d4005801d099e1bac05885ef0d5e00640528323164a00d42388487018603443a28b7c803b02c403b4019802617d400580b1004217bc24380c300ee0344337801f253a2b1a009c01b016202f4004801901e6001c2d08013090e030c05b800900320072009c029001200640798007003600bc3078013008900be00c800901e602ec00d80bd001203cc05880070052168451b8013018500a6004801901e602b40348009003203cc00d80bd0162001c2d080bb00cd006643e80490dd61abc0528019000e006c05e813b00d10086010804f00120cf444d807b016500862f78021064650c4014811d001100a6010887d0d5e1bac05285f5001600a450c8323019200d45aa8471003602c40048b5d16a6022402c40298bde2d6a010c5ef00120cf417a8021005e04840f482350b362d6c9a087fb100a20443bc8abb02ca08a446681b921c2092414a82df011a0b942e78028805f002417a85ef16b6002417a85ef0b361bac85b8613004204849a087fb1022053455d402180362d7200fc0330bde29ca004c8a7005e1a143758009022a007c2598afd05b5007e01786850012045400f85f500161aac2ed401f805e17d403c86850bde006c35780a914360f0c00f82c70042024a004c02f0d0a1bac27b841d008200bc2fa8685003613dc094800b114e17bc37582db00c62a9c23f846f03d2155402a844f00f202c404183c300a600240188c0b1e020fa40f4862b0186302c78083e100521c3c2678a610b19020e23780e3042603a40184079914e00bc34284e908ea29f43f54055914e03ac0174009801227b2018ca5714be296c3d58a5c805f006c375802f19c20a9c747402f805e006c05e809f000200c4183402f80d2006c37582f900f200bc00c85f100161bac02a868d154e006c05e8049072a027c05c91130b86435203cc01b017a00bc00c805503ba1e3410785f100161bac3468aa7016201dc04f80b908ba4452017c01b017a001c855860d00f202ec030802f006601343c3804e80f3001c306801b017a1684058806780ee14f451b402f81621bac35790c1018500a68729005047e43ba00dc6eb0036188431b401b8bd61884375911b105a006c2f185e92156001c01480b1012e10d40058295064a05ac1ce832f015a02ec915839700cd006e00580290162006c017808b280e00d42f485e300f205940418007078211748e440298dd61abc0528435019e021431086eb00520d6437e911b03e1033e3108890816f02ec51b40858c421bac31b8085086a263c14180df0af902c60738051000e41340b2800b0b660c446808887006a184c05b80b1054601a205bcd010c521a344168255016d032e0ad892a810311740054067a42a019a030c16501023ca4030835f0df20adc309812f000e0c7c38380870146408c3cd8225019d01860ae86f9056e0184065913d1c1a0c7c04380a31e2e408a030c31f24be0adc37c80f100c202cc05180db0516408a066c5eb0179001e0038bae813f001c04f40c7800e035205ec007176902ee003858a8173001c5e640b1800e28ea056c007128d027600383668133001c8d44097800e51ba041c007130101ee003891680f3001c4e34069800e2e0a033c0071849013e0038b60809b001c5a64049800e2e42022c007162500e60038bbc806f001c5664033800e29e2018c3210053154c069401d800e03cc49e40138f1217da006c031003a) (ReplayFast.packedGroup 6 0x175402681f3000201bc02a8223052a0034005402180120074001805102ca015c00f8061007a24cc40187d90ff6201c2d1802d006a016403890c7009a0004011806f0c660082016c00300c21334012c58f006200da011c001000601bc033805100ae0184006801f007a01540298323117a3ebc0438517077a10c4363402180aa014c7e54017901a1c5a009c5a1051d003e01a81391756003c0098105002d00660338636802f19b400b832d1a6a001e365853300b60524003401782720162009c139001e29d402c8139159201d43a8879e801f04e401a8b48800301b4000400d80920002002c04b0003002401980350002004c034806480030004006801d00ce0014009802100d2000c28383bd0a2e451c38384131eb6003c03f80a300f201cc10682331e123e0c4ac8f9304ea1df2007c0130006007403483bd0a2e0092002c01300d2001402a8013004201ba002c013004201a4002806b00dd00160098069000a018c00740058026001425c80012136008c009802100d20b24007806501b200b482780190e15001600e8043234600042268fbf2342008c02e8013004201a4001800f00ca005c06c803f06de451c1de808b007600140208413010e406c017816f22ca0244861827113a9010e0098021002e114c03f862e802f00047df91a1002600840348003001e01941b783bd008212d409980168083000482780d90592426c00c8d3901c9005e00b80450aa6023a01dc42d02a5005e00b8040806f00ec0034001806a0002014c0252b3622841c289e48003004c0348001003a00a2000c55308261c1c0048067003a001c0f4805b001e0be4000803700fa010a01bc0090c6600da000c00100b61c1c4ac807d22c643dc136877d0146405a01bc05b006d010e8c180631f2500de000894f008601da013c0371ba2013a005c027001627b2013c6a70ff2017c0134081801229ea015c02b01d901fe015855880fb00ac4b1407b80562f6a03cc02b2b15001e2ef800680ef00ac2bb407380564922038c02b178901b6180800680d313cc00340678de2001a030c02b16a9016e015834280b300ac5ae40578056299a028c02b16b5013e0158b62809b00ac59d404b80560c12024c6ab000d011e0158aba807f1a94003402f805603840174039800e04942f78b46806f00ac1959142801f001c2fa800e804313dc003400f800e506c00394170042001c0018ea30d4a003c0528688801f001c007816121f617bc06e402d8a0e0dbc00386a10b7e0282007c007001e064c0be802d02fe3a8c3528086801f001c00f800311ce003c48791ac801f001c0158199026e239c2ac958d071a407c29091670006030c3438f9b003e01ac02c80551d4612d401083910d4a00741de8413014a024400780a70e461c7c87d8083229a1d543b581c526b223540f0400b80161fe2015c007008e1aac01540358bd2001a019c8e7000d00ae003802b0e0e0afa014c003005100ae00385ef0006007c014c3bd00c9007e2fa80068027505c003c003001200d400980c3000e3cb400f8039009201dc42387e50056013417e8093005211c42ab84b701ea0e4409180688053004c1908028805700d403b80490026018401b8009007210840b24029806200ec07b40078012004c03080070abe07a2003c01300c200cc01f80c3006e012c0148007024a0334015404b80260184025403f8026002402880731c3202fa01ac1bb002500ae024801f1daa00fa009c04f00560024009803700723cb400f80c310361e7c033402b8092013c02b8f2d0012007c01c8013006e0cac01a80690056016c00d4067950600ca02dc54b00a2001c0c0915f086e1e7c1f88165102607ea015c009005600e201ac0090072014429f80350aaa02a202bc04f009200241c88f2d003e00e4009832b006e015c29f8cd10065015e04b8069012a10ec0468009002600dc01c832b006652fca8d881e8097007405d401b8a6e0224061401980c6284c827401780f22aac03191a1218614448cd400380b600640f492550036005c185801b0096018400c806f000602ec03d404b802e006c1868019001202741a1807121ed00b684f91ad027a3e6a00cc00300360062001c5f10006005c5584003803602f400d802d000e1684004801702ca013401b8039018e000a00dc4e9002e1a1c08a847514f9005e00b85ef002e006c00c4021a3263e6c033919c803717c400bc5510036005c563804b02ca08a4274804716b629cc73b879f102600242f48bb100fe2eaa00dc01b0b46059200dc04b0d2a17d49c384e9002e008492a801b0722040c23a807700de015c263811911ee16d40a088028043012c274869511ce00842fa81468043012c274801b270e05443798047070e05f401093250ad24082025c04b002e01f43b683910012059400380bb1bde01b4019407d8096495400b830f00de02ec0f4807b810a00ca025c321002e02ec0f4877b01ed006e90980772a0e002400380990c1e11d425783912a3e484c07d885b002e0204858804b01360e4485580070d2a01ec01c8515009e006c8af80310f3e01f43fe859f0b69026e37c80bb03d205c2040c009000e183c855803900d214f4040882b10961f142aa85570136109a04cd507002e00da01ac013006e00e429f801f10824cfc028809f000e15340b2809908524bc418d83f1006902a6003801f1056))) (q (ReplayFast.packedGroup 3 0x14000806f00aa00340078ac1171a00444dc400f806a0034005801f000a00040378055007a00540078ac8802b22cc008c98d00290036001801f006a003c5c6800d16120c8c00d400d800600345c6400f8cfe04e4003cdd9001500160048005001e009c003400f800616cc007800b003e00d4008906710a621543fe880b0e2e2e3401e81ea8023000c5a0800d807a041a002c0030b66003c01a800501860034005801120ce005c564400d957200e45a44005836a0012005c01f00160074028400b806a01640058009009d002e00185a100ae018401e8021008e183c03d85bd100a1da43fd88070b6607a433f8139218e) (q (ReplayFast.packedGroup 2 0x1c5d84001800616cc0048035003e00145c98bb7007a1684006800f000201bc02980110fae20040fe85b9170a07740144011800600240128b92801f00140048b4f006a2edc00580271222004c14a861300310036001801f001200145c9803d006a002c567802b002a000402a806e800b000c00f80350016) (ReplayFast.packedGroup 1 0x16000c000803514ea19fc09c8dd880070204000c0030002007401a8baa800700740008009176219fc09c80010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40875 : (runProg 6 (evenMask 217) (s40875,get4 s40875 0) p40875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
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
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h68 h78 h80 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s40875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,Z6929,(R u1 Z3 1)⟩,⟨Z942,(R (R Z4788 u26 26) u90 90),Z942,Z942⟩,⟨Z1898,Z5498,Z1898,Z1898⟩,⟨(R Z2743 u61 61),Z6272,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4012,Z7211,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5095 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5689 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),(R Z6508 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,(R (R Z4286 u26 26) u90 90),(R Z7530 u28 28),Z436⟩,⟨Z1430,Z5261,Z1430,Z1430⟩,⟨Z2283,Z5831,Z2283,Z2283⟩,⟨Z3319,(R Z6717 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4548,(R Z7733 u28 28),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2451,Z6070,Z2451,Z2451⟩,⟨Z3550,(R Z6825 u68 68),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3824,(R Z6997 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4837,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1934,Z5603,Z1934,Z1934⟩,⟨(R u120 Z2856 120),(R Z6374 u99 99),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4130 u84 84),(R Z7253 u28 28),(R u7 Z302 7)⟩,⟨Z1196,(R Z5170 u84 84),Z1196,Z1196⟩,⟨Z2173,(R Z5713 u117 117),Z2173,Z2173⟩,⟨(R u116 Z3105 116),(R (R Z6550 u28 28) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4318,(R Z7589 u28 28),(R Z515 u43 43)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5293,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2332,Z5942,Z2332,Z2332⟩,⟨Z3373,(R Z6740 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),Z4587,(R (R Z7751 u28 28) u99 99),(R u71 Z745 71)⟩,⟨Z1739,(R (R Z5397 u26 26) u90 90),Z1739,Z1739⟩,⟨(R u57 Z2509 57),Z6114,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R (R Z6847 u28 28) u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R Z7100 u99 99),(R u1 Z39 1)⟩,⟨Z1082,Z4883,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5633,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6414,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4182 u84 84),(R Z7353 u28 28),(R u71 Z327 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5198 u26 26) u90 90),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5743 u117 117),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4422,Z7627,(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1600 u93 93),(R (R Z5317 u26 26) u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2377 126),(R Z5988 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z6763 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z811,(R Z4659 u117 117),(R Z7790 u104 104),Z811⟩,⟨Z1761,Z5432,Z1761,Z1761⟩,⟨(R u116 Z2590 116),Z6168,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,(R Z6871 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R (R Z7153 u99 99) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5071 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2045,(R Z5659 u117 117),Z2045,Z2045⟩,⟨(R u121 Z2960 121),(R Z6454 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4251,(R Z7502 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,Z5239,Z1373,Z1373⟩,⟨Z2262,Z5773,Z2262,Z2262⟩,⟨Z3258,(R Z6644 u99 99),Z3258,Z3258⟩⟩,⟨⟨(R Z621 u14 14),Z4494,(R Z7678 u104 104),(R Z621 u14 14)⟩,⟨Z1639,(R (R Z5350 u26 26) u90 90),Z1639,Z1639⟩,⟨(R Z2427 u43 43),(R Z6020 u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,(R (R Z6799 u68 68) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z887,Z4730,(R Z7845 u104 104),Z887⟩,⟨Z1827,Z5458,Z1827,Z1827⟩,⟨(R Z2665 u99 99),(R Z6214 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,(R Z6894 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R Z6961 u28 28),(R u1 Z7 1)⟩,⟨Z961,(R (R Z4793 u26 26) u90 90),Z961,Z961⟩,⟨Z1919,Z5508,Z1919,Z1919⟩,⟨(R u62 Z2780 62),Z6292,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4026,(R Z7222 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5126 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z5694 u117 117),Z2140,Z2140⟩,⟨(R u121 Z3048 121),(R Z6516 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4294 u26 26) u90 90),(R (R Z7547 u99 99) u104 104),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1443 u90 90),Z5267,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2294,Z5842,Z2294,Z2294⟩,⟨Z3331,(R (R Z6721 u28 28) u68 68),Z3331,Z3331⟩⟩,⟨⟨Z705,Z4559,(R Z7737 u28 28),Z705⟩,⟨(R u65 Z1695 65),(R (R Z5375 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z6080,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,(R (R Z6832 u68 68) u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3837,(R Z7018 u99 99),(R u65 Z27 65)⟩,⟨(R u29 Z1032 29),Z4843,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1949,Z5609,Z1949,Z1949⟩,⟨(R u120 Z2860 120),(R Z6382 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4146 u84 84),(R Z7265 u99 99),(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R (R Z5174 u84 84) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,Z5726,Z2183,Z2183⟩,⟨Z3116,(R Z6558 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z522,Z4330,(R Z7593 u28 28),Z522⟩,⟨(R u29 Z1556 29),(R Z5299 u117 117),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2342,(R Z5958 u68 68),Z2342,Z2342⟩,⟨Z3382,(R Z6744 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4628,(R Z7756 u28 28),(R u71 Z751 71)⟩,⟨Z1746,(R (R Z5402 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6122,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z6853 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R Z7123 u104 104),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),Z4889,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1993 7),(R Z5639 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6422 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R Z7359 u28 28),(R u71 Z331 71)⟩,⟨Z1341,(R (R Z5203 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z5749 u117 117),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6612 u104 104),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z576,Z4439,(R Z7643 u28 28),Z576⟩,⟨Z1604,(R (R Z5322 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u126 Z2386 126),(R Z5996 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,(R (R Z6769 u28 28) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z840 65),Z4670,(R Z7803 u104 104),(R u65 Z840 65)⟩,⟨Z1771,Z5438,Z1771,Z1771⟩,⟨Z2626,Z6182,Z2626,Z2626⟩,⟨Z3689,(R Z6878 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z153,Z3971,(R Z7158 u104 104),Z153⟩,⟨Z1129,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1129,Z1129⟩,⟨(R Z2054 u56 56),Z5665,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2964 121),(R Z6468 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4262 u26 26) u90 90),Z7508,(R u1 Z398 1)⟩,⟨Z1379,(R Z5243 u117 117),Z1379,Z1379⟩,⟨(R u107 Z2271 107),Z5782,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3291 126),(R Z6656 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4506,(R Z7693 u28 28),(R Z651 u93 93)⟩,⟨(R u80 Z1644 80),(R (R Z5355 u26 26) u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u107 Z2432 107),Z6032,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3515,(R Z6807 u68 68),Z3515,Z3515⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4768 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,Z5466,Z1836,Z1836⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6230,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3754,Z6898,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z6978,(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R Z4798 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u117 117),Z5591,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2792 62),Z6356,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z269 u14 14),Z4046,Z7234,(R Z269 u14 14)⟩,⟨(R u71 Z1175 71),(R Z5146 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z5701,Z2149,Z2149⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6534 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7568 u28 28),(R u78 Z473 78)⟩,⟨(R u29 Z1459 29),(R Z5273 u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2310,(R Z5849 u117 117),Z2310,Z2310⟩,⟨Z3341,(R Z6727 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),Z4568,(R Z7742 u28 28),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5380 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2480 u16 16) u64 64),Z6090,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3594,(R Z6838 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,Z7042,(R u65 Z31 65)⟩,⟨(R Z1070 u93 93),Z4849,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,Z5615,Z1968,Z1968⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6398,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4158 u84 84),(R Z7274 u99 99),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5186 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,Z5731,Z2188,Z2188⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6570,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4342,(R Z7598 u99 99),(R u107 Z535 107)⟩,⟨(R u29 Z1566 29),Z5305,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2347,(R Z5968 u68 68),Z2347,Z2347⟩,⟨Z3388,(R Z6751 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4636 u117 117),(R (R Z7762 u28 28) u104 104),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1752,(R (R Z5407 u26 26) u90 90),Z1752,Z1752⟩,⟨(R Z2556 u117 117),(R Z6132 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z6860 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R (R Z7132 u28 28) u104 104),(R u65 Z67 65)⟩,⟨Z1105,Z4903,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5646,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),(R Z6430 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4216,(R (R Z7378 u99 99) u104 104),(R u7 Z335 7)⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2254,Z5763,Z2254,Z2254⟩,⟨(R (R Z3233 u61 61) u64 64),Z6626,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z584 80),Z4462,(R Z7649 u28 28),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5340 u26 26) u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6004 u68 68) u99 99),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3447,(R Z6776 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),Z4691,Z7814,(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5444,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2633,Z6192,Z2633,Z2633⟩,⟨Z3707,Z6885,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3988 u26 26) u90 90),Z7179,Z159⟩,⟨(R u7 Z1139 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6484,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4270 u26 26) u90 90),Z7516,(R u65 Z418 65)⟩,⟨Z1388,Z5248,Z1388,Z1388⟩,⟨(R u107 Z2275 107),Z5817,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6674 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4523,Z7701,(R u80 (R u78 Z682 78) 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2437,Z6050,Z2437,Z2437⟩,⟨Z3524,(R (R Z6813 u68 68) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4777,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5472,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6244,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3759,Z6906,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3808,(R Z6993 u28 28),(R u65 Z19 65)⟩,⟨Z976,Z4828,Z976,Z976⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨Z2842,(R Z6364 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z290 78),(R Z4124 u84 84),(R Z7248 u28 28),(R u78 Z290 78)⟩,⟨Z1184,(R (R Z5153 u84 84) u117 117),Z1184,Z1184⟩,⟨Z2162,Z5709,Z2162,Z2162⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6544 u28 28) u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4309 u26 26) u90 90),(R Z7581 u99 99),Z493⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5287,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2319 u61 61),(R Z5859 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3355,(R Z6735 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4576 u117 117),(R Z7747 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1726,(R (R Z5392 u26 26) u90 90),Z1726,Z1726⟩,⟨(R u80 Z2493 80),Z6102,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3611,(R (R Z6842 u28 28) u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z35,Z3863,(R Z7061 u99 99),Z35⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4864 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1975 u118 118),Z5627,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2933 57),Z6406,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R Z7310 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R (R Z5193 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2222 107),Z5737,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z548,Z4350,(R (R Z7613 u99 99) u104 104),Z548⟩,⟨Z1588,Z5312,Z1588,Z1588⟩,⟨(R u62 Z2356 62),(R Z5980 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,(R (R Z6757 u68 68) u99 99),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4650,(R Z7769 u99 99),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1757,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1757,Z1757⟩,⟨(R Z2584 u52 52),(R Z6144 u99 99),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3651,(R (R Z6865 u68 68) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R Z7138 u99 99),(R u65 Z71 65)⟩,⟨Z1114,(R Z5065 u84 84),Z1114,Z1114⟩,⟨Z2031,Z5653,Z2031,Z2031⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4239 u117 117),Z7492,(R u7 Z341 7)⟩,⟨Z1368,(R Z5218 u117 117),Z1368,Z1368⟩,⟨Z2258,Z5768,Z2258,Z2258⟩,⟨Z3254,(R (R Z6636 u99 99) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R Z596 u68 68),Z4474,Z7661,(R Z596 u68 68)⟩,⟨Z1634,(R (R Z5345 u26 26) u90 90),Z1634,Z1634⟩,⟨Z2409,(R (R Z6012 u68 68) u104 104),Z2409,Z2409⟩,⟨Z3500,(R Z6795 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),Z4707,(R (R Z7826 u99 99) u104 104),(R u65 Z856 65)⟩,⟨Z1820,Z5452,Z1820,Z1820⟩,⟨(R u116 Z2643 116),Z6202,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,Z6890,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z164,Z4002,Z7203,Z164⟩,⟨(R u7 Z1146 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z5685,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6498,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4275 u26 26) u90 90),(R (R Z7524 u28 28) u99 99),(R u65 Z427 65)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨Z2279,Z5822,Z2279,Z2279⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6706,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4536,(R Z7714 u99 99),(R u78 Z687 78)⟩,⟨(R u1 Z1663 1),(R (R Z5365 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z6058,Z2441,Z2441⟩,⟨Z3534,(R Z6818 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z932,Z4783,Z932,Z932⟩,⟨Z1893,Z5489,Z1893,Z1893⟩,⟨Z2723,(R Z6256 u28 28),Z2723,Z2723⟩,⟨Z3764,Z6920,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,Z6931,(R u1 Z4 1)⟩,⟨Z943,(R (R Z4789 u26 26) u90 90),Z943,Z943⟩,⟨Z1899,Z5501,Z1899,Z1899⟩,⟨(R Z2744 u61 61),(R Z6276 u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4018,Z7216,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5101 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z6510,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R (R Z4288 u26 26) u90 90),Z7535,Z440⟩,⟨Z1439,Z5262,Z1439,Z1439⟩,⟨Z2284,Z5837,Z2284,Z2284⟩,⟨Z3322,(R Z6718 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4551,(R (R Z7734 u28 28) u99 99),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u1 Z1675 1),(R (R Z5371 u26 26) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,(R Z6074 u99 99),Z2454,Z2454⟩,⟨Z3551,(R (R Z6829 u28 28) u68 68),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3825,(R Z7000 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4838,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1937,(R Z5604 u117 117),Z1937,Z1937⟩,⟨(R u120 Z2857 120),(R Z6376 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),(R Z7256 u28 28),(R u7 Z304 7)⟩,⟨Z1199,(R Z5171 u84 84),Z1199,Z1199⟩,⟨Z2175,Z5715,Z2175,Z2175⟩,⟨(R u116 Z3106 116),(R (R Z6552 u28 28) u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z517 u43 43),Z4322,(R (R Z7590 u28 28) u99 99),(R Z517 u43 43)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5294 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2334,(R Z5954 u68 68),Z2334,Z2334⟩,⟨Z3375,(R (R Z6741 u68 68) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R (R Z7753 u28 28) u99 99),(R u71 Z746 71)⟩,⟨Z1740,(R (R Z5398 u26 26) u90 90),Z1740,Z1740⟩,⟨(R u57 Z2512 57),Z6116,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3618,(R Z6848 u68 68),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R Z7102 u104 104),(R u1 Z40 1)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5634 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z6416,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4184 u84 84),(R (R Z7355 u28 28) u99 99),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5200 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z5745,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3205 126),Z6600,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4424,(R Z7633 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1601 u93 93),(R (R Z5319 u26 26) u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2380 126),(R (R Z5990 u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3428,(R Z6765 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z4660 u117 117),(R (R Z7798 u99 99) u104 104),(R u1 Z814 1)⟩,⟨Z1762,Z5433,Z1762,Z1762⟩,⟨(R u116 Z2602 116),Z6172,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3672,(R (R Z6874 u68 68) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R Z7154 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R Z5072 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2048,Z5661,Z2048,Z2048⟩,⟨(R u121 Z2961 121),(R Z6456 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R (R Z4254 u26 26) u90 90),Z7503,Z387⟩,⟨Z1375,Z5240,Z1375,Z1375⟩,⟨(R Z2264 u43 43),(R Z5775 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3259,(R Z6650 u99 99),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z626 78),(R Z4498 u117 117),(R Z7688 u28 28),(R u78 Z626 78)⟩,⟨(R u80 Z1640 80),(R (R Z5351 u26 26) u90 90),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u107 Z2428 107),(R Z6026 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R Z6800 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z897,(R (R (R Z4752 u26 26) u84 84) u90 90),Z7850,Z897⟩,⟨Z1829,(R Z5460 u117 117),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6216 u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3738,Z6895,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R Z6964 u99 99),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R (R Z4794 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z5587,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z6350,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4030,Z7223,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5130 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2141,Z5696,Z2141,Z2141⟩,⟨(R u121 Z3055 121),Z6522,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4295 u26 26) u90 90),(R Z7548 u99 99),(R Z462 u14 14)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5269,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨Z3333,(R Z6723 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),Z4560,(R Z7738 u28 28),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5376 u26 26) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6082 u104 104),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3589,(R Z6833 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,Z7026,(R u65 Z28 65)⟩,⟨(R u29 Z1038 29),(R Z4845 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1950,Z5610,Z1950,Z1950⟩,⟨Z2868,Z6386,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),(R Z4148 u84 84),(R Z7267 u104 104),(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R Z5176 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2185,Z5727,Z2185,Z2185⟩,⟨(R u116 Z3117 116),(R Z6560 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u107 Z523 107),Z4332,(R Z7594 u28 28),(R u107 Z523 107)⟩,⟨(R u29 Z1557 29),Z5301,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2344,(R Z5960 u68 68),Z2344,Z2344⟩,⟨Z3384,(R Z6745 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4630,(R Z7758 u28 28),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1749,(R (R Z5403 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R (R Z6856 u68 68) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,Z7124,(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),Z4893,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1995 7),Z5642,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6424 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4206,(R Z7361 u28 28),(R u71 Z332 71)⟩,⟨Z1352,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1352,Z1352⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5752,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3211,Z6614,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z578 80),Z4442,(R Z7646 u28 28),(R u80 Z578 80)⟩,⟨(R Z1605 u93 93),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2388 126),(R Z5998 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R Z6771 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),Z4674,(R Z7808 u104 104),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),(R Z5439 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2629,Z6184,Z2629,Z2629⟩,⟨Z3690,(R Z6880 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z155,(R Z3978 u84 84),(R Z7163 u104 104),Z155⟩,⟨(R u7 Z1132 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),Z5666,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6472,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4263 u26 26) u90 90),(R Z7512 u28 28),(R u1 Z401 1)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨(R u107 Z2272 107),(R Z5784 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6664,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4508,(R Z7694 u28 28),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u80 Z1646 80),(R (R Z5356 u26 26) u90 90),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u107 Z2433 107),Z6040,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3517,(R (R Z6808 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z913 u84 84),Z4771,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1844 u52 52),Z5467,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6232,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3756,Z6900,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,(R Z6987 u104 104),(R u1 Z16 1)⟩,⟨Z969,Z4800,Z969,Z969⟩,⟨Z1924,Z5593,Z1924,Z1924⟩,⟨Z2825,Z6358,Z2825,Z2825⟩⟩,⟨⟨Z270,Z4047,(R Z7241 u99 99),Z270⟩,⟨Z1177,(R Z5147 u84 84),Z1177,Z1177⟩,⟨Z2151,(R Z5703 u117 117),Z2151,Z2151⟩,⟨(R u121 Z3059 121),(R Z6536 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4306 u26 26) u90 90),Z7570,(R u78 Z479 78)⟩,⟨(R u29 Z1461 29),Z5275,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2313,Z5852,Z2313,Z2313⟩,⟨Z3351,(R Z6730 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),Z4570,(R (R Z7743 u28 28) u104 104),(R u7 Z723 7)⟩,⟨Z1718,(R (R Z5381 u26 26) u90 90),Z1718,Z1718⟩,⟨Z2481,Z6092,Z2481,Z2481⟩,⟨Z3595,(R (R Z6839 u28 28) u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R Z7043 u28 28),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),Z4861,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5616,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6400,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),(R Z7283 u104 104),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R (R Z5188 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2216 107),Z5732,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3191 62),Z6572,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4344,(R Z7605 u99 99),(R u107 Z538 107)⟩,⟨Z1578,Z5306,Z1578,Z1578⟩,⟨Z2348,(R Z5974 u68 68),Z2348,Z2348⟩,⟨Z3390,(R Z6753 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4646,(R Z7763 u28 28),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1753,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1753,Z1753⟩,⟨Z2560,Z6134,Z2560,Z2560⟩,⟨Z3645,(R Z6862 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R Z7133 u28 28),(R u65 Z68 65)⟩,⟨Z1107,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1107,Z1107⟩,⟨(R u71 Z2019 71),(R Z5648 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),(R Z6432 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R Z7379 u99 99),(R u7 Z337 7)⟩,⟨Z1361,Z5210,Z1361,Z1361⟩,⟨Z2255,(R Z5764 u117 117),Z2255,Z2255⟩,⟨(R (R Z3234 u61 61) u64 64),Z6628,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z585 80),Z4464,(R Z7651 u28 28),(R u80 Z585 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5341 u26 26) u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6006 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3489,(R Z6778 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z4694 u117 117),(R (R Z7818 u99 99) u104 104),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5446,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2634 u52 52),(R Z6194 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z6887,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,Z3990,(R Z7181 u99 99),Z161⟩,⟨(R u7 Z1141 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z5671,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6492,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4271 u26 26) u90 90),(R Z7517 u104 104),(R u65 Z421 65)⟩,⟨Z1389,Z5250,Z1389,Z1389⟩,⟨(R u107 Z2276 107),Z5818,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3302 126),(R Z6678 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4524,(R Z7705 u99 99),(R u78 Z683 78)⟩,⟨(R u80 Z1652 80),(R (R Z5361 u26 26) u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u107 Z2438 107),Z6052,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3525,(R Z6814 u68 68),Z3525,Z3525⟩⟩,⟨⟨Z917,Z4778,Z917,Z917⟩,⟨Z1879,Z5486,Z1879,Z1879⟩,⟨(R u116 Z2706 116),Z6248,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3760,(R Z6910 u99 99),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R (R Z6994 u28 28) u99 99),(R u65 Z20 65)⟩,⟨Z982,Z4831,Z982,Z982⟩,⟨Z1929,Z5600,Z1929,Z1929⟩,⟨(R Z2848 u56 56),Z6366,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7250 u28 28) u99 99),(R u78 Z291 78)⟩,⟨Z1187,(R Z5155 u84 84),Z1187,Z1187⟩,⟨Z2164,Z5710,Z2164,Z2164⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6546 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z496,(R (R Z4310 u26 26) u90 90),(R Z7583 u104 104),Z496⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5288 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R Z2320 u61 61),Z5862,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3357,(R Z6737 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4582,(R (R Z7748 u28 28) u99 99),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1729,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1729,Z1729⟩,⟨(R u80 Z2499 80),Z6104,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3613,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R Z7088 u99 99),(R u1 Z36 1)⟩,⟨Z1076,Z4866,Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u118 118),Z5630,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2937 57),Z6408,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R Z7322 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R (R Z5195 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2225 107),(R Z5739 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3199 126),(R Z6582 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z550,(R Z4356 u117 117),(R Z7614 u99 99),Z550⟩,⟨Z1589,(R (R Z5314 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u62 Z2360 62),(R Z5982 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R (R Z6759 u68 68) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4652,Z7772,(R u80 (R u78 Z800 78) 80)⟩,⟨Z1758,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1758,Z1758⟩,⟨Z2585,Z6148,Z2585,Z2585⟩,⟨Z3654,(R (R Z6866 u68 68) u99 99),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7145 u99 99),Z88⟩,⟨Z1116,(R Z5066 u84 84),Z1116,Z1116⟩,⟨Z2035,Z5655,Z2035,Z2035⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4240 u117 117),(R Z7494 u99 99),(R u7 Z344 7)⟩,⟨Z1369,Z5235,Z1369,Z1369⟩,⟨Z2259,Z5769,Z2259,Z2259⟩,⟨Z3255,(R Z6638 u99 99),Z3255,Z3255⟩⟩,⟨⟨Z599,Z4476,Z7663,Z599⟩,⟨(R u80 Z1635 80),(R (R Z5346 u26 26) u90 90),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2411,(R Z6014 u68 68),Z2411,Z2411⟩,⟨Z3501,(R (R Z6796 u28 28) u68 68),Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z4716 u117 117),(R Z7827 u99 99),Z859⟩,⟨Z1822,Z5453,Z1822,Z1822⟩,⟨(R u116 Z2644 116),(R Z6206 u99 99),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3729,(R Z6891 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z166,Z4004,Z7204,Z166⟩,⟨(R u7 Z1148 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5686,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6500,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4282 u26 26) u90 90),(R (R Z7526 u28 28) u104 104),(R u65 Z428 65)⟩,⟨Z1393,Z5257,Z1393,Z1393⟩,⟨Z2280,Z5826,Z2280,Z2280⟩,⟨(R u126 Z3306 126),Z6708,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4539 u117 117),(R Z7715 u99 99),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5366 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2443,Z6060,Z2443,Z2443⟩,⟨Z3545,(R (R Z6819 u28 28) u68 68),Z3545,Z3545⟩⟩,⟨⟨Z935,(R (R Z4784 u26 26) u90 90),Z935,Z935⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨Z2735,Z6260,Z2735,Z2735⟩,⟨Z3775,Z6923,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R Z6952 u99 99),(R u1 Z5 1)⟩,⟨Z954,(R (R Z4791 u26 26) u90 90),Z954,Z954⟩,⟨Z1902,Z5502,Z1902,Z1902⟩,⟨(R Z2745 u61 61),Z6280,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4022,(R Z7217 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5117 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z6512,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z444,(R (R Z4291 u26 26) u90 90),(R Z7539 u99 99),Z444⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5264 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2285,(R Z5839 u117 117),Z2285,Z2285⟩,⟨Z3326,(R Z6719 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z695 78),Z4552,(R Z7735 u28 28),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R (R Z5372 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,(R Z6076 u99 99),Z2455,Z2455⟩,⟨Z3572,(R Z6830 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7016 u99 99),(R u65 Z25 65)⟩,⟨Z1023,Z4839,Z1023,Z1023⟩,⟨Z1939,Z5606,Z1939,Z1939⟩,⟨(R u120 Z2858 120),Z6378,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R Z7258 u99 99),(R u7 Z308 7)⟩,⟨Z1203,(R Z5172 u84 84),Z1203,Z1203⟩,⟨Z2177,Z5716,Z2177,Z2177⟩,⟨(R u116 Z3114 116),(R Z6554 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z518 u43 43),Z4324,(R Z7591 u28 28),(R Z518 u43 43)⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨Z2336,(R Z5956 u68 68),Z2336,Z2336⟩,⟨Z3378,(R Z6742 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R (R Z7754 u28 28) u104 104),(R u71 Z748 71)⟩,⟨Z1743,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z6118,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R Z6849 u68 68) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,Z7103,(R u1 Z41 1)⟩,⟨Z1089,(R Z4885 u117 117),Z1089,Z1089⟩,⟨(R u7 Z1987 7),Z5636,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z6418,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4191 u26 26) u90 90),(R (R Z7357 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5201 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2238 107),Z5746,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3206 126),(R Z6602 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4430,Z7637,(R u80 Z573 80)⟩,⟨(R Z1602 u93 93),(R (R Z5320 u26 26) u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2382 126),(R (R Z5992 u28 28) u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3430,(R Z6766 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z4666,(R Z7799 u99 99),(R u1 Z817 1)⟩,⟨Z1763,Z5435,Z1763,Z1763⟩,⟨(R Z2611 u118 118),Z6178,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,(R (R Z6875 u68 68) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R Z7155 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,Z5662,Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6460,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4255 u26 26) u90 90),(R Z7505 u99 99),(R u1 Z389 1)⟩,⟨Z1376,Z5241,Z1376,Z1376⟩,⟨(R u107 Z2269 107),Z5777,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3260,(R Z6652 u99 99),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z629 78),(R Z4499 u117 117),(R (R Z7690 u28 28) u99 99),(R u78 Z629 78)⟩,⟨(R u80 Z1642 80),(R (R Z5352 u26 26) u90 90),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2429,(R Z6028 u68 68),Z2429,Z2429⟩,⟨Z3510,(R (R Z6801 u68 68) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z909,(R Z4755 u84 84),Z909,Z909⟩,⟨Z1831,Z5462,Z1831,Z1831⟩,⟨(R u116 Z2694 116),Z6218,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,(R Z6896 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,Z6965,(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4795 u26 26) u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),Z5588,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),Z6352,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z247,(R Z4034 u117 117),Z7227,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5698 u117 117),Z2145,Z2145⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6524,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4296 u26 26) u90 90),(R Z7557 u104 104),(R (R Z466 u14 14) u26 26)⟩,⟨(R Z1445 u84 84),Z5270,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2297,Z5846,Z2297,Z2297⟩,⟨Z3337,(R (R Z6724 u68 68) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),Z4562,(R Z7740 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5377 u26 26) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6084 u104 104),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3591,(R (R Z6834 u68 68) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7039,(R u65 Z29 65)⟩,⟨(R u29 Z1041 29),Z4847,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1955,Z5611,Z1955,Z1955⟩,⟨Z2869,Z6390,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R Z7272 u99 99),(R u7 Z316 7)⟩,⟨(R Z1208 u56 56),(R Z5177 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2186,(R Z5728 u117 117),Z2186,Z2186⟩,⟨Z3120,(R Z6566 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u107 Z529 107),Z4338,(R Z7596 u28 28),(R u107 Z529 107)⟩,⟨Z1560,Z5302,Z1560,Z1560⟩,⟨Z2345,(R Z5962 u68 68),Z2345,Z2345⟩,⟨Z3385,(R Z6747 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4632,(R (R Z7759 u28 28) u104 104),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1750,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R (R Z6858 u68 68) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7128 u28 28),(R u1 Z45 1)⟩,⟨Z1103,Z4897,Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z5643 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),Z6426,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4208,Z7367,(R u71 Z333 71)⟩,⟨Z1355,(R (R Z5206 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨Z3231,Z6616,Z3231,Z3231⟩⟩,⟨⟨(R u80 Z579 80),Z4443,(R (R Z7647 u28 28) u104 104),(R u80 Z579 80)⟩,⟨Z1606,(R (R Z5325 u26 26) u90 90),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6000 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3443,(R (R Z6772 u68 68) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),Z4676,(R Z7809 u104 104),(R u65 Z845 65)⟩,⟨Z1788,Z5441,Z1788,Z1788⟩,⟨Z2631,Z6188,Z2631,Z2631⟩,⟨Z3691,(R Z6882 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z156,Z3982,(R Z7164 u104 104),Z156⟩,⟨(R u7 Z1135 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u56 56),Z5667,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6476 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4266 u26 26) u90 90),Z7513,(R u1 Z402 1)⟩,⟨Z1385,Z5246,Z1385,Z1385⟩,⟨(R u107 Z2273 107),(R Z5785 u117 117),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3293 126),Z6670,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4510,(R Z7696 u28 28),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1649 80),(R (R Z5357 u26 26) u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u107 Z2434 107),Z6046,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,(R Z6810 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4772,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 Z1858 116),Z5468,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2700 116),Z6238,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3757,Z6903,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z6988,(R u1 Z17 1)⟩,⟨Z971,Z4812,Z971,Z971⟩,⟨Z1925,Z5596,Z1925,Z1925⟩,⟨Z2836,Z6360,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z287 78),(R Z4121 u84 84),(R Z7243 u104 104),(R u78 Z287 78)⟩,⟨Z1182,(R Z5151 u84 84),Z1182,Z1182⟩,⟨Z2157,(R Z5704 u117 117),Z2157,Z2157⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6538 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4307 u26 26) u90 90),(R Z7573 u104 104),(R u78 Z484 78)⟩,⟨(R u29 Z1464 29),Z5276,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2316 u61 61),Z5856,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3352,(R Z6731 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4572,(R Z7744 u28 28),(R u7 Z725 7)⟩,⟨Z1723,(R (R Z5390 u26 26) u90 90),Z1723,Z1723⟩,⟨(R u80 Z2487 80),Z6098,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3596,(R (R Z6840 u28 28) u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R Z7046 u99 99),(R u65 Z33 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4862,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1972 u104 104),Z5625,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6402,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),Z7308,(R u71 Z320 71)⟩,⟨Z1222,(R (R Z5189 u84 84) u117 117),Z1222,Z1222⟩,⟨(R u107 Z2219 107),(R Z5734 u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6574 u99 99),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z540,Z4346,Z7608,Z540⟩,⟨Z1585,(R Z5308 u117 117),Z1585,Z1585⟩,⟨(R u62 Z2351 62),(R Z5976 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,(R (R Z6754 u28 28) u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4647,(R Z7765 u28 28),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1755,(R (R Z5410 u26 26) u90 90),Z1755,Z1755⟩,⟨(R Z2581 u52 52),Z6136,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3647,(R (R Z6863 u68 68) u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R Z7134 u28 28),(R u65 Z69 65)⟩,⟨Z1108,(R Z5060 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5649 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2954 121),Z6434,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4234,Z7489,(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),Z5211,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,Z5766,Z2256,Z2256⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6632 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z588,Z4466,Z7656,Z588⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5342 u26 26) u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6008 u68 68),Z2401,Z2401⟩,⟨Z3491,(R Z6793 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z853 65),Z4702,(R Z7819 u99 99),(R u65 Z853 65)⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨(R Z2635 u52 52),(R Z6196 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z6888,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z162,Z3992,Z7185,Z162⟩,⟨(R u7 Z1143 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5681,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4272 u26 26) u90 90),Z7518,(R u65 Z422 65)⟩,⟨Z1390,Z5251,Z1390,Z1390⟩,⟨(R u107 Z2277 107),(R Z5819 u117 117),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3303 126),(R Z6680 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4526,Z7708,(R u78 Z684 78)⟩,⟨Z1654,(R (R Z5362 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u107 Z2439 107),Z6054,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3528,(R Z6815 u68 68),Z3528,Z3528⟩⟩,⟨⟨Z922,Z4779,Z922,Z922⟩,⟨Z1885,Z5487,Z1885,Z1885⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6252,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3762,(R Z6912 u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3821,(R Z6995 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4832,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1930,Z5601,Z1930,Z1930⟩,⟨(R Z2849 u56 56),Z6368,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7251 u28 28),(R u78 Z293 78)⟩,⟨Z1193,(R Z5156 u84 84),Z1193,Z1193⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6548 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4311 u26 26) u90 90),Z7584,Z499⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5290,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2323,(R Z5871 u117 117),Z2323,Z2323⟩,⟨Z3359,(R (R Z6738 u28 28) u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4584,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1734,(R (R Z5395 u26 26) u90 90),Z1734,Z1734⟩,⟨(R Z2501 u104 104),Z6106,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3614,(R (R Z6844 u28 28) u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R Z7090 u104 104),(R u1 Z37 1)⟩,⟨Z1077,Z4867,Z1077,Z1077⟩,⟨Z1977,Z5631,Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z6410 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),Z7337,(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R (R Z5196 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),Z5741,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3200 126),(R Z6584 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z555,Z4364,(R Z7615 u99 99),Z555⟩,⟨Z1597,(R (R Z5315 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u62 Z2362 62),(R Z5984 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R Z6760 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z801 80),Z4654,(R Z7778 u99 99),(R u80 Z801 80)⟩,⟨Z1759,(R (R Z5417 u26 26) u90 90),Z1759,Z1759⟩,⟨(R Z2586 u52 52),(R Z6149 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3656,(R (R Z6868 u68 68) u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R Z7147 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5067 u84 84),Z1119,Z1119⟩,⟨Z2041,Z5656,Z2041,Z2041⟩,⟨(R u121 Z2958 121),Z6450,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4246,(R Z7496 u104 104),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨Z2260,(R Z5770 u117 117),Z2260,Z2260⟩,⟨Z3256,(R Z6640 u99 99),Z3256,Z3256⟩⟩,⟨⟨(R u29 Z615 29),Z4486,(R Z7669 u99 99),(R u29 Z615 29)⟩,⟨Z1637,(R (R Z5347 u26 26) u90 90),Z1637,Z1637⟩,⟨Z2417,(R Z6016 u68 68),Z2417,Z2417⟩,⟨Z3503,(R Z6797 u68 68),Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z4719 u117 117),Z7837,Z864⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R u116 Z2646 116),(R Z6208 u99 99),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3733,Z6892,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,(R Z7208 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5089 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5687,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z6502,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4283 u26 26) u90 90),(R Z7527 u28 28),(R u65 Z430 65)⟩,⟨Z1426,Z5258,Z1426,Z1426⟩,⟨Z2281,(R Z5828 u117 117),Z2281,Z2281⟩,⟨Z3317,(R Z6713 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4540 u117 117),(R Z7723 u104 104),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u1 Z1669 1),(R (R Z5367 u26 26) u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u107 Z2444 107),(R Z6062 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3546,(R Z6821 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z938,(R (R Z4786 u26 26) u90 90),Z938,Z938⟩,⟨Z1895,Z5493,Z1895,Z1895⟩,⟨(R Z2740 u61 61),Z6264,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3776,(R Z6925 u99 99),Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,Z6955,(R u1 Z6 1)⟩,⟨Z958,(R (R Z4792 u26 26) u90 90),Z958,Z958⟩,⟨Z1908,(R Z5505 u117 117),Z1908,Z1908⟩,⟨(R u62 Z2777 62),Z6284,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4024,(R Z7220 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5120 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6514 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z455,(R (R Z4292 u26 26) u90 90),Z7542,Z455⟩,⟨(R (R Z1442 u84 84) u90 90),Z5266,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2287,Z5841,Z2287,Z2287⟩,⟨Z3328,(R Z6720 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z703 78),Z4558,(R (R Z7736 u28 28) u104 104),(R u78 Z703 78)⟩,⟨(R u65 Z1694 65),(R (R Z5374 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6078,Z2459,Z2459⟩,⟨Z3574,(R Z6831 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R (R Z7017 u99 99) u104 104),(R u65 Z26 65)⟩,⟨Z1027,Z4842,Z1027,Z1027⟩,⟨Z1945,Z5607,Z1945,Z1945⟩,⟨(R u120 Z2859 120),Z6380,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4144 u84 84),Z7262,(R u7 Z309 7)⟩,⟨(R Z1205 u56 56),(R Z5173 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z5725,Z2180,Z2180⟩,⟨(R u116 Z3115 116),(R Z6556 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z519 u43 43),Z4328,(R (R Z7592 u28 28) u104 104),(R Z519 u43 43)⟩,⟨(R u29 Z1554 29),Z5297,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2339,(R Z5957 u68 68),Z2339,Z2339⟩,⟨Z3380,(R (R Z6743 u68 68) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),Z4627,(R Z7755 u28 28),(R u71 Z749 71)⟩,⟨Z1744,(R (R Z5401 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u57 Z2522 57),Z6120,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z6852 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R Z7121 u99 99),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),Z4887,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1990 7),Z5637,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z6420,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4192 u26 26) u90 90),(R Z7358 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5202 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5748 u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u126 Z3209 126),(R Z6610 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z575,Z4432,Z7639,Z575⟩,⟨(R Z1603 u93 93),(R (R Z5321 u26 26) u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5994 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3434,(R Z6768 u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),Z4668,(R Z7800 u99 99),(R u1 Z823 1)⟩,⟨Z1764,Z5437,Z1764,Z1764⟩,⟨Z2613,Z6180,Z2613,Z2613⟩,⟨Z3677,(R (R Z6877 u68 68) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R Z7157 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),Z5664,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6464,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4256 u26 26) u90 90),Z7506,(R u1 Z392 1)⟩,⟨Z1378,Z5242,Z1378,Z1378⟩,⟨(R u107 Z2270 107),Z5778,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,(R Z6654 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z632 78),(R Z4500 u117 117),(R (R Z7692 u28 28) u104 104),(R u78 Z632 78)⟩,⟨Z1643,(R (R Z5353 u26 26) u90 90),Z1643,Z1643⟩,⟨Z2430,Z6030,Z2430,Z2430⟩,⟨Z3512,(R Z6802 u68 68),Z3512,Z3512⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4760 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1833,Z5463,Z1833,Z1833⟩,⟨(R u116 Z2695 116),Z6224,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3741,Z6897,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,Z6976,(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R Z4797 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1922 u117 117),Z5590,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2790 62),Z6354,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z268 u14 14),Z4042,(R Z7231 u99 99),(R Z268 u14 14)⟩,⟨(R u71 Z1174 71),(R Z5136 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,Z5700,Z2147,Z2147⟩,⟨(R u121 Z3057 121),Z6532,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7561,(R u78 Z467 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5271,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2304,(R Z5848 u117 117),Z2304,Z2304⟩,⟨Z3339,(R (R Z6726 u68 68) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),Z4564,(R (R Z7741 u28 28) u99 99),(R u7 Z720 7)⟩,⟨(R Z1706 u99 99),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6086,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3593,(R Z6835 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7040,(R u65 Z30 65)⟩,⟨Z1046,Z4848,Z1046,Z1046⟩,⟨Z1957,(R Z5613 u117 117),Z1957,Z1957⟩,⟨(R Z2877 u117 117),Z6392,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4151 u84 84),(R (R Z7273 u99 99) u104 104),(R u7 Z317 7)⟩,⟨Z1210,(R Z5181 u84 84),Z1210,Z1210⟩,⟨Z2187,Z5730,Z2187,Z2187⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4340,Z7597,(R u107 Z532 107)⟩,⟨(R u29 Z1564 29),(R Z5303 u117 117),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2346,(R Z5964 u68 68),Z2346,Z2346⟩,⟨Z3386,(R Z6750 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4635 u117 117),(R (R Z7760 u28 28) u104 104),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1751,(R (R Z5406 u26 26) u90 90),Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R Z6130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z6859 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R (R Z7130 u28 28) u99 99),(R u65 Z66 65)⟩,⟨Z1104,(R Z4900 u117 117),Z1104,Z1104⟩,⟨(R u7 Z1997 7),Z5645,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4212,(R Z7370 u99 99),Z334⟩,⟨Z1358,(R (R Z5207 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2253,Z5762,Z2253,Z2253⟩,⟨(R (R Z3232 u61 61) u64 64),Z6618,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z582,Z4444,(R Z7648 u28 28),Z582⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5326 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R (R Z6002 u68 68) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R Z6775 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R Z4679 u117 117),Z7812,(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),Z5443,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,Z6190,Z2632,Z2632⟩,⟨Z3696,Z6884,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3986 u26 26) u90 90),(R Z7166 u104 104),Z158⟩,⟨(R u7 Z1137 7),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5668 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6478,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4267 u26 26) u90 90),(R Z7515 u99 99),(R u65 Z415 65)⟩,⟨Z1386,Z5247,Z1386,Z1386⟩,⟨(R u107 Z2274 107),Z5788,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3294 126),Z6672,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4516,(R Z7698 u99 99),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1650,(R (R Z5358 u26 26) u90 90),Z1650,Z1650⟩,⟨Z2435,Z6048,Z2435,Z2435⟩,⟨Z3521,(R (R Z6811 u68 68) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R Z915 u90 90),Z4774,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5471,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6240,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3758,Z6905,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z6992 u28 28),(R u1 Z18 1)⟩,⟨Z973,Z4826,Z973,Z973⟩,⟨Z1927,Z5597,Z1927,Z1927⟩,⟨Z2837,(R Z6362 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z288 78),(R Z4123 u84 84),Z7244,(R u78 Z288 78)⟩,⟨Z1183,(R Z5152 u84 84),Z1183,Z1183⟩,⟨Z2159,Z5707,Z2159,Z2159⟩,⟨Z3071,(R (R Z6542 u28 28) u99 99),Z3071,Z3071⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4308 u26 26) u90 90),(R Z7578 u28 28),(R Z490 u90 90)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5285,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R Z2318 u61 61),(R Z5858 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3353,(R Z6734 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4575 u117 117),(R Z7745 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1724,(R (R Z5391 u26 26) u90 90),Z1724,Z1724⟩,⟨(R u80 Z2490 80),Z6100,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3609,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R Z7048 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4863,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5626,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6404,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),Z7309,(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R Z5192 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2221 107),Z5736,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3195 126),(R Z6576 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z546,Z4347,(R Z7612 u99 99),Z546⟩,⟨Z1586,(R Z5309 u117 117),Z1586,Z1586⟩,⟨(R u62 Z2354 62),(R Z5978 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,(R Z6756 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4648,(R Z7767 u28 28),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1756,(R (R Z5411 u26 26) u90 90),Z1756,Z1756⟩,⟨(R Z2582 u52 52),Z6138,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3649,(R (R (R Z6864 u68 68) u99 99) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R Z7136 u28 28),(R u65 Z70 65)⟩,⟨Z1113,(R Z5063 u84 84),Z1113,Z1113⟩,⟨(R (R Z2024 u99 99) u104 104),Z5652,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2955 121),Z6438,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4236,(R Z7491 u28 28),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2257,Z5767,Z2257,Z2257⟩,⟨Z3247,(R (R Z6634 u99 99) u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u80 Z591 80),Z4472,(R Z7660 u99 99),(R u80 Z591 80)⟩,⟨Z1633,(R (R Z5344 u26 26) u90 90),Z1633,Z1633⟩,⟨Z2404,(R (R Z6010 u68 68) u104 104),Z2404,Z2404⟩,⟨Z3498,(R Z6794 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),Z4706,(R (R Z7823 u99 99) u104 104),(R u65 Z854 65)⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6200,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3712,Z6889,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z163,Z3998,Z7202,Z163⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5683 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z6496 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4274 u26 26) u90 90),(R Z7522 u28 28),(R u65 Z424 65)⟩,⟨Z1391,(R Z5254 u117 117),Z1391,Z1391⟩,⟨(R u107 Z2278 107),Z5821,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6688 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4528,(R (R Z7713 u99 99) u104 104),(R u78 Z686 78)⟩,⟨Z1659,(R (R Z5363 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u107 Z2440 107),Z6056,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3531,(R Z6817 u68 68),Z3531,Z3531⟩⟩,⟨⟨Z926,Z4782,Z926,Z926⟩,⟨Z1888,Z5488,Z1888,Z1888⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6254 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3763,Z6918,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z6996 u28 28) u104 104),(R u65 Z22 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4834 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1931,Z5602,Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6370,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z296,(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7252 u28 28) u104 104),Z296⟩,⟨Z1194,(R (R Z5168 u84 84) u117 117),Z1194,Z1194⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6549 u28 28) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4312 u26 26) u90 90),(R Z7588 u28 28),Z514⟩,⟨(R u126 Z1541 126),Z5292,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2330,Z5890,Z2330,Z2330⟩,⟨Z3372,(R Z6739 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),Z4586,(R (R Z7750 u28 28) u99 99),(R u71 Z742 71)⟩,⟨Z1735,(R (R Z5396 u26 26) u90 90),Z1735,Z1735⟩,⟨Z2507,Z6108,Z2507,Z2507⟩,⟨Z3615,(R (R Z6845 u28 28) u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R Z7097 u28 28),(R u1 Z38 1)⟩,⟨Z1079,(R Z4879 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z5632,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z6412 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4174 u84 84) u117 117),(R Z7343 u28 28),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5197 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2234 107),Z5742,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3202 126),Z6586,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z561,Z4366,(R Z7623 u104 104),Z561⟩,⟨Z1598,(R (R Z5316 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u62 Z2365 62),(R Z5986 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3425,(R Z6761 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z809 80),(R Z4658 u117 117),(R Z7787 u104 104),(R u80 Z809 80)⟩,⟨Z1760,Z5431,Z1760,Z1760⟩,⟨(R u116 Z2589 116),(R Z6152 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z6870 u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3903 u84 84),(R Z7152 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5069 u84 84) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2043,Z5657,Z2043,Z2043⟩,⟨(R u121 Z2959 121),Z6452,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4248,Z7497,(R u71 Z363 71)⟩,⟨Z1372,Z5237,Z1372,Z1372⟩,⟨Z2261,Z5772,Z2261,Z2261⟩,⟨Z3257,(R Z6642 u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u29 Z618 29),Z4488,Z7674,(R u29 Z618 29)⟩,⟨(R u80 Z1638 80),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2423 u43 43),(R Z6018 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z6798 u68 68),Z3505,Z3505⟩⟩,⟨⟨Z877,(R Z4720 u117 117),(R Z7843 u104 104),Z877⟩,⟨Z1825,Z5457,Z1825,Z1825⟩,⟨(R u116 Z2648 116),Z6212,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,Z6893,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R Z7210 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5094 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5688,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),(R Z6506 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4284 u26 26) u90 90),(R Z7528 u28 28),(R u65 Z431 65)⟩,⟨Z1427,Z5260,Z1427,Z1427⟩,⟨Z2282,Z5830,Z2282,Z2282⟩,⟨Z3318,(R Z6715 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4546,Z7727,(R u80 (R u78 Z691 78) 80)⟩,⟨(R u1 Z1672 1),(R (R Z5368 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2446 107),Z6068,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3547,(R (R Z6822 u68 68) u99 99),Z3547,Z3547⟩⟩,⟨⟨Z940,(R (R Z4787 u26 26) u90 90),Z940,Z940⟩,⟨Z1897,Z5494,Z1897,Z1897⟩,⟨(R Z2741 u61 61),(R Z6268 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3778,Z6926,Z3778,Z3778⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40875 ok40875)
