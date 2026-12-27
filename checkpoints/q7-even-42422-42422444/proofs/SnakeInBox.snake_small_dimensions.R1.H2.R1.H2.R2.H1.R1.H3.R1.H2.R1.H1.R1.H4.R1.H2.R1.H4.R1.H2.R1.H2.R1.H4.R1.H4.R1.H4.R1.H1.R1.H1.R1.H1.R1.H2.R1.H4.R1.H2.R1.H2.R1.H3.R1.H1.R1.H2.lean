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
private def s29298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144026463994478603) (lf 155653) (lf 155653)) (node (lf 11068532859376786292772) (lf 7379562420672666271798) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 134700241387542) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105595) (lf 1071961172301447230) (lf 2105595) (lf 2105595))) (node (node (lf 253969) (lf 8412634115505134338072) (lf 253969) (lf 253969)) (node (lf 101717107859607) (lf 8486511185782886891584) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765561280206010400794) (lf 134701583564842) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277077)) (node (node (lf 1253401) (lf 109962706092076) (lf 1253401) (lf 1253401)) (node (lf 17248559289) (lf 9150621000632472748108) (lf 17248559289) (lf 17248559289)) (node (lf 15504007363) (lf 972859988789870600) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 1008911880251703440) (lf 112162400469046) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 99740291233317385788735498) (lf 138002265882632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 7010528450110397169700) (lf 1958065) (lf 1958065)) (lf 3539325))) (node (node (node (lf 1597587) (lf 1144034161448697946) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 9371846809433940754486) (lf 4228259887) (lf 4228259887)) (node (lf 14967054547) (lf 1130514567479771162) (lf 14967054547) (lf 14967054547)) (lf 1720444884026638398)) (node (node (lf 1187857) (lf 864785690750451752) (lf 1187857) (lf 1187857)) (node (lf 1116998273120780440) (lf 918844282260521032) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853197) (lf 1130522265537675312) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 1269787) (lf 7379562415175108132908) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 9371972926716181774420) (lf 55530505183301) (lf 55530505183301)) (node (lf 1612353545167495266) (lf 972881979022753800) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539291)) (node (node (lf 55528088969251) (lf 12885770304) (lf 55528088969251) (lf 55528088969251)) (node (lf 59928551710733) (lf 1130500272888872972) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007219) (lf 828759099599880230) (lf 2007219) (lf 2007219)) (lf 11543085067))) (node (node (node (lf 11074183301) (lf 8412490000317058220056) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (lf 17248821441)) (node (node (lf 10134659219) (lf 15301640232) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 1008916274808094792) (lf 4362592287) (lf 4362592287)) (node (lf 15101321435) (lf 138004682702958) (lf 15101321435) (lf 15101321435)) (lf 3244337)) (node (node (lf 1810581) (lf 7822338316140471222316) (lf 1810581) (lf 1810581)) (node (lf 117111747289221) (lf 9150621011627589025888) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876169) (lf 8781623033578455236620) (lf 1876169) (lf 1876169)) (lf 3359079)) (node (node (lf 88859811084653856798556166) (lf 126457528238156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 1130488178797658132) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 999900283755282474) (lf 2007269) (lf 2007269)) (lf 15033171975))) (node (node (node (lf 614411) (lf 7084369463003828371480) (lf 614411) (lf 614411)) (node (lf 11879686289) (lf 8412634137495366893632) (lf 11879686289) (lf 11879686289)) (node (lf 16711884953) (lf 1130514568285077542) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 117108257235077) (lf 1026932871938015272) (lf 117108257235077) (lf 117108257235077)) (node (lf 9371810785588483047582) (lf 954875278302806092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690051161) (lf 138002265931850) (lf 53332690051161) (lf 53332690051161)) (lf 3408193)) (node (node (lf 10671579287) (lf 8412724198492798189612) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852101) (lf 134700240912392) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 8781623039076013375510) (lf 1957999) (lf 1957999)) (lf 3252619)) (node (node (lf 1333091880732491784) (lf 139652607492186) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396644407632368042000) (lf 1103503964429336596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 1071961177267748926) (lf 16577781943) (lf 16577781943)) (lf 1116992772475125814)))) (node (node (node (node (lf 286739) (lf 116555346771979) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 8265006136212335362102) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632852) (lf 1103503964563554326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105565) (lf 8781623064364780814404) (lf 2105565) (lf 2105565))) (node (node (lf 81605370723245044590002182) (lf 9150539907251877609496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7010591510958326464662) (lf 1026926275271098432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 1130525563669954602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277079)) (node (node (lf 1261056275853246472) (lf 123156845821996) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033730115) (lf 8265123246295321624660) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 101166210138120) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260753)) (node (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (node (lf 8043708269824413548682) (lf 138003205521416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958515) (lf 792723699739787300) (lf 958515) (lf 958515)) (lf 3441023))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 918834386655871030) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 1130534358689366042) (lf 14967054487) (lf 14967054487)) (lf 9445881521099734106302)) (node (node (lf 3288473609) (lf 1008900880973791272) (lf 3288473609) (lf 3288473609)) (node (lf 4228276251) (lf 8265096218100487585864) (lf 4228276251) (lf 4228276251)) (node (lf 1843421) (lf 134702926594110) (lf 1843421) (lf 1843421)) (lf 3424553)) (node (node (lf 14698143899) (lf 8265006130714777223212) (lf 14698143899) (lf 14698143899)) (node (lf 97926090784102505085681668) (lf 9372062998708729348180) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958119) (lf 6051225687487578062860) (lf 1958119) (lf 1958119)) (lf 3318163)) (node (node (lf 125905692565637) (lf 116561655005256) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 1103492968776024076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056419) (lf 909828290939273254) (lf 2056419) (lf 2056419)) (lf 94567328989228))) (node (node (node (lf 188423) (lf 100065759117336) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 9371981917422762115126) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 1130525563267301412) (lf 53332287234073) (lf 53332287234073)) (lf 3252619)) (node (node (lf 10403111059) (lf 17046683688) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608588390430) (lf 1026930673317609544) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321375) (lf 1103500668712976446) (lf 15101321375) (lf 15101321375)) (lf 3522871)) (node (node (lf 990895282450497676) (lf 918828889097732140) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 7822338331541218279556) (lf 9372063005305799114848) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076604459) (lf 101165002522644) (lf 61030076604459) (lf 61030076604459)) (lf 3539303)) (node (node (lf 127005875364007) (lf 119860995244116) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1130494775867523092) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 972870983906623530) (lf 8121147495) (lf 8121147495)) (lf 15301959780))) (node (node (node (lf 1663115) (lf 8265006119719660945432) (lf 1663115) (lf 1663115)) (node (lf 450611) (lf 9371864829330008408128) (lf 450611) (lf 450611)) (node (lf 136903762026697) (lf 1130522264866586662) (lf 136903762026697) (lf 136903762026697)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 1117009263874179112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475369022) (lf 8412697194487219961932) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401323098192) (lf 1130534361910591562) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3547567)) (node (node (lf 14966579351) (lf 9371954890327439704108) (lf 14966579351) (lf 14966579351)) (node (lf 1477229061188648968) (lf 137999715434504) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13503516619794991923246) (lf 7453250302382673575962) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 7181000739) (lf 136354475212896) (lf 7181000739) (lf 7181000739)) (node (lf 1745107) (lf 1130493676490096662) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 1071964475802632260) (lf 206716307161204) (lf 206716307161204)) (lf 1008911876090232843)))) (node (node (node (node (lf 1138821) (lf 1008926169741606923) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 9150449851752004452406) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 1130493676758532122) (lf 121510599237829) (lf 121510599237829)) (lf 1810621)) (node (node (lf 1695889) (lf 8412724187497681911832) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651826838) (lf 9371981922920320254016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 1103486374122078256) (lf 6510321755) (lf 6510321755)) (lf 3162395)) (node (node (lf 12416393367) (lf 136350985551916) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 9150566961834990714964) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 972870983906312200) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424597)) (node (node (lf 15235063971) (lf 139650191573046) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1103463281961631756) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 101166076264484) (lf 811091) (lf 811091)) (lf 10201686040))) (node (node (node (lf 1409392645) (lf 139646433312779) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 8412670160794827784246) (lf 11879702699) (lf 11879702699)) (node (lf 1728663) (lf 1130496975964553252) (lf 1728663) (lf 1728663)) (lf 2105599)) (node (node (lf 11879456909) (lf 1144008871808172072) (lf 11879456909) (lf 11879456909)) (node (lf 172627486720026) (lf 9150539933640156676168) (lf 172627486720026) (lf 172627486720026)) (node (lf 1826911) (lf 138002266783818) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 1269901) (lf 9150449846254446313516) (lf 1269901) (lf 1269901)) (node (lf 125907840311491) (lf 9150593986731289870426) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 8191048000041778364428) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 125355399856260) (lf 126457259802696) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 1103500665357533196) (lf 112713499443340) (lf 112713499443340)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763)) (lf 12214951990))) (node (node (node (lf 40134926082057) (lf 116558433779736) (lf 40134926082057) (lf 40134926082057)) (node (lf 11215841098488869093392) (lf 8043681241621995257920) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368585) (lf 1103478676869480486) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 1220629) (lf 1144014369366392872) (lf 1220629) (lf 1220629)) (node (lf 140200686117039) (lf 9371981927318366765128) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587355) (lf 1103492972534120516) (lf 17114587355) (lf 17114587355)) (lf 3473723)) (node (node (lf 6375596059) (lf 8265096202707324796972) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 1144050653250650218) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355929156955920744490) (lf 7969759134248457289750) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457387)) (node (node (lf 126456052433063) (lf 14227947604) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7969849220534656024624) (lf 7986798647) (lf 7986798647)) (lf 16644137080))) (node (node (node (lf 81000834017446539126980612) (lf 7527172385566955733016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 954868681233039424) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 10256632915856606773254) (lf 1026943867054456872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 9371927886321861476428) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 138004682096720) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342661)) (node (node (lf 1843359) (lf 1035922479409578028) (lf 1843359) (lf 1843359)) (node (lf 1777865) (lf 134701985955848) (lf 1777865) (lf 1777865)) (node (lf 16040911055) (lf 999900282681540634) (lf 16040911055) (lf 16040911055)) (lf 3187075)) (node (node (lf 94569476931722) (lf 136354743648356) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794259) (lf 1103478675795738646) (lf 1794259) (lf 1794259)) (node (lf 17249018073) (lf 118759604551760) (lf 17249018073) (lf 17249018073)) (lf 109958276907019)))) (node (node (node (node (lf 1204363) (lf 1035947770391609434) (lf 1204363) (lf 1204363)) (node (lf 846773498580074636) (lf 8043681236124437119030) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834406036) (lf 134702523695130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826438225983)) (node (node (lf 1433759) (lf 9371972893730832941080) (lf 1433759) (lf 1433759)) (node (lf 136901614297241) (lf 7822338331533634011208) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321741) (lf 1130514568956166192) (lf 6510321741) (lf 6510321741)) (lf 3326235)) (node (node (lf 14563877013) (lf 7527091331768779194412) (lf 14563877013) (lf 14563877013)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 107764488110088) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835)) (node (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 8781623046772594769956) (lf 2023669) (lf 2023669)) (lf 94560953106443))) (node (node (node (lf 4630814725) (lf 7084324427007554584600) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 9150566945342316298294) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 138001058660388) (lf 1777753) (lf 1777753)) (lf 17249018081)) (node (node (lf 1812111379) (lf 13690830888) (lf 1812111379) (lf 1812111379)) (node (lf 1581245) (lf 9150566955237920948296) (lf 1581245) (lf 1581245)) (node (lf 69825364451359) (lf 138003206307928) (lf 69825364451359) (lf 69825364451359)) (lf 3457325)) (node (node (lf 12684845197) (lf 8265042159511796252716) (lf 12684845197) (lf 12684845197)) (node (lf 112713432342661) (lf 9372063002007264231514) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040039) (lf 855785093665898508) (lf 2040039) (lf 2040039)) (lf 3424613)) (node (node (lf 56627600613411) (lf 116561923440716) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1130534357749841932) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 7453277332776530870314) (lf 991349) (lf 991349)) (lf 13691347020))) (node (node (node (lf 79791760605869320014209030) (lf 126454038577176) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879702701) (lf 9371846814931498893376) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 1103486373450989606) (lf 16711950553) (lf 16711950553)) (lf 3211529)) (node (node (lf 10268876947) (lf 918844280247222312) (lf 10268876947) (lf 10268876947)) (node (lf 864796144030826654) (lf 8043735291414593568844) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17114587343) (lf 1103503967650562116) (lf 17114587343) (lf 17114587343)) (lf 3277119)) (node (node (lf 1302683) (lf 9371900847131911159852) (lf 1302683) (lf 1302683)) (node (lf 1892547) (lf 134699569741832) (lf 1892547) (lf 1892547)) (node (lf 7315742765) (lf 101165136740374) (lf 7315742765) (lf 7315742765)) (lf 3309935)) (node (node (lf 26940786663433) (lf 125358956118106) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 1130514567077117972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783975) (lf 909831590682116158) (lf 17114783975) (lf 17114783975)) (lf 864791188308672523))) (node (node (node (lf 11610988677) (lf 900803495471939608) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 8412697187890150195264) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1103489672254357546) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 12282175639) (lf 1144037459110920232) (lf 12282175639) (lf 12282175639)) (node (lf 17248559295) (lf 1026932872340865100) (lf 17248559295) (lf 17248559295)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 1581201) (lf 1144008871808679980) (lf 1581201) (lf 1581201)) (node (lf 58829979639883) (lf 134702925594632) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203773452495) (lf 6272640672762163413028) (lf 140203773452495) (lf 140203773452495)) (lf 3416479)) (node (node (lf 26941055131661) (lf 139653412798566) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1130507970141470742) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 1071975470918910040) (lf 2089211) (lf 2089211)) (lf 1008918476045942860))))) (node (node (node (node (node (lf 286725) (lf 981901273039798283) (lf 286725) (lf 286725)) (node (lf 11068532857727317475340) (lf 7527136373262611120182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133264076821) (lf 137998776270870) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056413) (lf 909834882237677636) (lf 2056413) (lf 2056413))) (node (node (lf 253963) (lf 8265096191712208519192) (lf 253963) (lf 253963)) (node (lf 135802102669463) (lf 1008911876761583680) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 138000118448170) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 13745439023113) (lf 112161729380396) (lf 13745439023113) (lf 13745439023113)) (node (lf 17248559281) (lf 9371981929517390020684) (lf 17248559281) (lf 17248559281)) (node (lf 15504007331) (lf 101166075904008) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (node (lf 113813212455107) (lf 16442327048) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105521) (lf 7453250307880231714852) (lf 2105521) (lf 2105521)) (lf 3359103))) (node (node (node (lf 1597603) (lf 1026943869671735392) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 1777875) (lf 137999044706330) (lf 1777875) (lf 1777875)) (lf 140204310388927)) (node (node (lf 1140957193) (lf 900814488306286632) (lf 1140957193) (lf 1140957193)) (node (lf 136351858475160) (lf 9150503904843137646664) (lf 136351858475160) (lf 136351858475160)) (node (lf 1810651) (lf 1103503966308384816) (lf 1810651) (lf 1810651)) (lf 3260711)) (node (node (lf 6107160603) (lf 7527136367765052981292) (lf 6107160603) (lf 6107160603)) (node (lf 55531042054213) (lf 9371981933915436531796) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 972885277557686280) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162463)) (node (node (lf 55528357437477) (lf 136352327729216) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 134702523580428) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7969786164642314584102) (lf 2056439) (lf 2056439)) (lf 11543863340))) (node (node (node (lf 13221666949) (lf 8486276976612030644248) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 9371954895824997842998) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 134701180911652) (lf 48933972287513) (lf 48933972287513)) (lf 3187075)) (node (node (lf 10403094675) (lf 15435874344) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 9150593976835685220424) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862875) (lf 1103492972131467326) (lf 140202833862875) (lf 140202833862875)) (lf 3309873)) (node (node (lf 1548429) (lf 8043699245025388494892) (lf 1548429) (lf 1548429)) (node (lf 125907840311429) (lf 9371981940512506298464) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040009) (lf 828753600833699860) (lf 2040009) (lf 2040009)) (lf 3408231)) (node (node (lf 88859811120685952419553286) (lf 13691076684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731147) (lf 1103472078591655956) (lf 7449731147) (lf 7449731147)) (node (lf 2007253) (lf 1071957877793341482) (lf 2007253) (lf 2007253)) (lf 15033171979))) (node (node (node (lf 1155211) (lf 9371765728147973521432) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 8486421113790339317824) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493385) (lf 134701315129382) (lf 123709622493385) (lf 123709622493385)) (lf 3178765)) (node (node (lf 14295408773) (lf 1026937269984591912) (lf 14295408773) (lf 14295408773)) (node (lf 1144019320927797406) (lf 9150539935839179931724) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018385) (lf 1103500669518282826) (lf 53332690018385) (lf 53332690018385)) (lf 3440961)) (node (node (lf 12819095707) (lf 8486511174787770613804) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 137998775795720) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324327) (lf 6272631660065350516762) (lf 69826438324327) (lf 69826438324327)) (lf 3375481)) (node (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130534358286712852) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 107764488208452) (lf 2023607) (lf 2023607)) (lf 1144014369366392843)))) (node (node (node (node (lf 548883) (lf 116557561544788) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 8412580088802280210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1130525562327777302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105533)) (node (node (lf 1187979) (lf 9371900836136794882072) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 9371972915721065496640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224362949183415074970) (lf 1130534359763107882) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293463)) (node (node (lf 10268893333) (lf 125355869110316) (lf 10268893333) (lf 10268893333)) (node (lf 5570650179) (lf 8412697198885266473044) (lf 5570650179) (lf 5570650179)) (node (lf 13134604257418382426148) (lf 972868784883023880) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342673)) (node (node (lf 11208532131) (lf 126456051843126) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 134705073340424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 7969786163542802956324) (lf 974947) (lf 974947)) (lf 3473791))) (node (node (node (lf 1409359877) (lf 125351439925259) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 9150503894947532996662) (lf 4228243495) (lf 4228243495)) (node (lf 2023641) (lf 1103473179177041956) (lf 2023641) (lf 2023641)) (lf 9445881521099733975230)) (node (node (lf 5435957257) (lf 1026915279751708712) (lf 5435957257) (lf 5435957257)) (node (lf 4228210715) (lf 8412670170690432434248) (lf 4228210715) (lf 4228210715)) (node (lf 14832804045) (lf 138001461477438) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 14698111123) (lf 8412580083304722071596) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 8412724223781565628506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 6272586616372495335436) (lf 16040911015) (lf 16040911015)) (lf 3342687)) (node (node (lf 94569074278532) (lf 119860189937736) (lf 94569074278532) (lf 94569074278532)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 101166210482214) (lf 2056403) (lf 2056403)) (lf 1116987274916986924))) (node (node (node (lf 319495) (lf 105563317338136) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 1144014369366818870) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 1103512761596231716) (lf 66526963769369) (lf 66526963769369)) (lf 3318163)) (node (node (lf 12013723795) (lf 864791188308672552) (lf 12013723795) (lf 12013723795)) (node (lf 106115691372719) (lf 9150611991234194735176) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862863) (lf 1130522266477199422) (lf 140202833862863) (lf 140202833862863)) (lf 3359035)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 9371981942711529554020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355938164705535475786) (lf 6272631657866327261206) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359083)) (node (node (lf 100067236438178) (lf 123159530176596) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040714443) (lf 1103475377126588436) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 855785096081817648) (lf 8121147447) (lf 8121147447)) (lf 15435874315))) (node (node (node (lf 1155085) (lf 8412580072309605793816) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 8043735284817523802176) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026649) (lf 1103503965637296166) (lf 136903762026649) (lf 136903762026649)) (lf 3293453)) (node (node (lf 10256524826167014998022) (lf 1144030862041055272) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 8486484170782192386124) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 134704670638160) (lf 15101321433) (lf 15101321433)) (lf 3178821)) (node (node (lf 14966841503) (lf 1026915280154820652) (lf 14966841503) (lf 14966841503)) (node (lf 12101460473106039078920) (lf 134701314785288) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13503584176538449985582) (lf 855785094605422618) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3473785)) (node (node (lf 90068884478223274941366282) (lf 139653010145376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698586323) (lf 1103473178237517846) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 111063023091786) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008911878976176192)))) (node (node (node (node (lf 1204357) (lf 1008926172627337306) (lf 1204357) (lf 1204357)) (node (lf 846773498580123812) (lf 9371810780636921724982) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237781) (lf 1130494776270176282) (lf 121510599237781) (lf 121510599237781)) (lf 1153058959936684220)) (node (node (lf 1302667) (lf 1008889886529028120) (lf 1302667) (lf 1302667)) (node (lf 9076653868811560468630) (lf 1116998268758081600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1130507971886301232) (lf 6241869909) (lf 6241869909)) (lf 3195163)) (node (node (lf 14563877015) (lf 139649520484396) (lf 14563877015) (lf 14563877015)) (node (lf 1663171) (lf 9371927890719907987540) (lf 1663171) (lf 1663171)) (node (lf 15369789637) (lf 101166881308680) (lf 15369789637) (lf 15369789637)) (lf 3473749)) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 1103464381473275916) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 972878685588357156) (lf 811059) (lf 811059)) (lf 954846693215076376))) (node (node (node (lf 2483134469) (lf 10200875032) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 8486457137089800208438) (lf 11879702695) (lf 11879702695)) (node (lf 2023647) (lf 1103478676735262756) (lf 2023647) (lf 2023647)) (lf 17249067233)) (node (node (lf 1450129) (lf 12214255656) (lf 1450129) (lf 1450129)) (node (lf 172627486654490) (lf 9371900862525073948744) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332690034767) (lf 16443179088) (lf 53332690034767) (lf 53332690034767)) (lf 3244331)) (node (node (lf 1548443) (lf 7527172396562072010796) (lf 1548443) (lf 1548443)) (node (lf 125908377182403) (lf 9371954915616207143002) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 8781343810401557757964) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 13422641224) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960038027404) (lf 1103503963892465676) (lf 120960038027404) (lf 120960038027404)) (node (lf 1728691) (lf 7231979452087373643814) (lf 1728691) (lf 1728691)) (lf 12885426187))) (node (node (node (lf 79790579942186610048679940) (lf 119856968712216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681342992) (lf 8265042170506912530496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885013) (lf 1130500274633703462) (lf 16711885013) (lf 16711885013)) (lf 3547567)) (node (node (lf 1243006692703223812) (lf 954868679756480552) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 140200686117023) (lf 1117002666804592712) (lf 140200686117023) (lf 140200686117023)) (node (lf 14967070879) (lf 1130514570298343492) (lf 14967070879) (lf 14967070879)) (lf 3506491)) (node (node (lf 4228112407) (lf 8412670155297269645356) (lf 4228112407) (lf 4228112407)) (node (lf 1646787) (lf 138001460928574) (lf 1646787) (lf 1646787)) (node (lf 13355938164155175485482) (lf 7969786155846221561878) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506539)) (node (node (lf 1035927981531652258) (lf 136353669906516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535523156041) (lf 1103486372243030036) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 972874282441506864) (lf 17114800375) (lf 17114800375)) (lf 17046683655))) (node (node (node (lf 11611021453) (lf 7822320290746845429784) (lf 11611021453) (lf 11611021453)) (node (lf 34638307680295) (lf 9150539929242110165056) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189259) (lf 134702523826218) (lf 52233044189259) (lf 52233044189259)) (lf 3244303)) (node (node (lf 100615582834835) (lf 1035951066443415592) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953575609) (lf 8412724216084984234060) (lf 12953575609) (lf 12953575609)) (node (lf 1859683) (lf 1103503968992739416) (lf 1859683) (lf 1859683)) (lf 3457353)) (node (node (lf 1253521) (lf 9150620983040286703660) (lf 1253521) (lf 1253521)) (node (lf 14564270277) (lf 138000520839176) (lf 14564270277) (lf 14564270277)) (node (lf 16040911023) (lf 1071957876719599642) (lf 16040911023) (lf 16040911023)) (lf 3219847)) (node (node (lf 95668988559498) (lf 139653278580836) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 1130500273559961622) (lf 1728707) (lf 1728707)) (node (lf 141303956054201) (lf 122058139484240) (lf 141303956054201) (lf 141303956054201)) (lf 954875280517398604)))) (node (node (node (node (lf 1335435) (lf 119853881704459) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 138001058578458) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884563640414)) (node (node (lf 1695903) (lf 9371981900930087698456) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 8043699260418551283784) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241820749) (lf 134701986218032) (lf 6241820749) (lf 6241820749)) (lf 3227941)) (node (node (lf 119309428007061) (lf 8264961094718503436332) (lf 119309428007061) (lf 119309428007061)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 12348686344) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 51132458688581) (lf 1130493675819008012) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056437) (lf 828755801064947750) (lf 2056437) (lf 2056437)) (lf 94567328481320))) (node (node (node (lf 10000375941) (lf 7379472332187444281368) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 9371927874227233570870) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (lf 17249018049)) (node (node (lf 5570207763) (lf 14227767336) (lf 5570207763) (lf 5570207763)) (node (lf 1548461) (lf 9371927884122838220872) (lf 1548461) (lf 1548461)) (node (lf 12913153249393756454942) (lf 134705074077790) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522861)) (node (node (lf 14832328845) (lf 900814490588217388) (lf 14832328845) (lf 14832328845)) (node (lf 125908377215173) (lf 1026943867457142880) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892553) (lf 882806691430170636) (lf 1892553) (lf 1892553)) (lf 3457381)) (node (node (lf 56628003282983) (lf 119860458373196) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 1103464382010146836) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 855785095679164458) (lf 958565) (lf 958565)) (lf 14227767307))) (node (node (node (lf 106507) (lf 10201415704) (lf 106507) (lf 106507)) (node (lf 12953460911) (lf 7822338327135587500096) (lf 12953460911) (lf 12953460911)) (node (lf 15101272217) (lf 1130507971215212582) (lf 15101272217) (lf 15101272217)) (lf 3227913)) (node (node (lf 117108257235091) (lf 954873077803057192) (lf 117108257235091) (lf 117108257235091)) (node (lf 1144019871287656622) (lf 8265096220299510841420) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587295) (lf 1103512763743715396) (lf 17114587295) (lf 17114587295)) (lf 3309887)) (node (node (lf 1302679) (lf 8265123224305089069100) (lf 1302679) (lf 1302679)) (node (lf 1892559) (lf 137998104625160) (lf 1892559) (lf 1892559)) (node (lf 7315693645) (lf 7969849206241004863510) (lf 7315693645) (lf 7315693645)) (lf 3482023)) (node (node (lf 26940786647049) (lf 126458467762266) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396576851988690042896) (lf 134700107169812) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089207) (lf 104465953325118) (lf 2089207) (lf 2089207)) (lf 954863185889493046))) (node (node (node (lf 13758472325) (lf 9150485864056349065240) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 9150566950839874437184) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 1130511270018580522) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178773)) (node (node (lf 12282159251) (lf 139646433312808) (lf 12282159251) (lf 12282159251)) (node (lf 12953559225) (lf 9150611993433217990732) (lf 12953559225) (lf 12953559225)) (node (lf 15504023779) (lf 101164465094664) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 1843345) (lf 9372062976718496792620) (lf 1843345) (lf 1843345)) (node (lf 99739700883462732043010058) (lf 138001460477960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452463) (lf 828753601907441700) (lf 140203773452463) (lf 140203773452463)) (lf 3441021)) (node (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 1103489670912180246) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 1071978769453793374) (lf 2056411) (lf 2056411)) (lf 112157300195339))))) (node (node (node (node (node (lf 548869) (lf 981901276328181844) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 7822284278442500816950) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48933972254741) (lf 1103500666028621846) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 972885277557784644) (lf 2056381) (lf 2056381))) (node (node (lf 385055) (lf 8412670144302153367576) (lf 385055) (lf 385055)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 1103500667370799146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211543)) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 9445602264933595545776) (lf 1117004865827848268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1035953273856082082) (lf 855774093314916360) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 16844980232) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181819056) (lf 828759099465662500) (lf 17181819056) (lf 17181819056)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 123152416636939) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3154468903) (lf 8265060179407863906358) (lf 3154468903) (lf 3154468903)) (node (lf 1827033) (lf 1130522264061280282) (lf 1827033) (lf 1827033)) (lf 140203773386943)) (node (node (lf 3288473613) (lf 918828887084204072) (lf 3288473613) (lf 3288473613)) (node (lf 1116998273120780440) (lf 9371864833728054919240) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305045) (lf 1130525564072607792) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 7822284272944942678060) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 46734143692805) (lf 1117009263874359380) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892579) (lf 118753162035208) (lf 1892579) (lf 1892579)) (lf 3211615)) (node (node (lf 88255274378863047984037892) (lf 139650862661696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 1130507969470382092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651)) (lf 918828891312324652))) (node (node (node (lf 13221798021) (lf 9150359763266782461976) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 8486529194683838267446) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 1103500666968145956) (lf 66526426865689) (lf 66526426865689)) (lf 3195139)) (node (node (lf 12013707411) (lf 868392) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 9371954905720602493000) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 1130514569895690302) (lf 15101321423) (lf 15101321423)) (lf 3359031)) (node (node (lf 1810573) (lf 8265060173910305767468) (lf 1810573) (lf 1810573)) (node (lf 125908377182341) (lf 1117015860944126048) (lf 125908377182341) (lf 125908377182341)) (node (lf 136354878750920) (lf 855785094202769428) (lf 136354878750920) (lf 136354878750920)) (lf 3424615)) (node (node (lf 88859811120685952352403462) (lf 136353133035596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1130493676355878932) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7969849217236121141290) (lf 2023543) (lf 2023543)) (lf 15033524320))) (node (node (node (lf 1269899) (lf 7379562404179991855128) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 918839884214009920) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930389) (lf 137999850012710) (lf 136904298930389) (lf 136904298930389)) (lf 3195149)) (node (node (lf 954846693886673028) (lf 1035944469373550632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1581121) (lf 9371900864724097204300) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1130522267282505802) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506497)) (node (node (lf 14966579355) (lf 1008900881645305900) (lf 14966579355) (lf 14966579355)) (node (lf 48933166948361) (lf 137999044263944) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076833871) (lf 6493992588950267789338) (lf 61030076833871) (lf 61030076833871)) (lf 3408249)) (node (node (lf 7181017131) (lf 126458870415456) (lf 7181017131) (lf 7181017131)) (node (lf 6107603027) (lf 1130488178931875862) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 972885284000301124) (lf 2039929) (lf 2039929)) (lf 954868683447631936)))) (node (node (node (node (lf 548899) (lf 1117009265149542484) (lf 548899) (lf 548899)) (node (lf 103915728511141) (lf 8486367065097252634678) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530389) (lf 1130534358420930582) (lf 119311307530389) (lf 119311307530389)) (lf 2007261)) (node (node (lf 1302673) (lf 981868288764755992) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925142) (lf 1035933474525855808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 134702523875376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326231)) (node (node (lf 101715094462613) (lf 126455380754476) (lf 101715094462613) (lf 101715094462613)) (node (lf 6644392003) (lf 8486484175180238897236) (lf 6644392003) (lf 6644392003)) (node (lf 13134604253569890156580) (lf 792726996127137800) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375445)) (node (node (lf 11476967587) (lf 12214681654) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300426) (lf 138003608223752) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 855785095276511268) (lf 974931) (lf 974931)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 1144039658134208523) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 9371864823832450269238) (lf 7449468967) (lf 7449468967)) (node (lf 1777815) (lf 1130494776941264932) (lf 1777815) (lf 1777815)) (lf 9408965512754617893054)) (node (node (lf 5436219409) (lf 94565113888808) (lf 5436219409) (lf 5436219409)) (node (lf 3422904347) (lf 8486457146985404858440) (lf 3422904347) (lf 3422904347)) (node (lf 1810645) (lf 134703329247300) (lf 1810645) (lf 1810645)) (lf 3522857)) (node (node (lf 981871590588432522) (lf 8486367059599694495788) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 8486511200076538052698) (lf 117111478853827) (lf 117111478853827)) (node (lf 2023655) (lf 7010456379322219577356) (lf 2023655) (lf 2023655)) (lf 3408225)) (node (node (lf 125355869642914) (lf 123158724870216) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793800333) (lf 134699570298892) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056371) (lf 972878685722574886) (lf 2056371) (lf 2056371)) (lf 1144008871808172043))) (node (node (node (lf 22541666164741) (lf 109961363914776) (lf 22541666164741) (lf 22541666164741)) (node (lf 35737416605713) (lf 9372062982216054931510) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426767385) (lf 1130534359360454692) (lf 66526426767385) (lf 66526426767385)) (lf 3416479)) (node (node (lf 12013756563) (lf 981884780365135912) (lf 12013756563) (lf 12013756563)) (node (lf 106115691372703) (lf 1035937872572366920) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202833862815) (lf 1130525565012131902) (lf 140202833862815) (lf 140202833862815)) (lf 3391803)) (node (node (lf 2080595991) (lf 9371864818334892130348) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1117018059967381604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535475754) (lf 7969732112650693017622) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391851)) (node (node (lf 126455515504802) (lf 125358553464916) (lf 126455515504802) (lf 126455515504802)) (node (lf 1827023) (lf 1130496974890811412) (lf 1827023) (lf 1827023)) (node (lf 8523800679) (lf 972878686393663536) (lf 8523800679) (lf 8523800679)) (lf 1138794))) (node (node (node (lf 9887652990688889487364) (lf 864774698452910104) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 8265096213702441074752) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930329) (lf 1130525563401519142) (lf 136904298930329) (lf 136904298930329)) (lf 3326221)) (node (node (lf 10256632912558071889926) (lf 119853881704488) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 21475369008) (lf 981896876067078220) (lf 21475369008) (lf 21475369008)) (node (lf 17248821471) (lf 138003608223824) (lf 17248821471) (lf 17248821471)) (lf 3195205)) (node (node (lf 1302681) (lf 9150611975841031946284) (lf 1302681) (lf 1302681)) (node (lf 14564270277) (lf 137999849668616) (lf 14564270277) (lf 14564270277)) (node (lf 13503584176538181550126) (lf 101165405175834) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506553)) (node (node (lf 783720904639398026) (lf 126459138850916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 206716307144792) (lf 972888582535184458) (lf 206716307144792) (lf 206716307144792)) (lf 1116998270033264704)))) (node (node (node (node (lf 1335429) (lf 1026940568519524363) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 7527172402059630149686) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119311307415701) (lf 1130496975293464602) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 1433739) (lf 9150593950447406153752) (lf 1433739) (lf 1433739)) (node (lf 106115288719513) (lf 1144019866924957760) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869901) (lf 1103489672657010736) (lf 6241869901) (lf 6241869901)) (lf 3244315)) (node (node (lf 119309428007063) (lf 7084369473998944649260) (lf 119309428007063) (lf 119309428007063)) (node (lf 1728707) (lf 8412724220483030745172) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 972874282441244680) (lf 125909316706469) (lf 125909316706469)) (lf 3490133)) (node (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 51132727140427) (lf 1130485979237498892) (lf 51132727140427) (lf 51132727140427)) (node (lf 679987) (lf 999900283352629284) (lf 679987) (lf 679987)) (lf 1143997876691730443))) (node (node (node (lf 4630618117) (lf 864774695634141208) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 1826967) (lf 1130500274499485732) (lf 1826967) (lf 1826967)) (lf 17249067201)) (node (node (lf 1204243) (lf 12885426216) (lf 1204243) (lf 1204243)) (node (lf 172626681348122) (lf 8412697192288196706376) (lf 172626681348122) (lf 172626681348122)) (node (lf 69825498701915) (lf 16845832272) (lf 69825498701915) (lf 69825498701915)) (lf 3309867)) (node (node (lf 1810587) (lf 7822320301741961707564) (lf 1810587) (lf 1810587)) (node (lf 117111747322053) (lf 9150621008329054142554) (lf 117111747322053) (lf 117111747322053)) (node (lf 16711999717) (lf 828753600296828940) (lf 16711999717) (lf 16711999717)) (lf 3375461)) (node (node (lf 125355869642884) (lf 136352864600136) (lf 125355869642884) (lf 125355869642884)) (node (lf 990904631520952460) (lf 1130525561656688652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224480056518695862450) (lf 972868784883367974) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 13422362635))) (node (node (node (lf 79791760533807327459983364) (lf 123155503644696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215908654132681310224) (lf 8486403099391829803072) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14564368537) (lf 134702523793446) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 10182981044251920580612) (lf 981890277923356712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833775) (lf 1144024264971468872) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612367) (lf 134703328395332) (lf 140202699612367) (lf 140202699612367)) (lf 3522875)) (node (node (lf 6375596055) (lf 954857686116761644) (lf 6375596055) (lf 6375596055)) (node (lf 1695945) (lf 138003608412254) (lf 1695945) (lf 1695945)) (node (lf 7315742821) (lf 855785094336987158) (lf 7315742821) (lf 7315742821)) (lf 3162479)) (node (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 1130507970007253012) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040055) (lf 8781623053369664536624) (lf 2040055) (lf 2040055)) (lf 17046683659))) (node (node (node (lf 13758505101) (lf 8265042148516679974936) (lf 13758505101) (lf 13758505101)) (node (lf 34638307581975) (lf 9371900858127027437632) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 138001058709546) (lf 51133398212635) (lf 51133398212635)) (lf 3260687)) (node (node (lf 10268893331) (lf 123152416636968) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744825) (lf 1008918473831350348) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 1130525566756962392) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 1581209) (lf 9371981911925203976236) (lf 1581209) (lf 1581209)) (node (lf 1663051) (lf 16443179016) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7969849208440028119066) (lf 17114718415) (lf 17114718415)) (lf 3375485)) (node (node (lf 1417261) (lf 15435907174) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 134702523662358) (lf 1728659) (lf 1728659)) (node (lf 16711884985) (lf 130854232637520) (lf 16711884985) (lf 16711884985)) (lf 981896874993221643)))) (node (node (node (node (lf 1597579) (lf 119856096428122) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 8412616117599299239990) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 1130507970409906202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1720444884563640382)) (node (node (lf 1695919) (lf 1143997876692402200) (lf 1695919) (lf 1695919)) (node (lf 105565532897432) (lf 8265060189303468556360) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101305051) (lf 138000521101360) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 14564139161) (lf 819749697295401004) (lf 14564139161) (lf 14564139161)) (node (lf 46734143692867) (lf 1026937270387376212) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808365607) (lf 118759604551688) (lf 61029808365607) (lf 61029808365607)) (lf 3473755)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 59928551710789) (lf 1103473177566429196) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007267) (lf 7231889380094826070054) (lf 2007267) (lf 2007267)) (lf 327691))) (node (node (node (lf 11074117765) (lf 7822194189957278826520) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 8412724203990356328502) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (lf 2105569)) (node (node (lf 1812127763) (lf 14630469672) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 138003608961118) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178801)) (node (node (lf 1220749) (lf 9150485875051465343020) (lf 1220749) (lf 1220749)) (node (lf 117111478853765) (lf 9150612004428334268512) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999689) (lf 101164465651724) (lf 16711999689) (lf 16711999689)) (lf 3506533)) (node (node (lf 56628540153895) (lf 123158993305676) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 1130485979774369812) (lf 6376005711) (lf 6376005711)) (node (lf 958549) (lf 909828291207708714) (lf 958549) (lf 958549)) (lf 14630469643))) (node (node (node (lf 221195) (lf 136349643374616) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 8043699256020504772672) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711885001) (lf 1103489671985922086) (lf 16711885001) (lf 16711885001)) (lf 3260681)) (node (node (lf 14295408787) (lf 1026930672914726952) (lf 14295408787) (lf 14295408787)) (node (lf 1144019871287656606) (lf 8412670172889455689804) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9371954918371161129118) (lf 1130534361507938372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 1564831) (lf 8486484153190006341676) (lf 1564831) (lf 1564831)) (node (lf 126457663258818) (lf 134700106678280) (lf 126457663258818) (lf 126457663258818)) (node (lf 7315693613) (lf 7969876227838769135638) (lf 7315693613) (lf 7315693613)) (lf 3359091)) (node (node (lf 1333091880732508196) (lf 14630600794) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12396644407632502292496) (lf 137998642053140) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783927) (lf 972881985465417790) (lf 17114783927) (lf 17114783927)) (lf 1008906381418037302))) (node (node (node (lf 13758734477) (lf 9371846792941266337816) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091751) (lf 9371927879724791709760) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 1103492970789290026) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195157)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 12953559217) (lf 9371972922318135263308) (lf 12953559217) (lf 12953559217)) (node (lf 15369789635) (lf 101165002031112) (lf 15369789635) (lf 15369789635)) (lf 3391821)) (node (node (lf 1843393) (lf 105565330604086) (lf 1843393) (lf 1843393)) (node (lf 99740291179273090748661770) (lf 134703328296968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1144045712428351662) (lf 7010510435711887654948) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3473789)) (node (node (lf 26941055082509) (lf 17046683754) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 1103492969447112726) (lf 51132995625029) (lf 51132995625029)) (node (lf 893021) (lf 7969876249829001691198) (lf 893021) (lf 893021)) (lf 112159515033676))))) (node (node (node (node (node (lf 548871) (lf 1008922874092453972) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1130522263792844822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 8191327254005001420868) (lf 2105589) (lf 2105589))) (node (node (lf 647199) (lf 954846691000483864) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 9371954901322555981888) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675162) (lf 1130522265135022122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227927)) (node (node (lf 48929945329673) (lf 119858310889516) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 1144026463994724428) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 972867685371379720) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 2885984291) (lf 123157516910646) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 134704670638088) (lf 120410282221763) (lf 120410282221763)) (node (lf 974965) (lf 7010555471708161441828) (lf 974965) (lf 974965)) (lf 3408255))) (node (node (node (lf 1089541) (lf 123154631311456) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 8412634131997808754742) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 1130525562596212762) (lf 16577716441) (lf 16577716441)) (lf 9445881521099734106334)) (node (node (lf 5435957261) (lf 981879282806915112) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261784) (lf 8043735289215570313288) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305037) (lf 1130534360165761072) (lf 15101305037) (lf 15101305037)) (lf 3408169)) (node (node (lf 10671579283) (lf 8043645201829859950636) (lf 10671579283) (lf 10671579283)) (node (lf 55531042086981) (lf 1144030862041235540) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 1071975465952673800) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 125905692565667) (lf 112163608428616) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1103489670241091596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023603) (lf 882806693175001126) (lf 2023603) (lf 2023603)) (lf 94565113888779))) (node (node (node (lf 73735) (lf 9371720692151699734552) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 9371972910223507357750) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 1103503965503078436) (lf 66526963769417) (lf 66526963769417)) (lf 3227907)) (node (node (lf 14161191059) (lf 16643981352) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 8486529204579442917448) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 138001460625470) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 12684796045) (lf 8412634126500250615852) (lf 12684796045) (lf 12684796045)) (node (lf 8412670172896167502018) (lf 1144037459111002208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084331) (lf 882806691967041556) (lf 61030211084331) (lf 61030211084331)) (lf 3457383)) (node (node (lf 127005875298467) (lf 139651667968076) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 1103473178103300116) (lf 1695947) (lf 1695947)) (node (lf 8523817079) (lf 7969903260431649685546) (lf 8523817079) (lf 8523817079)) (lf 15301640203))) (node (node (node (lf 1400971) (lf 7822284261949826400280) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 1103500667102363686) (lf 123709622493337) (lf 123709622493337)) (lf 3244301)) (node (node (lf 1237015) (lf 116555346772008) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 8265123241897275113548) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348696) (lf 1130525565817438282) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522881)) (node (node (lf 12819095703) (lf 9150593961442522431532) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852041) (lf 134701180551176) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 828753601236353050) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)) (node (node (lf 7181033515) (lf 15033253984) (lf 7181033515) (lf 7181033515)) (node (lf 5704933443) (lf 1103472078725873686) (lf 5704933443) (lf 5704933443)) (node (lf 1693419988264583256) (lf 999906881764573252) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 981890277923356683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144030862041055243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 864791191127326774) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 1103472078994309146) (lf 117112149942421) (lf 117112149942421)) (lf 2007229)) (node (node (lf 1433745) (lf 9371927857734559154200) (lf 1433745) (lf 1433745)) (node (lf 9076626847213796245654) (lf 9150620994035402981440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 138001058758704) (lf 1810525) (lf 1810525)) (lf 3424537)) (node (node (lf 119307280507029) (lf 11543593004) (lf 119307280507029) (lf 119307280507029)) (node (lf 1614019) (lf 981901274113589332) (lf 1614019) (lf 1614019)) (node (lf 107598678076771388835266596) (lf 101166478606344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391829)) (node (node (lf 12013838499) (lf 136351656640566) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 138004682096648) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 882806693040783396) (lf 974899) (lf 974899)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 136348770959466) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 1827027) (lf 1103475378200330276) (lf 1827027) (lf 1827027)) (lf 17249067257)) (node (node (lf 1187981) (lf 1116987273641295912) (lf 1187981) (lf 1187981)) (node (lf 172627486720042) (lf 954873079279550536) (lf 172627486720042) (lf 172627486720042)) (node (lf 1810637) (lf 134703731900490) (lf 1810637) (lf 1810637)) (lf 3162411)) (node (node (lf 1269909) (lf 864785693569187884) (lf 1269909) (lf 1269909)) (node (lf 117111747289283) (lf 1008926170412744794) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892519) (lf 7453178237092054122508) (lf 1892519) (lf 1892519)) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 125357748158536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960038027460) (lf 137998105182220) (lf 120960038027460) (lf 120960038027460)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795)) (lf 12214255627))) (node (node (node (lf 22541666230281) (lf 112160387203096) (lf 22541666230281) (lf 22541666230281)) (node (lf 91880723694654925561987088) (lf 7822320312737077985344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 1130496976098770982) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 1008906378532012072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 9150620998433449492552) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070927) (lf 1130534361105285182) (lf 14967070927) (lf 14967070927)) (lf 3440955)) (node (node (lf 4228112411) (lf 8043735273822407524396) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 1144039658134257764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355938164705535279146) (lf 828753600967917590) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441003)) (node (node (lf 126456052375714) (lf 126458065109076) (lf 126456052375714) (lf 126456052375714)) (node (lf 1958095) (lf 1103478675661520916) (lf 1958095) (lf 1958095)) (node (lf 8523800631) (lf 999900284157935664) (lf 8523800631) (lf 8523800631)) (lf 16643981323))) (node (node (node (lf 9887797105876965343236) (lf 9371810764144247308312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100067571941522) (lf 8412670166292385923136) (lf 100067571941522) (lf 100067571941522)) (node (lf 9150593986187708924056) (lf 1130534359494672422) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3162383)) (node (node (lf 10256632915856673923078) (lf 1117012562409111592) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691421873) (lf 9150566957436944203852) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821465) (lf 134706147213392) (lf 17248821465) (lf 17248821465)) (lf 3227973)) (node (node (lf 1581215) (lf 9371972904725949218860) (lf 1581215) (lf 1581215)) (node (lf 1646789) (lf 138000118136840) (lf 1646789) (lf 1646789)) (node (lf 17114718439) (lf 972878684917268506) (lf 17114718439) (lf 17114718439)) (lf 3539321)) (node (node (lf 95669055742090) (lf 15301689444) (lf 95669055742090) (lf 95669055742090)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 16712130777) (lf 999910180299456586) (lf 16712130777) (lf 16712130777)) (lf 918844284475113544)))) (node (node (node (node (lf 1597573) (lf 1026940571136852058) (lf 1597573) (lf 1597573)) (node (lf 846771849111306380) (lf 7822320307239519846454) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1130500273828397082) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 69826975227999)) (node (node (lf 1695883) (lf 8486529178191163850776) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 9372062987713613070400) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1103492971191943216) (lf 6510321749) (lf 6510321749)) (lf 3277083)) (node (node (lf 12416393365) (lf 7379517379178834346028) (lf 12416393365) (lf 12416393365)) (node (lf 1859779) (lf 1008922871877861460) (lf 1859779) (lf 1859779)) (node (lf 15369543845) (lf 104465953177608) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 15235080355) (lf 116561118134336) (lf 15235080355) (lf 15235080355)) (node (lf 59928820162635) (lf 1130488178260787212) (lf 59928820162635) (lf 59928820162635)) (node (lf 13651122103079349665842) (lf 7969849213937586257956) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 94560953106439))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 981884781439172662) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621060246) (lf 134702523777060) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 2105593)) (node (node (lf 1543675923) (lf 13422362664) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 981894677043822664) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701855) (lf 134704671424600) (lf 69825498701855) (lf 69825498701855)) (lf 3391789)) (node (node (lf 10403094669) (lf 8043681230626878980140) (lf 10403094669) (lf 10403094669)) (node (lf 125907840344261) (lf 1144034160576118874) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023753) (lf 7453250294686092181516) (lf 15504023753) (lf 15504023753)) (lf 3391845)) (node (node (lf 1368103) (lf 139651399532616) (lf 1368103) (lf 1368103)) (node (lf 120960037978252) (lf 1103512759985618956) (lf 120960037978252) (lf 120960037978252)) (node (lf 2007157) (lf 8781623047872106397734) (lf 2007157) (lf 2007157)) (lf 13690830859))) (node (node (node (lf 79791760605864921497911300) (lf 125354526933016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751783085) (lf 9150485886046581620800) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272265) (lf 138001058676774) (lf 15101272265) (lf 15101272265)) (lf 3178761)) (node (node (lf 1243039678253408260) (lf 1008911876090232872) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 140200551833759) (lf 9372062992111659581512) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612319) (lf 1103500669115629636) (lf 140202699612319) (lf 140202699612319)) (lf 3244351)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 1892553) (lf 138004682154094) (lf 1892553) (lf 1892553)) (node (lf 7315742797) (lf 882806692101259286) (lf 7315742797) (lf 7315742797)) (lf 3285391)) (node (node (lf 22542605918217) (lf 123159932829786) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 1103489670777962516) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 882809992917844030) (lf 16712130743) (lf 16712130743)) (lf 17046790270))) (node (node (node (lf 112711552868493) (lf 8412616101106624823320) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578662) (lf 8265123235300205346880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130507971483648042) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 10671562903) (lf 1117015860944044072) (lf 10671562903) (lf 10671562903)) (node (lf 12953575601) (lf 9150593979034708475980) (lf 12953575601) (lf 12953575601)) (node (lf 7181475939) (lf 1130534362850115672) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 1843353) (lf 1116987273641803820) (lf 1843353) (lf 1843353)) (node (lf 58829979623499) (lf 16845832200) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114718383) (lf 8781623041275036631066) (lf 17114718383) (lf 17114718383)) (lf 3391869)) (node (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 138001058545686) (lf 14698569875) (lf 14698569875)) (node (lf 9445854497302812229816) (lf 999917876880851032) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 981896878281670732)))) (node (node (node (node (lf 1335443) (lf 1144034160575987723) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 1103492969715548186) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1720444884563509310)) (node (node (lf 927837191354318986) (lf 11543085096) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261814) (lf 8412634141893413404744) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 1103500667773452336) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 972878684850667668) (lf 9371765739143089799212) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 122058139484168) (lf 65428391780391) (lf 65428391780391)) (lf 3490139)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 765703201487142950) (lf 2007251) (lf 2007251)) (lf 1138728))) (node (node (node (lf 13221601413) (lf 8264916047727113371672) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 8486511180285328752694) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 1103492970386636836) (lf 53332287332377) (lf 53332287332377)) (lf 2105537)) (node (node (lf 5570224147) (lf 15033172008) (lf 5570224147) (lf 5570224147)) (node (lf 4362592311) (lf 8486511190180933402696) (lf 4362592311) (lf 4362592311)) (node (lf 12913288357382577569822) (lf 134706147819630) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211569)) (node (node (lf 1548437) (lf 9371846803936382615596) (lf 1548437) (lf 1548437)) (node (lf 125908377247941) (lf 9371972933313251541088) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040037) (lf 972878683977744396) (lf 2040037) (lf 2040037)) (lf 3539301)) (node (node (lf 88858040197222780681601030) (lf 125358016593996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1103466581033435156) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 972878685991010346) (lf 2040053) (lf 2040053)) (lf 14630871130))) (node (node (node (lf 352267) (lf 139648178307096) (lf 352267) (lf 352267)) (node (lf 12953460909) (lf 8265060184905422045248) (lf 12953460909) (lf 12953460909)) (node (lf 14564270233) (lf 1103492970520854566) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 14295441557) (lf 954875276826345512) (lf 14295441557) (lf 14295441557)) (node (lf 1144019871287591070) (lf 8486457149184428113996) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843297) (lf 134703731048522) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 1826975) (lf 981879283881033772) (lf 1826975) (lf 1826975)) (node (lf 1646665) (lf 137998641561608) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 972859988790345750) (lf 7315497005) (lf 7315497005)) (lf 3473779)) (node (node (lf 1333088032240467976) (lf 136354072559706) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396644407632502259728) (lf 1103500665894404116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023655) (lf 999903583229689918) (lf 2023655) (lf 2023655)) (lf 1026920777309929483))) (node (node (node (lf 7527046280383705464964) (lf 7822338305145354944536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091735) (lf 8412724209487914467392) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 1130514568553513002) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227925)) (node (node (lf 819742003801809042) (lf 105564659515436) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12953526449) (lf 1035940071595622476) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 101165136265224) (lf 15369789603) (lf 15369789603)) (lf 3457357)) (node (node (lf 12953264273) (lf 109963377180726) (lf 12953264273) (lf 12953264273)) (node (lf 99740291233317385855918090) (lf 138001863180296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105583) (lf 7969741127546529169444) (lf 2105583) (lf 2105583)) (lf 3506557)) (node (node (lf 59926672416805) (lf 139654620758136) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734814781461) (lf 1130514567211335702) (lf 46734814781461) (lf 46734814781461)) (node (lf 208914994790492) (lf 972881979022901310) (lf 208914994790492) (lf 208914994790492)) (lf 1117004867103031372))))))
set_option maxRecDepth 524288 in
private def p29298 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39946304f0180923c02795c0ad01113ca63c286ca9e4f0c441db4f2581360b8a791c5fb1cc92e6e0fb8b9a9e4300ac0294f1f8bf216b42d1815d1db20a3c1714f1d8ee61992761cec304a1389e2cb85ff1c4e1d72756cead0c3d3c6e21a8cec9e073c0c3504f198cde1dc43314f17814a07f41284f158ce60222789c18303e53c460c481c09e1f007c0f94f0d82fa1372763c0651d8d3c2e7328c208003014c00080e89e1318042c246bf8cca1dcc35f4f078ec21a1a782c6871e071d843394f01811219cc324868701e11b0e044867704a6192e32586c29dff3bfc613815517c93bfe0a6815118153bf602e805f18293bee05680a917093be62b1890c9def1dc43414ed780923b5a760c0531983022476086568d2f1d5c34b4c8f991e076c5bb4ca7832607ca5abc5f905e209f416d40d381a63b7c65340d396ae034c3028245042608ec76c8cc09deb087c02585f901123b1433982e50c920b6c3508271037d2d5e0ae8b568f331e6434e4ebf9d7e33c2777c14d01d13ae611f828e96af3ae41388eef01a6083c6538b8f0152011c1058c8b043a17e45ab82df047e04f46378be303b23b24015869d0c86195c0298cc1020609fc6064ef3849e39840df4ef18ee21a72777c0d31ddb3b7c7744eeb8ee61a4a774c6051dcf085410c806704763b8a772c2191dc706340f94ee18ee619c276fc15d0bf208d476ec2f705bd034e0698cc083d307a433b40d381a63b6276dc08d04c93b662fc815d05e60b7a76bc0bd1dab022433986490d0e03aa765c1631d55034e2fc80d31d953b4606080fe81a706d464580d3046a329c0fb8c4d03f22ee411f8c6f013209c413f8c0d007a06ac00f8eab027a3b42769c6890eae1a8a768cc29017a05340258be3171e040c01581d9015239260748053115b1a0c3ccc7710cad193e3b9867c81a722b466082f1194e0574069864f0bf206b462681d518de1e6413e82e2915b05742fc82df0f33034c327823f046a31bc65381d5035a31320dac06703690de60348e4883d306fc0f3c64b0d49034e2fd88a701a605ac0b18cf9185211dc75d40d3915a1e6c0da8c8b03ce07a4327890b0aaa13dc3cb87990bf6229c2fc88b101a60af45ab82db05be09c411f823518de329c0df86a10c9219cc1bc808901522e3a1bccebd06f218842a58ecf8f0e1d363bc874c9d9b1a94044864b0ced3b1e2fd8ec6836b08ec0f740d381a630a40a68c0d1d9a33020d6c1ad002a06d2766c5f904fe3b2e17982da81a7052c04180810bf60194096812f026202d40648be317723034018806d0cce192433f80d302062e3a764c189037d3b1e064812c9d8b093c761c0890d7a3b063b8866e9d7f17ec056824f0d7a190c337808907763aea75ec5fb07823aee7328ce89d7317e416d8b5785e63302327c64f16ae17d46604eb7847e19560c581cc8c9f19542fc897b12ee0af4299897309f2173429087450c9e1e2430e465596ae10e42fc82bd1d6619542e4853312e9195615e8b5708723acc2fc89790bce1d8c32a87410a6625d427c85209d67171c748861c96af2d5c29f8eb312ed3ad600b802303553ace5ab85f912f614cc4b985cd09f23acc3c4864f0e8a1482759c5f912f60af430e4eb18b9a3abe30e8ead8f0619543bac7750bfd3aae2fd8ea980ca04b25abc2bd16ae17e470c89791d5224fc29b897509f217242f487630caa1d042904ea98bf233dc2268441108e39fc4ac4e198b8e3862753c5ab0b463a961ae82dd879a10da16dc2dd01320b6a751c5f9048615f4750c09b05bd3a7e318856f0c513a762f1829501f209ac14646c98b860cd425584168ca7194c36441978b86114c2fb4195832a065c2da465182f2027a2f5c4090e2a17ac328876c9d231e0c32a8e909d3703e41474e9980ea0eda326c5ff0c9a1dda74bc31b076d3a562e485e69d27171c30f4e759cea1b2a748c7630bcd3a3e2eb85bf0c760a5c2fb464d8c9a1cb427346e589ce1cc432886e505d13a360c880249d17195436f4e898b9e187a743c6550dbe0ba2742c2e904f23a0e36f86c58f0a1b12740c4e50e1e1de43964e7f8b860fa422a84ad01be106273ec64f0dc539ee25686128e231da43884e798bf2174c31446d38e3e1ccc3694e778e1a1c5e3c287169ceb1e143b14e7381660992738c26304b6027a717c5a90b3a38ba737c2b90c2539b611c81ec9cd71d9c3b4872e9cd3173c16282769ccf0c4c71d4e6580d20f1c189838e9cc70944730c69d0ee21af272fc5df06b939763ab86889cb70f1c72cc35d1caf149472ac52d0b69394e04b80249ca316ec2888e4f8bfe1ce43b4877a8323063c0c885b49c9b177c1e3835c9c9701a45c68e4987920e3a723c5f5023a11ba722c4a70765390e2d285af086d390608c846e8e471dc43914e3f894e0eda71ec5bf0ba617da71dc069078e0e2271ccb8108ee2e3271bc5ff05ce1ddc3bc86e09c6b172c22585ea9c6712bc15d86129c6316ac2cf8e2f857238b625786129c5712541bb85571c5311ec2ff87171c4f1e143ba4e25847a07ba711c5b90bd2142c710c7650e6f1de439b46b9840217fc35c875b0ef9387e25386129c3b12541bb84809c37124423e4e198bd2187470bc7631c2b1e143c14e138b72111c2f64e118b72172c2f54e0f87da0fbc0124e0d84d20afc15741d3832608e40e94e0b837a07722f3c5b90bcd) (ReplayFast.packedGroup 6 0x3dda647cf7b05d930b605882649127019c10381f0911b097c10a4755822e0a9a354c047014601b402a81dd9e6a199a0dbc23505bd046e026888d04f2323c462811b11261d5476380650c0a16b42d181311dda0a3414981b71eee085412282ff0466073429c81dd0d5a1aa437487690ede1b8c5e285eb15252f162dc8f64911b1d54026806502b23aac098801f0d991d560268ec7023622345f48f49118a09e42d685a3026204bc5e281031872216c0ba8173185a0a4c61d8f5b17361d5461a4c2d9dbe09f461a81d9185922360268279111a06ac647cec70b5a168c00f818b1d960a4a5e0c107020a2ef244ec24b05d9223603285fb0026056409647679cfa1aa23aac23304c9046e2fc811b13f917ae16182e6823723142f585b91eca1d9c3b486e303b6067c0268ec700ca09e40ac811b1d5604c400f86cd1e921d5417689a11dfe0bfc6384755809a01940cf815902623aac00f86cd121d17ae46281db009a3b1c13c85eb02351b363028219042e08c40f945eb809a3b1c13c85f913fa27ec743829713420bb4161859b8dc21b9c3bc86e90d9a1e3c158858f0c3d046e2d685a3051a3b7c647410f8f0e013e3bc86cc809b2d94027804d182e09e446285fb0b4617e42d581d91836304c7b98281183a2f940878c25086e04140af83cd1e1a1d52087c8c504f2013460b8c1b1ee630740ec8c1305022f940a982211e8e2f040ed8c110082011c02782710bf217d415382e5021e0b2444e86d700a21d8456a868708a203c405a80e4821f27ec2fd85c710b6277402885eb136611444e8404f9e8e2f0408b8c1a809b2d940268f57009a09e42d685a3009e0bfc146404f809a09e42d685a3009e0bfc145404d84f2166c76f810f0202013402785ad0b460a2c2fa82a6809f09e41408c1a809b23142cd8edf021e01340278101183a046c0238f4717823d6411980b304ca07d4446818109be13ac09e8c23184e2e5c1de83df00b601b4653c70b0dba19b2446cbe502a6024c0af8ca7184e305477e822704f209c42fd8e6518420f0404486710ce61dcc3b086b10d0e07ac00480f08237166c7a38bc1118a17e4028810f046a0b7c0b3816b184e306c08d888d054d043e7a38bc104f216b42d18c1d0eaa046c087828c8eab17e47bc459b984a1d547be859a8eab168c2fc85ab046a0b7c0b3816b086d166e6128f47178209e446286030b3616b42d185ab183a02cc3aa828b18263d640eb822b01820434608804101ca105c28b81ad036207d4107820703062e5c60a8efd014600a40f5806d0d6b1ad4335c7290cd51d56023827904663e0c7bf875500aa041460d828117c91d5632b87710eaa08cc7a38bc10c0a09942c08c23185208bc1df85690a3607340c58193027a085a7c1c029005a2e5c7c0cc111eeb02c410782649e8f09e413888c501a23dd40808c1b022204745f28b65184a01240158f73183a054c7a386830ee2195c7be80551eff02ac6114f7d86ce308a7b9c27d1dbe3dca7bacc1b1eea2d927bdcf630dc53dd67ba82790bf227f44d0885b0586040c60e827f17c93de644e82c310d93dd67ba8b649eef064c11c81f29eeb09e460d88c510b6040c5f2828105fe3dce60981d9182d3dc601e81489edf08cc0e54f6d8bd23dae2ff87650ef21dda355c75b0d553da62d185ab0222047421b4279931a09e42fc82c713f917ae2dc83e5088a124c2f54f679cd6139a13cc27913193d962e385e88e331de438c427991263d9c4fd82791eca1b1a13cc2690b9e09e40738e871d123d943c34e878bf627742d185ab096212d474389e69ecf173c2dc85e90eca3d963bc86cd17ed224e2fc89fc911b12c42fd85a30bf216ac44e888d096a224c743c459086d1b2e74386ca9ec71da43b34f618cee02227afcc1d1d8e2fe2387c7790e1d3d760f98c7694970b945254f5b8bf225e4161892e9e27012c76481bf1e2630527accc1d0b5a168c1498a4a9eaf0bc460d4a4b8bf2292c15f82c71529292e2fc8a4b0586283a7aac2e71d173a2c3654f53998a0f0c6674f4980ca3d227a8c16305c53d260f881ef003e02647554eff83c60bfc0988b9b174207ec61a4ec782c23b1a71cc02900562e9409b8bd497ef09a416382b08f071e143c18e928cfb19f43b98658914f30542a48c208f2f3d147a48bf70f2e315c0ec8b768f3738e45b24797836a05742d185ad0bf2090c1718f4917ee0a3c7638efd1ea20b7c17285fb1162229c3cd87970ca20ee41e583d109723b140568ced19c211dc61144b9824612e46134bf7848617e40ae82e31e9206d4143852b0afa07341dc83d1003e3b2c77e8eff0bf20b8c14382df05ca2fdc0248c75196a087405686c29ea3087410f8c4e9e9f0f047964f4d81863b2a7a5c52b0af93d267a282431db13c46294857c9deb059c7a44e638486087c02585f903123bd41dc857d0a36398c7884f4984fe03fa7a3c0e9017a02dc5e04f45848a3c22618c1eb01123b8435846af8ee21aba5cdcc3117362e7a7a0c5fb0c93399463f46438096088c04486730c921a8433786430d7a3d027a1c067047607bc0f981f503063bd27a0c5f91d9209c416d82e504a93cfe3b086a09e7b2fbc5e68b6f1e77040c0744f39815202945ad4f3783aa07645b44c3183fa07e46184f358ec2196a799c5fb1cca2e02790c04b03b23c82798c04901d53cbe2fd83c31e5b)) (q (ReplayFast.packedGroup 6 0x3e4e76f8ca49f1f01741558c8900ce3ddc11e8f8f03e631b46738183031a08ac62481d719da011c2fc80ab07761b0c28d83cf0af93de60048075013d07a60f480889ee711dc091805d05563dcc0338f77047a07cc0c1818d1ef23e3e033823d03e6008c2fd83cb071d3de602385f919c2318462083cf01560ef411581d70afa146c3614f5d8112075c0168efd8ce63cd402b400982b23bf40558c2302ba3bf405580091e270aac663400980123bf40558e7d19053bf6004809b013217ec77e8e6514963c4a77ec159001239f477e814b013602640238f8f02b605740af8f811ef2022433887730d2604947ae8125017a3e461558bf88cf319e40444f8f801239f40ae815f1eea0aac7b94f85981611dc5ff4f83981a0f0c5ff4f7f9cfa292c7bf4f819f02089c1148a4b199d3e0673e8c77149631d27bfcf410786322a78fcc751e3d3de604d80990bf6292c75e8f850d493aee2fd8eba9eeb17ec6668e6508ee33127b9cf4108ee32227aec0bd17dd3c7e63b8229199d12fe30c84be9e27002473e81591d9b046c75fc8a718510e062a4838098eb089c7c14c3584e2072a618cb571979306e79a8706949717e47a54a138cde0222468cf87044231da004c15b00111f662fd83c11e151b6e36d822d045e316a36dcc6f0456333a352ce6519cd19ae0fa82508387195c7ca400982be00240ac814b0132024c0238be517da302c02e81c31ee61a945f781f3004606345f481d70cd6303411686db0d8602a40518f7917e51b6e04d85a30b56146c36cc35d0daf0dc421b466b801205645f2815f1816024c04d80990d4a2fbc0f98bed031a2fa40eb8f73038601740a580470bf215f428d86d90d8608ac33546c39d9a0702352c00902be302c7b98bed038605645f2805d0296026c04c80470bf208943618c0d0afa146c36b81c10d4a1ca433b80890db302ac60146d783b216045f946c38012057c605815917ca02642fd85f91e462ffc23b8549166e1864335cf1f17f10b260058124838702640498183031207cc5f740098b5a168c07386c30012234415e829303860b22259c14b1f010b2613a86db059202f4115814b008e057c2598a13030a3e42259c66b1949070e361800911a209d407385ad0b460af414986db059208ac02380a9038612cc0af8cf900ba08ac3f1814b0136026404985fb03e607bc01181f5071e3b141e18ce68967011c11582750db602a40e182c900ba05640a58099012612cc30c83c50db112ce75f8f5b03ea07ba0e1c09b013217e42be851b1cc2070a164c22b02b2052c04c809309663c4c34e86a10ee21d8435e86d7059218646148581182e02a412a46db84ea08ac0ac814b0136011c0ec81d7149612cc60d8c1718220bfc4498f7f0fb21b6c60a4a4b83ae076413a815f1496284e04c85f9055630d446a82ff14fa284c25a81711411235663a88931871234636180e702b202640af88d11f1e307402e88d503b2075c6558c9305fe30c246acf8f01ce02640af88d1001205bc0ac88d518393c9e2a48c7691ab17ec7328cc508ee2352730ce6104a900260af80089863052c0468099008e3d746498c3b04ca224c7ba85811e4e07d463b8ba5199e089405183c51861002607380090b5a168c7c782931f253e561ae835f00ad3e4e65582e501ce168c2d584371ed217d41504f919f0206fa7c7c0e701323c7a7c0c6a50e521a2c07848d19e3e3332004c6c301ce05642d685a3057a09d414980090966057c52588d09efb063410c466b80ba08ac04c8093008e0aac64481f303de3d1c0c181f5176a06fc051802900da19ac35248d18bf20b0c4684a4b83b2075c6528c4911261f8e1558c888967057c6134009949609d47be822b05ca056404d80990bf212cc00486191e2230a2004c5f90fc605640a580470c0617ec7328c2107820ddc5168f8f01123c0433980090ec21a840df8f8107653e3e0ac8f7e89673df40a585fb0bf2017405e8477058605c452184b31e0202ac796ce6519c11b0e0738159013217ec2d685a318263c7c0af829318b631b43618f2d1e9f0afc7be46c382be31b47a7809901ce3c7c62d85ad0b460a4c0ac8c1300ba052c04d8093008e17ec7c78c4f03e607bc01181f5071e318423b8a7d04be314c05482210d8529f62fd85f9140e0b1c53e4f8f8132039c78f8c5b02b20aac6094f2d88ee3cb27c6c21f04a93e2e02381d7005a014a7c4cf350d8133060fa8f8880b3330402c4f5d8132024c0c181891eb93e26014806c989b322c4498c4c9f03056404c81d903ae3e0460b46498bf6017c03086489f0f089c10e8c929f0b026c04c85f907863d2c67c4f4f8bf63d3a7c1c22f1915392603e82168003011c00087290d4a06fc00480031c910006023865f0d16000275ec3c51d793c0e78181c29efb17ec2fc82c314751b6604482c90cea1d5c36c4f27912631dc04d80990126180c2fd8f750b02333c2a48cc5071a3c9c1c74f799e8e2e527b9c5fb078239945ff4f65992609d45f94ee1801e02247708644986b30d46388ee380ce3b8a36dc1890db60b2415586190b0230a236dc5f90dae1b6c3b087290d4219dc0e280890a360f1475e82370af93d6e7ad8c28912706344494f5b8556322a377c7610ddd3d660d681b11eaf063410a4f4780c608240f74f0d9e32022277fc03d041606340d54e8798e20aac6494e7d80ce) (ReplayFast.packedGroup 6 0x17ec0068005199a05447328cc50b021b6c62080890ce21dcc34986f701de0e02006c5fb077a0eec3524005800a016400485fb0bf2160436d800d18da31bc30c88210556313c1188c30801b17ec732805d029e011c04481c306ce003415586750eae1c9c33887730dee053c02c805d198223ea006c35f00ba053c02380890cea1d5c39386730ec21a8402c85fb0bf20c1c006835d0a360aac0e286c3049e23ec163805103ae12fc44788d519ea045460541c383860aac2fd8e650cea1d5c39386710ee61bdc0a7805900ba00242fc88fb176a186425e8abb09c61ac47a08c8706f60db41c98c7a8d6308c403381ef0593098404f400580b2017402385fb0bf2025c04e83b9059233345a981511cca0f3c66286db1882022433786710ee21dcc33186b10dee0e04002800d06160c346678c77055a152459b81eb06fe185c2af83951c4d333e13981ef174a07d41cc807087030e041bd8c77073209cc5d24cc18c0617ec2fc8bb50c3212f41ea837b15e23d0413983b2976b339c644837b04e60e645da42c9808e01641e783b900ba053c36d80890c8619d43ab872719820b241b3814f0772093c25f8c0b085a33d2660c14f077231b425f8c6e8593070c2fd8e650cea1d5c39386710ee61bdc1648643855623ea164c14f0772027404b805900ba12fc7ae8ce7070232220e1c6710ee61a4c0a780ef80b20174164405981de333c2fc8cc100b23d1c7ba823f1e963c2202cc059038612c47c98f531e8e01742fd8c65193a31a40ec8e65029a33841e186431e86320a7a3c05901de3d1a7a9cf930ac203bc2fd8f851cca3d4a7c9ccc101de31047b98f7581de331c02cccc100b21a74784805904663b7c0778cc100b21a7462083bf1f023dd202cc0ef0c02016462083bf1f0a3b7c2c24f858db63dd60e180ef00ba011c665c435084a2fe466580bd029a041476a4059998217e402c821b1e2101660778cc10b0217ec7b980591cca0eec6624f738bf2090c7884059838603bc02e804718b6324c0ec8435084a2fe4665814d020a0d9c02c4f479dbe331a78dc5fb19d301a41c74cc1879a070a077c0ef0152028c0558c9d194b0aac6524cbd8466027a652cbaf04e6320a650c0690bf60e3c188838d0466027c0588e3e81df0aac077469d8bf21a72626c047189a109405e80eb020a33da634cf1b1805313621a8c0c849f053c02e824e96ab0f4467840ef9e462d5407783bf07863382077cb55045e053c0e1805d008e022433987610d0e03bc73e8be9886a2fbc05e842501d6041464340ef96aa070c25c8c4d0386053c117805d008e022433987610d0e03bc335c047086a2fb405e842501d6041463440ef80ce08bc02380890ce61d84343866f0ee21af415e8435084a03bc0ec8be90cd607c25f4c6730ec21a8433787710cae011c0118183031a07040df851b04ea3a9c5f4835f1ee903be0238f6519422fcc08280ee98a702bc04f4c4d80ce070c004823118930f34618c0b3013d12e6117805d029e313c21a84b896ab070c28f8ce916aa0eec6784b559916019c7bb8c6f057a1b6c0a7805d086a093c60648fb8ce61d84350866f0ee2195c64580671eee31bc15e86db0012011c626823103ae06147c581f3037e040400f827104ea03fc606451f8bf20f4428f869d84823d2a28fc3d1029e160428e8435084a11e46278c8718e22fbc08281d904ea000228ec2210456314a25cc24f17dd11e62fc823d1e21093e05e82751e01070e2fd8e650386093c0558cec84e708c47a3424f9ee6070c67c8ce7078609cc666824f1912152423c8c6d18623c2223ccf73038633e41278c8900ba04842fc8479194a076447d84b90c8511e600485f9046a32f416f424f8012011c2fc80671eee08ec0da8c6d03e60b8c16f81f5045a060c0c6827105ca31240eb81bf0d3a1dc435e824f1f2509ce0e182731cfa1f8a139c1c30fc6070c6368f7319f20f0c02e814f008e08bc044847508f2330465281d900ce08bc04486730ec21a845aa8ec303ea07c40c1818d0d8606fc624851f0a3a09cc0ff8e269983019c33787710cc6070c02e82311e8e07bc6608bb496af2d5c65a4f75805a015a667c0a90156331c76f8c9c99630c4405883b6838717ec73281c29883034c6674677805201c22b6c0890cee1ca43ac856c83873dcc23b8ce91d7a054402e8ce10156070c6208c7f0556331411f823518c232640ec8642988318041188584838711dc67080ab1ee633a475e815100ba32c40e18c7f0556331476f8f088387011c0338f7703e631840118183031a08b4620808903ae00b433786c30ee2146c0e14cb188ee33840558f7319d23af40a8805d0012011c2fc8f8518fe08a404486730ec21a841558f7505c60b7c1388f9518c209f46584f95808e3b240ec8cb105e232627c2c0971ee611dc6748ebd02a2017400480470bf23ddc0f98c61003e060c0c6822d188202240eb802d0cde19cc3b887610cae1a8402981bf020209c407f82e31f0a09d46624e6183b239827c7c073043139867308ec8997b0bc465e4f5d808e3ddc0f98c6d031a08ac7ae8c48974302a40518ba09dfb3bf40444f798ee21c0c1ed4f7382463dcc7bc82431f1e33327bccf8f199a3b6465e4f739ee63de41218f749ef33e5403485fb07960e34301838f06223de41db4f9783ee1e5a7cacf7308ee33141218ed91961))) (q (q (ReplayFast.packedGroup 6 0x1423c8c150236018460b81d90152011c0438c270fb20e321c7c13117410e36044866f0ee21af40f28250861b3e1c4688c70850f0c346328c0317ba32740818f2081df001408d85fb0b020a1c62080ef0a920e067328cc481df0a1c077823118ed0a1e2c080090c0617ec14384bf1cfa08cc1c0856700d20e341c78cb1197912fe2fd8e650b021b6c14380050236002402385fb0b5a168c32180651d8e04b41c08293004202d40618231097e19ac350854918c22ffc5ec8189084a09d4015810319ca03b434186890ee21d5c33d86a301aa0714202851b0a3e334a350cec718fe2fbc0a986a08cd7011c6068be3191631bc0a982750056040c0c484250cd633dc34186890ee21d5c33d86a301aa0714202851b19ba147e1b7835c897f08c47638005023617e404384bf0d423d0428f8c6117fe186413a81e504b2247a350c5fb00ca002409680c3016a3b1c002811b008e01841e18549189e2f345f7810304ea03a434487570cea02240518131173d12fe00280870bf60194004812d018602d47638047191633e4335805f1d7a1a243ab8675097e0222321c0090d62159a25fc0a3097d159e0028ecc850f160400285670c86021c1438e7d18ea39f43508ec70bf6025c004812d003e02d41dc8f6f04e20c346018c8300be3c02350c00518450a1e00285670c86021c04e80970b0200242fd86db18463b1c096801f016a030c0f98e65061a0a1a321c09d012e001408d80090bf62d541e48c2319c204b42a4801f03e6320a2b3c09d012e160400280090bf60f3404385671cfa31d43218693825a007c29781cc8acf00141e680870b021b6c055809d012e00242fd86431d8e04b400f80b5018607cc73282878772001408d8047050e017c04486730ec21a1c335854918c22ffc2b38bd88cd7011c6068be30ace31ba143c3b9013a025c0238287189e2fbc030827501123c1479e464381560ee404e8097000a046c02385fb185239944538c21112609cc0f7806118222e5c0fa8089005a0e6478c80708acf09d479d44bf82622ee21c0c06518610c3600280a301562ebc0988c2281df001400485fb183a31dc03280ee850f001400485fb184231fc077cf0f0259021e0a9815718163b1c613405981123de43374005800a02a40558c9d1dbe001405580a3015232746528cc6800b12fc00280ef050e0e0418683b9010e016402e85fb193a1a7463281d91cc60794476430d861a32721c0c5670701185e7a78a7c87030e0425f451f8bf61a9225fc28701de17ec67883c31e590e06143838118ee3d041e0851f19110e061dc8478850f00141438f08861b320c11d8380850f0c3425f80ef001217e412182e30c2e0874321827100ba31941438c03017a05347804643897e185c10e80090bf20c3412182e304e20b7c17280471cc1185e1868243097e03bc1c0c0090bf20b8c13882df05ca011c64180671eee06d40f98c6503ea060c0ec821f1de50c36077830d000a3c241c0856781de3c4a1c0c4bf01de31946418cc70456019c11e81f303de053c0c181f5070112fe0778005193903be2fd80ef07720efc1dd800d1d763dcc7328cc50556147a077c0050c0203bc2c2438180ba011c04486730ec21a8402c81d91d8a06fc1388f4e81df03bc185c3cf1ee503be07783cf0d3903be077814f029a0c2a077c381079e016402e80470bf617e40778c5b1cca11e40ec821f198a31dc04486710a521dcc2be86f7012a023c76181f503f207dc5d28c3b007a01fc1c881e506fd03be155838104420f3c23c80ef0a520d7c1b1835d061e31ea1c0c005079e11e474340ef80ba011c04486730ec21a8433787710d7a195c6278c7703b2015c00181bf057e0952002c009000a08cc07783b907023dfc5258ebd055631041e185fb0bf233b46708ca109b90e061dc83bf07761a7475d40ef81de00145ab8380872b022425e8670870303bc002830d9cfa331c1558c8281df03bc0a7814d1dbe0c2e2b3843517f103be76f830d000a08cc02c805d0012011c2fd8f81011219cc3b0868706161a741c08c41199a399462480ef19890e0673e87e30556011c5f4430b80ba011c186800504663e0404486710ee61bdc73e80590bf617e42c0838116a631dc6208e65061633121c0c30d000a08cc73e8059024200242fd85f90166027c41086191eb50c3676f830d079a159a186c0051cfa0f3c78f805900ba011c2fd85f9011219c43b986f7097e2d4c63b8c411cca0f346628ccd061715241c08b3706fe0c2c18682ad0c2e0e541cb8e26897f001473e83cf1e3e017402380890cea1d5c39380590c8612fc15583cd1911159e0a781511999001676f800489733c0c044424f844a3b22077c5fb00ce3c9c40e4005800a331c00280590bf616b42d185f901de093c2c08e65086a0a4c7c18cf11e5e09d451d8567146d093e2fd85811d7a33e41e186a481df053c02e804701de160436d80890ce61d84343866b01de00142c086db0962093c63440ef829e017402380050b021b6c04486750eae1c9c0778ced029e016425f40ef829e017402386430111001625c80ef000a017402385810db6332a25ec7730ded03be07784b9877e0eec2c08eba81df053c002805d0012011c07785810db6022433987610d0e31343358435049e3e4435884b88387019c118809e822b01a41c640ef879a001602c805d008e) (ReplayFast.packedGroup 6 0x3a0c1734b3789221b6255dc2291e2929f631a86288d3712ac30941a5830e07ac34d81a48d9311441f486c894970aec10b4a3b8c9e035235ac02901461ad251bc3a300dd284e01181b08423084430942f585ea0a9a48fc023069523ee20280d4914f229c16c48ed8c4a0b6a46ac2ad1c4d23460c881b291633cd402b44ef89de184a456c30f06b91de605483670ef1229e1218626911f176c313482182ce3b4240ec14d017a3cc23f1c6e70bfd1f66187836f06991e6e38b847a8f0b0c3c1a646b580da1ad40f547818bfe1dfe37382e88efb054437a477b80a622b43614779877e0f6a3bbc62f1c791dce31985db098e189a359cef71e611a6e34d86b28ee3050430947698df61cc4272469f8d3e1d8678e806c8ebf178c14942918bc60a2a144c2890b4e0a423aec02900d91d6e05e80f08973012c25c47599c9a10da3abc3131cb51aa602d86a88cef016c33b475180021e6a3a2c5fb1c95015e023805680a7011c0294055808e0152286c5bb0a19143e2dd850e837f012c0df407180b601c20f5c05f03d5049602e812480db016c036437d80c20df20e2c04b0389070602581c081e3012407840ed809203b2074c04901d10dee030837a86ff01841bf406f80b601ba205c5bd081510262de84088bd316e42f445ed8b7217b2203c5bd080d14462dd85108a1316ec284450b8b76142a39cc7690e891a3e3b4868e8e671da439c46f78ef21bda37ec7790df91ade3bc86b6801f1d84007469b8ec21a6a33fc7610cfd1bd63b88a128dd31dc437a46e78dd21b9a36ac6e90da91aee37486ba8d5b1ba435647318e661cc238fc7330e3d1c5639987148e031ccc380474b8eb61d423a3c75b0e8d1bfe3ad86fe8de71d6c379473b8eb61cea323c7850c8d1d063c2874a8e571e143a046dd8dba1caa385c6dd0e151bc636e86f08e531ca43ac47278eae1c9a322c7730c891bb63b986ec8bff1e042ff46fb8efe17fa37bc7770bfd1b6e3be85fe8db31dec2ff45978ebe165a323c75d0b2d003e323800e8c8b1914007424f8096093a361c0bd00923bba0cbc5d5032d1af62fc8e9e8d63019c736438980d20e2203fc06300fd0e2e034838a83e7019c0f941ed80ce07b20f7c06703dd07c603381f08c5b17e431646298bf218a2313c5f90c4d18ae2fc862a8833170c20c44878bf6121a244c5fb0911122e2fd848a890b17ec24245198b82146220fc5c3083d106e2e1841a882f170c20b441d8b8610722fbc5bf0bed12362fd848c810f053c04346a580023cca351c001171d1a860008b8c8d3b00045c4469380022e12348c00117011a260008b7e8d0f00045b6468380022da2340c00116c519d60008b5e8ce700045ad46718c66184a337c15b022203fa335c15b02163b4232dc65b0ec21b0412a466581523c82321c2b70425185e2bf86128acf0754128452b89ba0fc4245430d8dba1bea13ccedf0099046e3b88690809b09e4026800117022dec030812f02623b1c0008b7316c63ce45ad8b5f044201240a98031061a01b433287730ce2046c5c2430d800207d40fc8f4916dd09e613c8233009a01942fd81590d2509e60268ec70b5a168c149800116f604c409082791d8e0c3428ec00116ed0c3617f86170002180c5b68b8116c609d41bb83b3061a280a026c38d01d60aac02644bf831612ce120852b0399013602684799cfa00221c7c15b013d022604486750eae1c9c25d404d809a0e360008b648703019c712404d809a03aa077c23d0af90136077804d1e110c362fc82c31459060e03386051dca07ba077c30d009a03bc033823d03e606340c1851d0bf2026c2be851b0616056c0008b6d1e6e2d8c02581c1017a09d4259430d8c0a01340778067047a07bc0f9818d043202bc1e7809e861700045b9428781060022139c435052504b633a808882370eec79540ef80020aac5b740eb80022dea026c00116ca00045bd805d0b020134033823103de07d41398893029e00045c08001171e0f0c5b6804b00022db45c28b6916b608ac0198399014e3c34038404d801216040418ebf0099020e00082ab16f500260008b6e800b1d5c3404001800a3c241858000800b3b7c000c5fb00020e0400280011ebe30742fd8065001204b40618bd5020602d400f80ef071e046c030808318b639f463b830d0a923104120828701d6055466683d10d3903ae02380eb01110a1e1dc869c81d7011c33987610d0e30d4074408380c200140008f5f183a17ec0328009025a030c5ea810301de0e3c71c8c931e4219643b98665198e04c45d2839900dd00062fd8e65000203bc7844001879e1a741e780ef000a00242fd800100ca3b1c09680c3071a08f4075808302a6055c0438bf3177a2fbc212802b0262301c5ca8c69178207e41b386a881d703bc1e7800100ca3b1c004838f0bf604b4061838d047a02d428e804708f2313c5f68bc918c2017c08180eb0d061a243b887570cae19d4143808888f30f3c2fd85f9001211e426e80ef00020194763838f025a0e3411e80b50042004c00f851d0c0a14a425f81d906ba1504098817d042a06bc5cd88a1058622c225fcc991eca2fcc0308f0107763272143c0ef07760a1a23cc0ef079e00040328ec7001217ec09680210a52168c2d586d8871b17e478840018a3a001460b8c21182602a40ec838d086a10945f28c2502a609d40828000871b)) (q (ReplayFast.packedGroup 6 0x1212781c3210a1119fe0ae867e8a1f152c767861a87ff16441ff850e9de71c0439e4eef8db61bfc1d44ee5892212d423d4ed5857601f410a4ecd8aba068c12582049b7b366c6d485491b611ff63f1821184221ff43e846bd8bb21af2608c4970b7a09a41638e62904f1ccc3674813834614423fec097003a14e42a1835c8f6301a4032879389461222171c4591d75084610882e30f461e4c3d847f9894e34123d8c7b102ea05f403480670ffa12bc25187f91026209c0f283771b79202e38a84068ffb0ae43f0c0630032004403280e502911e4e3d182e30f261ec625682b918211e4e3d88793091e125c24887e110091e4e26f81750f2610f43fe47938f26156440547fd8b7201a40318e110eca1bdc2af87fd1d9312bc1d94e358abe1ff26dcc45f086d1f6e24e87da9823170c6084d878aae1ea26c0c0630022019c00d81b1042d35f603180670429352e23184168fc70adc3f14c6d894a31b2108c2111d891f262dc82c71c311e7e3cf81a30f91341603480630765201e27b850a8fb701a403284c309110b8e04a809300d217e4171804c8f2716e43c987db100e3dac71a47fd8ab21ff2108c3a1012a01a4031801100ce006c2df863b03960ae417f82f3009a1ec43cf821103561e8c68287cd03ca184c25784a30f721efc1bb8d3703fa36e2682c0671a09084617982ff0572019c1084d2986ee152a682cd291a960aac6be8d0503b2361a6a5cd811a9609d46bc4ec787ca10222a7c1e50a9d360e0348065093e3b1a6b2c4990db1358e1bb8d829a53018c03380651a52358c0fc8d649d8f0fac2454ec582ea0a8a75fc06300ce085a75ec011003606aa742c02900a535be31a862a911b1184417c6371d7520365cb82168da31d2c36847ed8db61cec28447eb842e1f96008801b03611f8e031806711191236034806507e2134424647e180d201943eec3f1091519be014805503ba19da1d0c019012603fc073811302220e843378019012603fc04a817505b119be0ba87e11cfe1f7433787e5087a05dc3f547dd9cfe1f6c21e81770fb91f8603380650f5735bc6df82ab1bb919be2e58269057e3a121d0c019012603fc0888113012a0e8430582bb05720b640338ebb0fc21fb43d582bf1b76079441743a18032024c07f81131cfe0254034806300ca05d4335866f05b20524304848f095e3aec3ff87e1101a1fb42de82bf1a72376417483a10fc53aee2ea85f69d6331fc2034e9f8b722f52743c5d508c218ec2fb42398472064c0e6465584661952741c03f00fd236e47188df0642236a736c5590ac63ac2731c55903ca1dd479482ae9cc3181c300819b8332066c2da451f861e147a72dc0b305fe0992726c38b19d212845ff4e4b8b9a187271ec0b31c73057404f4e278166057c04f4e259bca0d8c6f84e1782ba08d417b82d88f071e0c3b14e039c4217a218bc3f308660c5c2da4d5d89ee143a67cc32106ee380a67bc29d0bed33d6014839900dd33c623b837a97730d9c1b18d5c86ff01040724123846a0992003c3c30a9208a4053839900de198c374837d06fe001c0918bb899db1cc437d4ce781560eec66948fb806e23ea2b5c5490ad519fe033823b013d035633f80d499cb05145c2467d86ca101433e805499c308d416c467d8cfa035266ec0cd1d511d863b0865899a7012476a4ccf808a145c0d84ccd8c66189a665c5010bc216d2645c3c71915331e0b1823b05b13316227845706910a1e058807e8423084c10a814502620844143838c99830b1c7088e170c3d1c363868e150c3532c627a850a994b18ec3094ca1894a184a64ec4a5082d32661f58416990f16fc6434c93853617da645c31306b93226399874e86a301f410c4347868e005c1a84c878c6e184a641c03f07560c441a44c7f8e2a1bea63dc4b50922139a63bc49f07d6106263ac765182d2f662aa8bd898e31c3c39b85090b22101a637c49b064e0e9a636c3e9089e1062634c3eb0839319616182b298c3178c1464c5b87d2106a629c6db0e961542627c3e90831313619f8518989318f43094c3b8e3630d67b185e89853178c07c828c984f12c4243472d8e5a1392612c5e301f2115421b4c2387d23086256841688ff12d423f4bcd979a1cba2cac595056930762ac8550982f171c2f34c1584760b7a609c7650bcd304631f8612981b038c20e4c0b89fe13f40124c07887a3a5c2034c0387d612125ffc3f1090d0b2612c82c897f32fe43134bc189262f025fcc5770aea2fb25f9c577013d2fbe7bd82e897db05ec0b8809e97d3037c20c4be5857a0ba25f1c4d10c552f760c681ec97b3018402f8bc897ab3dac2f34bcd9ec6179a5e4c4f70aa12f061f28480977b08ec7a8462d8bb618b25dcc06107861bd25dac06318a52ebe00981aa974b12842454ba1822a33a41888e3e97373bdc3314b978b8206c2267c4cf172b0fc42424b8f8bb618a25c6c3f1093a13042424b89814e00d41d1807089df050409f84ee970b050c30941e980ba012c115814f03d1093e0eb824e8507131c278427b84f60a0c5c0c317062a16d25bfc4a7075d0bf618182fd0c252dee1f4841696ef15d43134b6f846a02cc5b74b73830a3e2c3cc81be96df0bdc1324b6d8bb618cc263862a96d300a41b183a300aa2d960ee806e96c70d9c02a8b5f8cc21c2c1ef4b5b82862d525abc16901fd2d562c1861296a7) (ReplayFast.packedGroup 6 0x428e21d8323080d2bc6249849b15e1428639986e2a13f01141a6509d895213c261acc3520dd426e2b185cd0c3542661f28eb0a12f0c9c63850958346388a83ad0750e26101a849c19f1c454246249849713ad2b9e249849b092e2b9a599c493092e2cca847c43d147924ae2ac892aa11b129c278508b89360e9a844c4f50b92388a843c5550ab2242a842c43d13c9420e2f0828ea1031b9c44e4eb18b7a3ac283fc3f120fb178c07c8436a0f727fc2b189f6a0cf419c4d24ef99df2244a83cc9eb0ac6279283bc5d30c4d3fde18c8ff6a0eb1cec78450738b9217a27fbd06b07153e9e2b085848e0316e47b643a7864e155c2de86fb0db23fdc3808733074e07ec7d350718db61d2c83749478aaa251a18cc023002e0c62835c09d012241aa837c4f90ac6152a836c5590aae240a57cc6d90e663f1a4a4caf90aba156c4a44af992d6157c57c49478ab2155c4a3506b84ca418a18cc31906223ef2834c5190a820d22833c563133d41962ab855515e531d66388c74a0c70f2c2c24c7f8ab63c9a629c55718a5102e63f840aa05f40bc4fe506186260f1c1c5505f9186232446285631c9541762aa86f69f2b0f947ca505b9c9e142a82cc2430b093cbe27b85551e5d395627d8e54a0ab17e482a5057a0ae2af42268890a0af111c2258876979b2f3427350558bb616d2829c02119d1303625583411819414615b8ca4a09f16e42dd89f0a09b0afc8084ff98c5e3fe2825c2c52021412600f802103e6027467450318132026c818504782c60b7a351c6a10d46186407550458042005c0724fff8b063ffa821c37f1d520522820c3371f052f262aa8bc8a07f323c2f34c07887a301c2f6503d854e30da81dc5cf058a187281cc16d013d301e25787650e1e301a81bc2c90b093e5627c85c91f291b4e3698bc0a06b1c5439e5033879608f4818c1f3004633a2807d00f0f1140be162898ca05b1d942f44c358b8e30d43a7502b8eca17b2629c4f918a53b961f28ee4987726644cb899b134626941f28ee50b8e30ea814c3f50b6939de1f28bc11cee101a813c0fb07ea033a812c0450361016605680589c4b389468e5023802e06c2810c5990c25407e21e840aa03b097410c4ca58b7e329280dc099030139ae73585ec8f071e0c2f3501989f2158c2a95017808a0eda80ac339076d404e3a5878b0c3940465f78e10a01f3d8c5e2500d8b7216f44e9500b82b2027a804c25f1f99401e37b90058eca2f12801c43b087a2b2a800c5c71c453ffe28b82189ffb3b8c10c4ffb8b763fda7fcc5d30c55043e087861c9fef155427b8c529feb171c5ea4f6b9ed617b27f9c29f196d3fc621d843d13693fbe21e843f10b93d460558f508df30f0c37c4fd588963cea660c5cf198136e61f88db89f4f15547ea403380663e9a786c5551e193c462e18f10946f029c51b4e3d846a38f223fc49108fd2da60538b688d5300a43544e198b7238626a5c4a51a950dee1dd837a9f0712bc7c14d5d8aaa35727f6c2c51d1119de05186768e8b00043a24f0b80ba17ec0308f0a9fc718d47f1459d8a4e1672171c63905c5361e2af8d869e4318c47904e8785363a1a73cc62f1cf13fae2288b7a9fd3118c2784fe789823ce27f2c46307d632727f1c2cf1e853f860d1855d19613f7e11981d08d4f1cdc3534fdd803e004c0d84a7d8bb629f27edc18b039d3f6617f8fca9faf13445ff4fd5864e357246cc327064623623b0c0290ec13f4e0c2822b037d3f461f584869f9f140c0124e918b8e3a427e6c63f0b090dee184839306f51ac62948f4e8327064c358476181461d840294fcb816606041328fc989520aec624459d8b4a16742d485af032a08cc0e64fc78ab61422793c5c909ea3c9c2f44fc589ea3e567ca85e89f873eac2374fc1895a10727dfc49307ca101a7dcc76509260f947dc4e919d22186a676cced09d13ef60d585189f7712bc1da4fb98e1e101a51dca3b0d093ede31886129e6302dc79842eb85d63dec2f64fab895a3eaa7dac11d054d3ece1618f9c9f6305f41534faf895a313a7d6c5af08393eae1f4841c9a1b087c1128d0c9f5312bc20e4fa783fa01c236ec76b0bd91a3625d86dd0d193e9637382e69f470e441ee46798cf21c2c1ee4fa1830a06fa7cfc1e51c193b6676c804c96e7075c5b94f9d8f062f127cdc3e919393e5e7cb80089d8f124c7634f9989562dea7cac6470ec53e4e27b85550a153e4627a85089f0f17043094f858b8e186a7c1c07d076d0e561ca837a9f030b0c7494ed7829a3b5a7bfc4a1174a04e41d94f798c7e39ba7bbc2c51bbd204e2ae88129eeb12447564f73892e101a68ac1d503ae34527b7cf8904a11bb637683289ecb18ec75d4f61858a3a247afc2e70f1f1b9c3c74f5d8946184a7adc62f032d3d4e0ec81d71b092036307880c8383061411681c0984330840724f5187b222c645887069ca7394c1ae4f4f879e0d727a5c63116ed3d1e18883889e87177431446f986fa15a439486f88eb705343ad4f41809205547b04f3d8906399a267c4a1070a133a79dcbef0bd93ce622b84f09e67131c319844f09e13cbe36d874b0a953cb609082b09e57073400d809e9e4f1d9439b85089e4315bc78cc5d90c4d3c4e2af83a49e230fa4787c5e30b693c0e2ad8f029e1b0c8c784c4f70a1136e607c85e31b723c126b7c5dd059e35ba782c3f11916)))) (q (q (q (ReplayFast.packedGroup 6 0x3b22885c0f90511043e161810f056528d68858a34a20b441452b8a7308762a12882d105088210f452951a595ae2ca421d8b48958b110421e8ac49eef2a5c52c844114e929ee1618eb2940f29ec8d24a05940a305c3b2870f1f7e1f245034dcf9b423d4c68941e99eee07a26cac04301c907a668f8ddf1b5e35c46e78d9501523d4c0c281e8940b1f245024a7b94f612d45424a2b947228ac51a8a1f0e3629028d7c0c5018e16d28d6c0910136060281cc173207146ae0ae82dea353128c2424e6984d206f473451a78b02084a8d2ca6714f629cc38d8a56a347468c8d2900f136a274c4e2871b13bd46964db89e1138e1c6c4ea51a393d23a444f551a1896a2c4455c8e0515dd467e2fa8de29c0b0f54702519d9336264c4cc8995132e12d438d4a918b922a42624c4a918910fde1fb8486a33717a45e29108a3330b1c4be5197a2f2403c5784e05863e10ec702500fa01e3e128cac073042942d615d807304ba0852578caf12169464e2e385bb1c0610048034383870639128c8c3b307072e841c18378a0eb26cc2269074a31f214422689a89077463c22084451075463e49a844d1079221e4438441088a21e2443caaf089a221a8c6c323214d462e4c984f71e0545fe4ee917f13850cd62548335083e462609e83b6a30f271c24a89e0a30b078c1ba8550a3070a9c147518189ee152a7d2c24b1f4945fe24a8bd485c308d41704f2786363c9a8bec4c71e410a0e3198282a283068c7284205a28208128bdc78f0c39324e31c846d192545e68bc8493092a2b8a8bccb1109362bba8bbc32706462a6a5fcc63317f145d62568418a2e716e48035171896a139a8b7c4f90a9943a62ac90069f9f125487445df8bbe16d4280c5011f9d45b62e59094a2cf16ec8b3516b90b639fc4e8509589ee155484a47838b8e1e0a8b4c6dd0a15459e2ae8ff49c43155471051658872313a8b1c451189d458635b86e0a2bf15742aa8976a2bb112c2f6515b994e0f628acc0ad07b5455e318862aa2ab18c431446dd8e761b728a9c6311e85201e40385eca2a302b41118ec292ab15742aa89549c43179c403ce21100d453e2bb86508f371e6c39a4b3381a2453258dcb3316352c4e24b849116251cbe399872ea29b114c62743a786ee0e9a8a5c4972161452606f846b0831404e8099144a28f158c496514589ee15328a1c2990bed450635d873ea27f125c2488b0aa27b125c24889c8a277068c4195139837a148a83ace7f10b5252621d9074928f251c4a45137886e0f3426e513580760392899c449156144c622189aca25f15842589076a25b158415e8e78a25716e47fa5081a10217fa61ac3c9022911ce2398c349d030dd418d83ae8e5b10ec396471b863e0f5421d8e811f7d1c4638d87111f7d44a601f814899db0f5467651278946321a892c31f1d61448e1258f60a24312bc643511f8932125c4dc511d8dee1e1c310511b87920e2a573c9431fe92b664b2900694532b9c56c472d87ca0c7c1ea8a291f7e0ddc38790ff0e5944661f28377087628a618f83d5080e0e9437f8712923b12c479049199232157c2ab891c923328a42ac8918a1ef43dc2af855712a943de5708559128141b683690f7121d445e0a490e1815e01fa3afc0f90ebd38761f28e1c95b3438424c849115b1438656d84951611250e87085570ab2250a4b2c9650aae15644a2496595ea157c4b25115896a249a887d10f10f5444e21e8441088a21d2888c5cb0b9228ca887c43f08862b0a886cb1b088e2aca885ca410876287a598c49709262cc2882d10514d944262e489f8a20f092c1734ff19fe226d44f4843b13a53fc68838ff1088e26a2883c9ad0882272a882c447149d22565178441143522262498a7690f7225443d843b1111440e1c283aea0f3279c4f589e920f23a4280fc497203d39de2498e769493171c2e585c914913ef6011801709fa3ef2880c447109943fe4fe84b513b943f622689aca1f712b406f81731d06052287cc3c9079641da87bc55f138543d624c8491137543ce0458093030143c60328063029143be0308ce6a1db05240578180a1d712544a250e98eea1c5c70e50e78b823eda872c33f06220e2a4bcc9790aae15644a6497992f2157c5834f1387aa3c4a871c44b088e39fc43e4ced889233b2582cb050aae15644a54b0592ee157c58250e192be157c5764f5f9ebe1872869c4ad21370fa48694473978a401c3b18e1508e6426a86fc191035543760908480961f125c2488b0e92e33c9c4b850db862238ea83bc62f20ed43662e48e9ea1af156c37d50d58aba3c9a574c49909222ba2869c453082d4346868849509222bda868cb3109322bba867ca3914f60b1459c50cd8bc2140c2da50cb937a12544eb410980a20422864c5b91ed5431e1ea84e4a18b431452f849514ed4316248849914b9430e71085e6a183068c45c50bf893e0fac20b8c770622010c1a5492b8aaa24aa85ec2c520961384174878f1d1142ee59f849915f942e624f83eb216f0114020841c961b092c71b4adf961a125456f4ecf8ac641bc7678e4aa16b2c4c24a8ae495bb155c2aa8adca167045471d83cb20120c62858c94f09222542857c5c91ed942b618d8e038aaa380c78450ab8aba1bda83ac32320e942a61918f0d1017202c39e4e99895e3a62853ce4f1e114296249849b13752cbe2498497165d) (ReplayFast.packedGroup 6 0x2a4e3738a118586441a502cb3111970b1c16188ca832703bc0c9833f1ae9064e0c9829f05b6145c077831b239a2c6c5988a05058636645088a8518222a4a502cff10f1a12c430c91c914092cc66dd8d8d03ee372a58dc9ff03ea0a7c01f831b16620d242578b1b158a3ee2598ca490bd21d942dc8517066235844bc8a9511d623e424b86f6963704c43ee4a7b813a0d72502ca7b14092a566e78d031ea635ea0c9c19300c600fc07781f5067e3a0c28983331b82013449e4a8187d646a20c9ca95032608fc8d54193809a00fc07781f5152a3584031850f0a2e144c18d8dff009a17042f185b507c60fc47f8819294ef0b0c882419383ea064c6b88b1b054e0a040808d4d19ce29dc5988d9894ef17b453b87650e1e1c645404ce79ba2365c0fb8dc4950308bc540815300ba02f41558dc71b92339c6884d4d9a9a35440fb8d529bff018c01f81f51ac2143c28985c10bc6373621185b496632cc4758855913f536661618a72950318646cc82c31501366670d8d9894ef17b43b2870f1c323a446e689cb1f7e0b0c53b4dcd896a36667b982c314d52c6e5898b1b16a236645944b1b8b7217b46e6876496272c4c58d4dcd8e1e101c37b8559164d35860118331039a023c7414a959ac2018c01f80ef0a26145c0fa8dc100fe0cc46e685c103ea06d454a4dcd8c023a8c2c24dc1811e023416f4d61807e35848a384af066237026e1c2c31cd9370603185e31b820a9c287828a9b831d7c09885b30fba109a6ccc5591d6135de2f1875f054e47026bac1f5234935c66e68d9303ee36fa6b0c46f023a442a690c1e513f52f568078fb320cd10862dc85ed0eca41e48dc86f681df03bc01f8421016201fc1d58279095e17045ad4a958a1e067401285e3205125de2dc8f94926b24e421e8934884303bc2108973875646924b1c03f00c624f62878f10915f22bc748477b8ef644146b88ac48ef71dec3c68977129624c449e89730586158c70083d512cd1e367d991ba8ef725a44bd8979237215fe2dc8a4917a9143e1358dc289cb15fc54a8612884347442c2860b0c7a474407791cd0a2e144c2e08507228e12bc62683310b0a18042108d210f1a0c6c098850f05b60a7c2729105158a35ac5e28fb30ec637d436284e31152258c734891a89cb0b6c27289128a1f47240808271236a03e4287809d0136244c16f877b220a35ac5e2876f0dce356c30c82e89ab70b0c70c478d82621e32690c2a7234e36fc68e8dcd1b2637b46fc8229005a076c2a481a489cb37e46ee82c309c91dee6b084e50586365c6ff8d211ba235d46ad80ad005a1dea6b0cd991baa349c6bb8d61005a02a43bdc1db0ef51e363c6813d1bdd143e21383e31226143c8828d719f6635ae49e89670876255a287c50f23a922be7d984e48f1b05b41e6852a884f178c07c913701360d72210c46f084204c42378101023a0d74216809d01360ee416f84270f1a244c30c8df51b9637646dd8d6b1aaa087405680611dad109e6b88dc10556377a210c427084204c425884af023a05b4295809d05be474c0ca88aea3a70734457c78d122613941618fb31b1a373c457514781de46921cbd1d3072e143e2728fb312ee158c4b944e5a28e24ba1cbce9112ee252c4b984e512ce2c1427c85cd072e143a8e9c96912f625d44bc91b921b1474607785c10afe00fc8e7807f095e474c04e809b05be47428eac9110b8e3a442f38e190eca1c3c8ea82c3125147568a584b5080e253a8e9c03f239e01fc257857d048647460268b84a39f023c048857ca39b03bc0f7809d0a3d47261f891a8a34f20ec43d51a5815e3a0a6e7d1a71b9d03be28b80ee9b8709b40124d738482073254acea300992a3e547887308962aa2547c445087a21d23c6cd731b860aac6f044e58c3618842e682c3151d0e5e3c687311c2a126427283d5072e2ac42de877495232a545488a969ddf271c8dc8ad713aa46948df858d080d2b5e5a88ad71dde2ca28dfc5e70eda26dc39890c681df01f40778c83062212b48728e3b07920fac887c131090d03be15d85c1237e03bc876cc491cc30a9c28e40ef81de443c8df82bb095a17041538b558a3a2d526fdc499239137be0af90ec81df443c8df803f00fa03bc039901b0576084c730858483d337bc6fd83c303d139860f984ad07d23984215813d189d472e1638a10a3830a3c8e0828aa3930f54274510fa37e00fc03e82bb0b820d2401181452266084c88781f3189208ec02651338b0609e4309510f807e01f41a480230576084c0f9809900e6060243dd10f10f644cc58c51c79f663d845154a819506158c54051c5a0ce403c4d14a95952e29a45438a950b7212642ab8bd4a37f39fc8df51c38aae297a8e0c23b02cf059c16f51bf807e01f41878348a37b04c424551bb9d223e741638a0d941e158c5065067a0ce26826facdf50c32376a777c5570b7a0f5477751b9892e126457251198aae44628d3c1db03aa3422467c3d506d5185e1618fd481df0aec8d385c1047a03bc0f9809b0796008c60a804d0c2e0d22466c8cd096a233a30bc4ad0c2d46de2568e0f004a037420c4a079452281c54251a58e2a1db44f58e13136d44360a4816d1d512b168d28ac5221946d683e83f306b9468e4f489df096a468a087c10f0b9a27da74dc5e31d3546ce4e389d5063e26da7dcc5ed13c23ee44ea51b180fa)) (q (ReplayFast.packedGroup 6 0x37063aa81489b77022c04a82649b6717042c186130bf63c6c08a8331076d30764fc89fd122613e40f28c1c9ad7381c30c8e089aa70a2c3af82a69a9b0afc4c84b119f662bbe25891c894ef143c53b43f782560fda53bc3f11e1d14ae29584888f5702743d548cd87e241848d448a9945222a22c4c4ad0952233456281fb220a12bc2478ac31ad62c1453b82e90f021b842de8589009e2c9456cc1e5055d2b0e2dc8ac51b762b62466c4a903f612bc25684a3091e22a646688a905862b0a51ccdcb1a7207f46c648ef95722cd44778b1115de28e418f81bd1b652ebe12581e095cf026476d4a379b82048a3d5c09104c907ee0be863f0572020c2e081fb095a184c2fd8a3704be3ba43d54a378c7e170415c84ad0c2617ec339894306161e5c026906312cb0c646744797836a1e5c0fc80088d7300d451b41fb8c7e0ae404185c103f61ae430985fb12ca097c7748215009a40c48248175208525960ba846f12861a741858673234e07e4004818d03e1250e2fd8edf0f57399402646b983f60ae404186b904be069c10a81f3047a402235cc1fb02ea12bc251848f0d72145c31f8ff1201a11bc6a687ab160a27a48d0864c8f5716142b0894315b11ae60ba81fb026a12bc24782ff05ee1eac8d3887b22261ae23d5c89308de1eaa35cc5b9033e091444390f703ca1ae20b0cd3f1be2379471283a3154503fe0b080c901fd139600f8bae83f718fc15c80830b822904272861302ea11bc34e86730d06469c0fe81fb0616002412d81ee8e5b0c4401244e582ea12bc251848f01060ae4520900d09ca29048068d53148240344b2872d182e1db43988ae709cd25964b2912b13d1250e74884b51286401a6a6d00d1aa52b0e8068ac3201a3534396cb050e5936ee21e90f7200d354e4bc8f6b16511cb64e989c513be1cb44da4d4d9f3a2b9e25a8ae69a230054011906895872d6c4f44a4184be0862077cb1915ee0c7c561408381de18fc2e082b9148212b430985fb0b52020c62690b319cf0134179851c948303bc041814514812e9611d81f289cb2b148d384e510f52d6e4b28ff4966334844884a418c7e0ae42e086130b52147428c8c8312bd28ae0da8f9683d715240f5408381de051404149638e1e46cc4b140839dfe00f431f82b90b82184c2fd851d0012020c0d5807d2166257e179804c810725741c682f301052576011801f0bf63aa4765809b112b3c6c026477f8b72356c6a990cb13ce26f42ab8ff4824f126488491be81df03bc09384ad07d204f420e4433912a111c50f4397940e28a486782c5148212d45154127824e17040bb814321d906964af856312b9049e7f881a5086603bc2998127072e1dfa589c2430af92a465e287630ede38543738a4da20e417a3bfc03d21c1049e0778533086606943bf851909fe049c1cbcc8b09460eba093c1270b5e128c88784a30962446c2458397024229348e24a7b879a0d72526cfb31a42344446341278b5e018c093807b004a04ac6458ba483d30a4c14f41279916128c24284b113fe2a440358d4c819f049c0ad80ce834b07a40d24a0f9aa627a2506c2bf149906960d2803d08664382466cac51419069658981a5115207a625781e8915328a48ce477ba22a24a20d2c145034a07a60778533141d06960778519028a16a42e08b5b0a0e03bc29984330efe146427f8b13028a3d3c2c2860b034a057453d82de834b38ec0f885a50b6216bc09e8131034a10e453d81cd0ef6390c1ae91ad0ebe04440f48a951bea233427182c5166222a23bdc4b102be37bc89b875f02221dec1618b30834b04f40989117004e38ec0f88ce706ba02748d681cd0ebe0a7c0f48a95119a0b140d28de099cf07c4258839705862cc47da8ce6834b37646dd8a95166236342a4822903492c4e07784330a662b1450684af141f322c1d74a0d962625e486489fe92332f1448ac76f0dce35c23c6c911220e231a3bfc43301de3ef22a7c4a3178a1e343b284b1009e46a424383750242153c5fb8a0c8a9f2f143b2874d0f922464507854f122913968748886886703bc29985c1057601f4219877f095218f462485a90bf6146471d820f09ca16123bfcff10efd36666ee8df70c3237e25a8d11b09152d267d98d968eff10cc03e853300d641841ae83cd23921dfa219c2bb0b8210cc6248ad78a3a05dc15344339fe22b5c27e80ef0a32083c03e82bb0a6601ac2e0814506260c5427285850c0216d43bf843323512ce60948486965326dc59c89c716522d2488c8b5095af13f40778519041e14cc2e08c8b15ad365e8338e909aeb1b846b8c2c305d135367d989eb23663bba5c2d06302292b5e15d85ad189216cc03e806b1a9a161430491bd1fe21dfe5148ad7233a2e146b08bc51f661dbc30c877e9ac341ec4fd4d53a1fe12d46a8c56313b5353615d814509c92e166ad91a295af27ac4e391b31f722b5a50fca17143610f450f40ef8a6603ba502c5e10a1e16d24b9c2c323951be601580548327152437c40ef81de07d401f85c1032602c42c1807f095e0eac13c8b84832703bc0fa8973032618f42c284a90b82050c272496393aa3efc4f041938a2e144c07781f50326320c18883ab1d06023c0488dc11e36258c14f81d1152a232450288c903c635344634ced893233b26a6cbc50eca013c45a8e0d1165344616191071d160aca58dc04f18c9) (ReplayFast.packedGroup 6 0x9b475440ef85b603ba1cbc083034a0aec1fa8219042a0634304877a81df0a7c1cb8aef11de377c25a80ee87eb1c4409381fb110e069432a81a70352258c12c8083048a123c25184a91652281c36f84b102020fd438d84272356442a38dc3f3053e391c83e46df85860b9c36f8e150e36274a1fac4a90946123c08083f5084e3a6c885850f01260b7a213c5811652281c16d8397115e37821fac4a909460a7c21383f51ca5109e723842692c7145c0d280830576144c68884729143283454b47dd9b4a075c68b471b8c3e173459a8acf16021c6c5a04317895e0aec2e0821908e6007c2c186130bf614743aa910c824f049c2578083076e049c28b83168e2306940418964862f12bc0d282bb03f6020c2e08217043208e412c847303320c5c5aa4589822a013218bc29f0e223702093c1a501060aec2c486cd034e06a40fd85c112ca05dc15d821503e608f411d809d013208e403381e30ef61804093910b11420fc464587dd235204ac1378317004922867f885ed0eca013c51484dd12c63664450919c824f3fc414f8dc10ebe09b47548db909622d244e3812713d5259615d85c10b0644cc3098db30a3a0f247b446cd8b36085c03382190b82144c2c18d110d9a184a466cdd51a4e36dc6a081d90ec122be2b08245238e12c46fa8619119a2bba443c1a50576020c3bfc47309ff13fc688458989523fc40fd848f094612a42c4919d0952128c3bf8fb28ef708540f9823d0b091c46823875e8b37085c10c851904b213fc0f94589958a258c8154587991e2f12239c217043209640f944218e223b920d2c533084218f40d284390b12020c2c3847313fe17042108589110e07ec3bd8473884218f40d284390b12020c239858789e213048c8447383f6069423985c10842162421c8587027e313a239c1fb08e6108431e81a51eee3fdc5c689790b722bc437b86e102ee0bb441d824b119111ce210863d034a10e42c481fb010611cc72284f120d613044b244738842069421c858903f617042cd858708e604fc63b447383f606942cd891908e518760f282008b0f161c62444738c3a29942dc899f133211cc83a459b884216242cd85c1110f17ec62481330f2f13045ff459b884206942cd8177110e15642dc90070f1b42944e484951371166e0bb883a884310842c480831b2e1e32210c1a508422b144ff90e313d510860d284390b1210842cd8c991fe1166e21081fb034a16240418797134624442cd8ff08f2f10840fd81a5087216243cb83eb18ee322c097848a8f2f2464882478d9fe20692210c1fb034a10e42c4878d16f610823c6c1fb034a1e34210860b066607ec1ae87ab0d6216123c6c1fb034a1084199878d21f646b41ae478d868a0ccc0328439236e007c754809b0a3d161e2d584190eaa1472210d10514522b0c2c341a58a6617040d2863d03f6020c2108e3f1c8a0cc48358ba11e36312426081331c9910860d2842112f218f40fd8ff713fe2e342dc91871ed51dee582877a884307ec0d2863d1fee10845828b8d0ef7268c16189df13ee27144fd83771d9d10860fd81a50c7a3fdc210877b171a305c3b786e70ec6385452685b914ca3fd44cc849513291dee60b876f0dce22bc2588a811ae218762dc892d124e24bc491855708e510860d2863d03f610847fb8b8c8a9f0c2c3cb8672884307ec210900d22f22c144d185ff0dce1e32210c1a503f618f47fb8b8d0b8e16e48368ff522fe429456f847313910dae5398a57063e299a18cc1f705cd06960d2858901060dac1db831913fd0dae0d2842113fe0cfc18cc9790b72271c7b5849913d5069629984210b12020c6cb81fb034a268c161878d0dbe38544fb89fb20f6392a0d2c319034a0b0c54841a5884207ec0d29061150212c48e243198b120dac21081fb034a0fac20e80e301ba360c2e088af09622a0418c802509fe29dc2a782c31b8906960d28b5b0b7243146e141a5834a1dec457436b884207ec2c4808306d624444d185870b370b0c1f5861d1502122c25881210b361e3230ec5130a2e360c1a283330b8243943d58a388b0f2c1486882c30f1a1b8436f86f71c2a161c30e8a0f0c3d0dae210831b03f635ac1b58a8109622f521b5c36b034a2d6e60b876f0dce1d8c70a8a4d858629320d2c5b9115e0b0c75981a5096a43ac5ad436b982e1dac37985b9218a0dac6e1cff514cb157c2ac8a649ad707ec60b876f0dce108418d83751ae21dac37987651ad60daa51cc2c31cfe29dc15382db1471365e19f83b69ad7266c37e89951326126478948a1824231921b5c9231242228449483d506d6014473f8838884310844ff842103f614cc488900d13a6268c4f4849713ee370c4fd4b19892e274a57bcaf7163212645714af7892e126c57b4c3b8a2e0eda588cd6b1bf91e36161878c95df375c6f386191bd1233669c8b691a2d1cb6034872c884316240418421076614cc2f68765119a1d341ba8c1c91d7125c4754a778bf629da515c2c30561233648c842103f614cc2c48083119a28ac8e484b11b2d28ae2998c8a919b17b43b2870f18760dd41da831b132e3efc4cc48a9861601345158682884307ec29988a9119a2c444bc8aef08412c4646681fb11522c440fd8533119a22a457791c4919b07ec4548319119936660a48e410eaa3662466d11b119937167598a911df2243a48ac9150bd9))) (q (q (ReplayFast.packedGroup 6 0x37943a482a9020200ac3b880550cae3bdc076865b04e2199413e8243176a0f8430683b70b8630045f58bfb1726076420283a311bd199615485990b420a4c12081731e55196e15481010b7e0a7c59482e505e6199432d40ed855204045f880b71c1e03b4648827105e623b23b8c0ab0152326a332c6570cbe3bdc3258e0f18022fac5f880ab03b23e3232dcc9118b202a40ec8665043e196a0f4c60d0c1e02cc87885990b4216fc71e82ff197a07a23a4c35f0c9f16fc3a48df687c302dc07640d7855204445ba83e10ee232cc05582a902222dd4015810100aa196432780d68ee32dd41b38cb287c30aa40888b7500561d2408080d10b7e170c202877107c20d7c7f843e1995a32cc05580550cc21c2c1ef83b907be0f841de83bb0722386c65d4771822232cc08884e3086a32ea3a4c1770551194e45f89e30346242223ec04514260d32201c6530e910aa62df82a9020e2dd41538403088a112c2e1817d1395100e08385bf0b86100c6f489d2880716fc0be83fb854e2dd2154c2a90b7e2172154c4390b8216fc2e188511fde215c42a83fb08061104723884d10be39a42e384b10982214c29d8859178a3e743b887650e320aa423e4e698c1a181c2784e478c1a0a0a720c36506ce335270dccaf0c1a170430785c306223d1c1a78483225138661b78b7c9c1f054c7984e0989ea1fb2703c36f1959380605587109bff15548534dfd8b361dca35ac5cb0d6937e626c8f4a9bef170c7f84df5963e400c59e4def888237ba55ecabd20062aaa6f7c447162937b62e085c30f0937a62df843f13d137962cc859f02be056c21b4de1898a3ce26efc5990b3e03dc0af84369bb30d1c5be4dd5886e11447a74dd18ba244e26e7c5c3057639ea638c1a31f25304e6388c12923f005448f4d999b32313a6e4c4ab067e105a11bc3d1046d371e2ed84db0c5531d618f849b0ab631d213bc1bd04ed17ce302821311510bd62f982f49b8b170c2fd849f0c25370e25a8f849b83184410a478b895a1e2a6dfc89506220132612c3e918491e6e24983e509ee0c9c7e383770f3536de7868441218536ce63684a5089e366602184169b2f0b1c13482ae9aef028c02b4d6b847a07ca4b2c5d1037a25926b0ce0d057e3d526a0c635086618aa69fc1a313e134ae4c481a311f931260168c489a2300b402a4c99817a0492647c19b03d931260ed8052987700a402a4bf386ea12125adc01316b52fa613482b097ab0114012833315dd2dee02f805d1a552d6e010834a96ab0efc0fe915096931bc4336459d8b3a195428c4b418622446a59ac49d0986121a594c24103a12c1624f8fd6960302a47b7805695ef0eec1ed4aef808a06ca567c4a50c7a3fa2561c5bb1d3e162c82d461b8b92158c30d49678bf6449a41fc5db0c4e13441c4c3c9071120f6561883f087a20f2422c95712ce10fc4224ac3889611144a847258976049477587248f17383c20b47478e8e1e2a4b1c4f70e761d2c4b1850a86730b2476a8f8300fa0aec19c8219031a009254bc0450e592a4626891c894ef057476e4a65808e3bf252bc1551e6119f6015867c949b127c7e84a398152015a3c7cfed0f1e35c251ac2691e5928a624c86f6941f12b45f4440983ca154205fc0bf016e102213bc26904ed28362568e6e940f111c7b38e9492f3125c21e8bcc8b4b16c42d2828e92cb09a415f827692c7221c0cf81e3042523be03e8fba919b15548c048af895a4522443c55522891fde2fc90e68f2f15547844033814a00ca3bfc49d0f2d0fde25183f68ef7127c64c446d8bae18e414c846c8ee316ec7e2471b85721dc2388c363005e0152205c5bb215509762de840a84af097412b809e8dbf125436c46cd894a3cca2bdc5d90af618a22fbccb70c2511b623685f68d6b2fbc2f4459b8aea2fca2c3c3850909132e2658f4a846f08dc713443385a60b4404f4427896a3a221fac07320390ed6031806907690e5e032806909150dae07d8ea483f703ec14741a98b6631820d3d0f521950696249849b0fed049e249909881df10cc51a4083810603bc2568d970a6603bc0d282bb03f617040938397034e147462441a7810607ec0d282bb01de049c1cb859b034e06a425685c1062e0dac70784170a3a184c2c1821504720fd40ae8c1487eb10b41444397895a0a9c06f811d083d0dae0d280830576049c2cd81a703f60a7c0778317035212b42e08e0f083a105c06e802504de147427e842b0b69049e0d282bb01de020c2568333024d0c5e25690f101be43ca093c5c10a2e3ffc10c86130bf638ec13c40ef8a6603ba087ceed009903be0d282bb03f6020c07782a7024e12bc08785c116aa0862093c1fb01de0a9c0d282bb0106170409386cd034e147462486130b0608540f98225811e406a0b0c1591d51049e0fd80ef054e069415d81f50106182425184a902c2069c3bd82070caa0894122846f0b02049c8828ac50b0e21ea112d1ad0229058615d877e824f36fc6f68dad1a7e34746fc82250312152435a40ef810603bc25783b7034a020c0fd80ef0a2e0c5a087c4af187503be04181a505760e5c0bb83f5043208540c6823903c6049c0fa81fb03e6026404e823b047a145c07789ff0202043c6dc84251fe23584466410f853e043c7f8842502c1043e5ff8aef02420dac6b0810e81df2bdc11c8b2909ba03bc8858d771b82) (ReplayFast.packedGroup 6 0x40c01683b9196602ac5b180cf196d044e6398063071e056c8d681311bfa39a460c40f3820202d409e820900c6098412c825f18e62f44098816d183200dc65b81131bbe2fd460c8c730b32168416c82df04e20a3c30a86c3197a1a2c2cd83b91e961ca465f83c90ad632ba067c4df09d632ec1de80f30cae1c0c7d180ce81e732ec0aa8ef71e61033e2e085c31a221c441af8347195902d612f80b517462fac08e80cf172200dc5d840cf8b7e1d5205ac0b50452033c05580b50c1e036401685bf04be07d408082a717d601b43338f3500ae075c62a852f1a81033e2df825f03d602d40fa86a9175902d606c85c10b7e07d41af85810a8a146c05a8bad19de033c2978c62819f028c01681d70d3e070205ac5bf0b820d7c2a2858101b202d42e1825f01560d8c1b380f3019e052c08082a715ee32dc6ca8e47085a040c5fa414b8b7e17042a28f8b0a5e16fc62a8fb518cd033e1b3836306be17042e181f50cae19643918f1d0cee0e441ea83d307320d1c6688cd7078e399c21280cf08e233640a584ba81e7146c5f58bb7020214bc5ce81d71f161e640e040d98b8216fc0e580f301b2081c1af83630b0206242a2420781b202ac0e580f3040e20342e087e504b2097c3378beb02021abc62c8ba70e22198438583db07720ef47138bb298b303cc2e085c3008a1f62357c5c10b860e443578ba9808a0d3a357c391174e0e4c8308ba88cdf03640e580f3040e20342e087e5016a098412c825f03ea31e433783a30d5e2bde2df8af68cdf02ac2df85c30cde19dc080866d054e0dfc62c4c79815617042df85c3008a0d3c1c8866f0cee040433682a71b2a3166723870b02060f6c5fa83b9071d03660e580f3040e20342e085c304be07d462c80d91a8a01141af834f07222eb43f5c0a30cdd036606c87ea845307d435440d981e6081c0e5860d0b8216fc1af85450b02146c0c48bad19020edc677822901b131662df81ea8fd7072c3f58bac97d716fc1538ba28fd7097c0fa87ea95ef0a9c65647eb8b7e1aa40f5c101054e32ca079c1cb04be07d45cc81eb01e51abe08086a8845b16fc81e41eb83962e64051805b0c1e085c023860d0b8216fc2e1826103ea0d7c2a285811886312c1b183bf187a0d1c2978391076630ac33b83c7045a198c0e1814b0de9072e10781eb03960d7c1b18c911879072e0f581cb041e08242e085c300f201f42c087d9187a30bc6259061077e30fc184839f872603d42a48705097a0df20f5c20f1885072e10780ab188506261af860d03ea081c62c8cd5076e31e466d822917d614bc830866318ba3344357818903d503ce07986a8832703d461f40f38b7e03ca07ac39315ed036683080d919bd03ce080903c81b30c241cf8192819f170430782610592070c03187ea816b16fc12f80b5019e036415340cf816a37b406780a3027a2e8a067c019019e0b2405a8ded0b823f7461b802d04c2097c0fa8021002603641dc85c10b8604f40c08ba309be01b4659866d0e160f7c1af8363069a32b2067cded0b823f7461b802d016a03045fa8019003e16642d0825903ea026c71e813d051a32a45d181cb014601b462a866703ae09d479f8fd2816b00642d0859f04c2096405a80cf013d02d612f85bf016a0a9c07a80f3196d39a616f8ddf855632a205ac0b50b42167c06740b5816a006416480f386e216fc2e0835b0a8902d608080f51bda17047ee80b504be311401682dd04e203cc08f8c0516e603a472e865d1bbe01540558cea9bbf37b401080130b82170c1af834d19ae0d8c6754b7384e20214040815316e6332413e8c6685bb16fc7f940f5803216642cf825f087200dc7238ddf01ea0b741644e478b7e0a9c5e84b6381562d8a70dc03717a137de08b8df69bdb097c12c83fb1bd203cc00f85990b4237b429d81cd051e386608e8117170e37de01b8b5c9bdb0fec6f485c10b7e151407980190b321684297829306b638f26f4c5bf053e2dd26f2cca707b535162e0860f0b86085c406909e9a8308e432a821687f716fc1fd480d8046005c4064c91807e37b262cc60d0b82170c1a3804507660c441a64beb876e2e9c8308677073233422b5c2290ad52e4e161886096f33f8445b4aef869a008c5774a3b802a008c1a64a138aae3f3a476c5550aba1ea2411ce111cea38323dcc7bf0f7212443fc87c4902f1fe440288230922205a402c4ab067e0ed23dcc7bf092a1ee23f9c06300ce292a0d2c1a5100a12543f9452b86763faa049c5fb012e024c03480650a55237e2dd8f2e911f12a40f4474982063512351c0950126084416c467199160eca137c023004209ba332c4ad05721fda32dc4ab067e3eb4626464fa1861e5a12bc5f90ce1060e03e825f0c7e3b5471981831dd2026404e823d09ba1a8a094c2bb00fa04ac094802504ae3df476a425784ae0e141d943e189a2223a1aac2c322f635c2154c1dd0ced07a622b828281db16643078607086a0d5c1aa8d411ce20c14589858481af006c033801100c620341084037855210e406880d7023e193c06b843901a200dc6f2835503d100de32783550552193c06b810108721664303859f1bca10dc1b7858501da38645b08405006e02dc1f08b791476383a1f0cb83096218342df85c3057a090c3128bb516b20edc1d18ae31f3a2b92076c64f0872035c2cf859906ae181c2c2836f086e)) (q (ReplayFast.packedGroup 6 0x14fc4f784f5118a150c4d986370b7e187c3c387371fc23c0c48789c3184e03ac7194c278c6e16fc719807d1dd92ede5db89b30a8227bc61388c513ea05c44f389fd1a92373621e844b22d535267488e950ac21d9439b8fe12012243a613c9fd1f6626825dbc35f0bca020c2a2470d82e2279c29d85390a6626cc4fd88c513de111c60b87650eda1cdc3988c27138637342fe8497092227444ee8d4906362edc409819f121e1c341a84dcd888e37267b38c1686a30aec1a84d979d0e216a0cec1c703393526212877a9a8b126c84b4d4189364492678c4f51ba133be79d89a085fb2db40ae8dfc82e30bf40b887cd19c3176c5fc417182e205dc42d4cdb8a7e14e44f78c0313e905c60b8817d134105ee29f89ee82e305ec0b84c038b7613d42ad8e4f1e0505c64fa8ce113f612a44fa853f02e2270c66d89b305fa27bc2dd84f50ab63c0c39d86db092a126c4ee89d11806119485f4ce193fa05c44e18cdb136617942268c170eca020c39b89ef19bf13d4781417b99b605ec677462d92ce27720bdc9fd058626cc2268f3a82e333c44fd8cdf02fa0bf431e87cd02f605c42cd8bf90c5a16142ee8ce099e30bf431e8459211933be29c89fa99bf27f417e863d211a10e40be89151341336e22b82fd0c7a4272649cfe111892e4e2e18b928e1b091412f8c928bd715044f742fd8e1a27ec2dc863d0f9a337c2c28cdb136615044f782fd13a2130426384c5099227744fe82c90926243c2ae900685fb17ac21c82fc99b717ac21c870d13f6110417e89d08bd71314264870d13f618f466f8cdb0ede1b9c2c282450f9a39c44d084c70bd627f266fc5610e1a27ec25884c7201e27f217ec63d094a170c38689fb098e13141f489fd082e2f144fd84b10ec61dbc70a86e71f0a3a4c2b082bd0b0a36fc12282fd05da2682649d03f13411c36260854308b214fc38689d1094a4534657813d23211c3629f89ef0a7227d446285431366131c4fe84c113ba175426484c5096218f43e683e509260c8c38685611926216c22184070e261cec4098cde992712c42ea84c713fa150c4d988c50a7227d429f89ef098227741f284930e1a158426484c50c7a1f342368c93131a26848918cdfa06e243a386c32309ea173438684070886216c2368c93131a26846e887471fd931d62208c7499b7305c26389fc91a342e44684b39856e18fc59c492f8aaa15744974cd98b7616f45554cd58a82020a668c4ab082d2fd620a8bf4997b02cc0c0426f84de2e02214c5fb1eb90a362eb8e8f052e35bc7f182cf0a7210a4146828904d635ca02cc3bf00b12dce27a8b7291b7236c3154caf87d2313c20b804319430c3c1a54c818b961c0263cc4d120fd31ce01a8329169201ba62cc44b182d312614c84611d75309e24c90c6983712ac84d4c198aaa46325fbc4330226166a46dc635060a08dc31448d991b2236c4704bf5808641141a648dd934e0c9c4d448db91b6236418f88dc91b3236446d4beb8bb218aa453c8a70c55296615f82c714b10e761c9839d0ed12f4e1e08cf097a301047b8440384ee100c6e846d18a9a1b441574b4f8ab6155c5a74bcb856e37125dfc5db22a92ede8618510976710f474f4205840a142a5d6c16b0d792e9e2558c86973b18f470f4b938c7a3282576c55b0aaa2bb25c8c9d9117a241c7f089da96e70c9c7e3481996e61dcc40c8b738b8e278240cc56f10312cb61db83b3062233a240cc5c9165a172426388190b8a2fe25afcd591a92040c68d4b3984be0c12589c05b043a07e47614af787d6171c63b841d08720c6c3274a8f87d23722545c455189d282e0f28d968f072fdc1638121184e1e0a504c2c5220d25ee18d8f8292e70cbc7e04243848638e21edcf7904c90f4e1e982c707b5253601f872c8f3300bc1b187988c4b189458940e9805e0d8c074493186ce138c5af87988e4706540e641bf861e1c8a001c1d91106000c0df48b198361d52103c4e3040d22861df822f1e29220e0ec8a3884eb09d47e9487b833607ca431c0a9189121160558a64871f02cc1c7437d87760c241be483d97020d720e2c1c51da61d6a128c21d03ee0942406c15d1f951e6605580568eab02b41ef456783ee159a391c36f0d611c46318859b0b091b0e43d8a8f22261134223888281b3057406c46af8aba156c4a6469f87d23752345c44508962c52337c2c314dd15ae52382bf151514c616182c71415134e2158dcc87b70f6c1e943fb8a622ca21edc2bf10dd0f4e5c98862879f25cc45043b99c22291a16cc2c71411093e4bd8969087a2562114c4d30295081e1de8b6283d72494494843d1261079e41e88448397143c63041c181fa06262f184368297128c59c41138c62371a079c4af075d03662988241079e0364318857c81d302ac45880f481b3090429883cf1b8e15f205ac25f016a0fec70c80b516e9033e70d8cb6816b033c2df825f054e044408b829f04e2040405a820901b203a45e58bbb02622efc361868b0556079c5e9827d049e2f1a074c0cf0b7e097c1538111023a0a7c1388101016a082406c802d008e00dc6428c0500be061c05b8b7301d21a1432283070b82170c03c807d069e335c184906119c5033e05a820900c60364130825904be04f40798e4718e6044c5fa80cf030204c40ae8ddf1831033e0a581030c1a181c65980ab019e389c278414b89be) (ReplayFast.packedGroup 6 0x3c84258855b0f363c84258849515a6060c8be8ac0855b336431883e5064e156c24a8aab06ee13dc3cd8797142612c439a873b0ac2189c38b87410b8a38742a882ad0b2d2aae7048acc94270ddc6fe48d5892a33645558acb07ca2b242ab8377142638ac2588f21158e172427c88d518a53a2e19383770f3644bc6fe4e85887a432273dc327093637fa73aca77205539b65d98773153933362e4870097d7130c66645d98bb22fac31382bd0ac20abc2c9854c99a30cbc668480d85ee2032735c07d06a2096413084af02921aec8d8838508e6007c0b04e698c7e373a694c5571a51393e1bb812896d707545b544e79cd6139a634c49f18d138367788657110507fe0ff878086330afc18c8e0c9c8f155c380439d8ab60e7257cc55b09ea2be2721c4151b2938e60ed8d0a9c3f010c8944e19847621ea6c2cd850bea362a3e6c5d70f99044e16b811297ef2fdc2198bbe9c230e6433b4dfd8f2e32244664df983ca2cea6e6c2bb04251aee032900a8c3b1aec30e4dc985760862697c05b00c234ba653c3bb07320f6465380709b670efc1ef474982be13c21e5c7491a2d0e2e1e5838a8efb01743be469b8b861a6a6cbca7b1c8535de220843d127135164648cf78346244a677c3f1086d25b631482370c5508162ae824b034608124a5c94b15f6157c4b6494b8aba156c4a54b4da2be25b42ac8b4c99b7336c649cc932262272a66dc84d10aa10ec4284b53857e2d4c4b24c93889210fc4d44c3b8b7637fa596c453151d2c463088b2c8d970afc3658b10821311240844c258bb60c3c070835c8d7f00cc35f8f1681b70fa4545845501b60c3c20b4c138b92276a5e6c5b91bfd1e3e21c8c4f0d85132627884b10f1d070626481c085bf0b7c11a90589797087c0568e0103b23dba5dbcf7b1789072e04a850f03951f6602285170fb1072e2f18eb903952dee0518e8496ef149428f4b11857e2fa2337ce151c9515ae3378b208457130430f42278456089c6cd45318a6215aa43dc5a70b4216b42d9887a81c313645bb40db81b603840124a778ab63512520c497214518762ac861c940f0efc8ac43f585720fd219ac46306690df61c9837c93fb18fc5e5481989be20622a7cee90a9d27ee0518c3a8c87097c32149f5805235da4f7c23514ed279e2ed8df893bb016c5bd49d187d236ca4e1c555232526ce2aa9012934318dc67b43a789260e9a4a4c4971291263615b8a40921f137c8a548db84d6433218ac30f062a1072346c68d1e61216e0208e8c8ebb07e43ae470d807e0c441d5834a8dcb08f45ee456d82ae18642b6462d81c60374280461f8c7a42322f5c23f03a10e7624c8327087a304a0c1c5b9087a0f940b8c6fb024e1c7c1ce847a8253060c4fd817113ce187c4e8843d0bd60af40948cee8c3f17ac15e818313f605c44f38129134239fc7ea885a8bd7187c4fe85db0c62060c4fd85b902e2279c35e862b13ea12c426885c913ba124450389b3179a10f44e886c91eda270c2ad85ea8c3f04a44d082c3025226840c189fb0c2a3cec0c189fb0c3e04a44d0817113ce10f422589d110b630944c6902f0d6903ce23d837501e510862298cae830718dc0c185431365060e0c189c302e2279c24c8cda830710844e884af229a060c09f870c830718b429f89ef0b761b6c39d86f70842274437289fd0bf214e46e7818313e91b9637081291ae22682316c42113a205c429f89ef0c5a279c09489a10bfa157448782bb1b9e259c2fc89dd13fa0b0c25a86e48843150c4d9853f13de12bc31685bf02e2279c19188db0aba243c15d807d1c66259c2fc89dd13fa10841ba83b291b714fc4f7854313660c8c0b889e7092e16ec31686db1d621cec2c88508918b134478247cd88d6450a316c17113ce150c4d98449087645aa19cc63511b509de2e882768307324c487417b86e21ac2094c18309620ae431f8bb702e2279c3e68d9702f627ec31689fd096a27742fd83f12392128c1fb814b090e3e1c4f788c5121e097c5e5906313a237242ad89c300fa3b541c3812914820ce400a8045136635ac0f98323047605d42378b109b932edc89548c59f0e27bc8b389fc8c5b05ec4fd8d97030612c415c8bb70f9a38647088f211b9905ee0c182b9176e1f34462862d1c3205ec487462d82e2279c4fe84b50c59060e5db8d970306243c6e489fb118a05ee0bd8543136615740d18e5106360c8c86989d09b93365c0c1890f05722edc2dc8dc91bfa27bc2ae840b0eca3fd474f8e9513fa172c4fa898d1c3715bc7f14dfd8bca020c70885331b9b43644fa4dc99b2e060c4878bb70a7615044fa89ef0b9237f26cbc17113ce365c4d985431b9a27ea0c1c7cd1c3205c44fe82b9176e37244fd85bf0a86259c4d9818319b6270a6e4c9fd176e05c46e489e69c33176c6fc8e190bb637e4179816f229e29f270cc25f057218fc182817908653846487906d0aba12bc3fb89ee9bfb157474f4ded831a35aa6efc4d51e95375612f8f59148137162568fea9b2f05c44f384470892365c4fd461f896227f42e3861e9a930ae431f8dc4984f0aec6434bb78c7e0ae4386c17113ce125c24889d11b8a277230fc9fd0e1a2edc4fd853f13de231430f82bd184e352416189a09a93150c4d9817113ce3a3c14b8453167227444878497064615748a04c2793fa0b1c4c6461f93fa1c344fa8bb713f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a2445c88b088a1104432488b90ce1134527487f86460c8443f46478882113444543fd8b7213dc70183fd0c8d2d1e5a38497164d39265908497167d2cbe518849714792c3e5978b0e88eb09a47cf81e5056a11d45354e2b921e38ac0f28b2e9c5707945874b1783ee221a58ad13f16292c3e5878b168c3b0c6c30e48f1892e23c270fc9e5092e273a53acb2714ea3e7c4ac42879382126c4e7420f841e0a1a2b6c56d14e9387645f843d1175382e4c3843d13052c0610f8b009bab278c21e89cc948b172c2e48a449b33419459d4ce182f22aba660c36d086d316653f849714dd229e11484d1114d2c8e591843d168528ce84289ce912328fc21e8a328d171a2c4484a698b823de2517d11f1396126c4de486d857e29a2430c86d10c125564aa8a25093628ba4aac499092e288a497ca87092e29d22b6c92f12490f161e2856c90db21b45058838925f282c538492b925e24ac544495392aa254c2ac8b1c951b1b3404147f78fee020a496ca8d0ab224b22efc5c30bbd2fce25583b297d307944114b95889a1104442495b933612644ca490f921e42c4249895a971b12b429542d585aa15dc8a94aff89a22e52320c4a90c8239ba573d061171923ce83784b117e52396479849711c92b4e1f4844f0381153e2a7804c959b05ac26e4ac98586266a560c55702510dae2f1836a951f11545474abf8bca020a554c5dd05ae13343154aa78aae0ddc8384a518ab6155457f4891912210f44424a35865a46da391c55b145106a60d4872284530fc41144a21856e375220cc5c30b6a180c20c4a1f8b8617ec1f585b48a9f09e42a74a1d969e2bf250cc4ad0b5e18b420c4a17816a2b9a50ad0870251283e2568d9894031114220884c92f32744227834b1f351e6e1f5879a922f35bc1e88fe291a30374012479b8b8617ec4684783859a027a3acc07906950fbe1f789b48b57113c6ee44c9863613062278f9a884f130467743ef89920ae431f879b0eb2109c21c89ad0f06037c50783ef0b561a6a3c1c44b1099109e15c8ab5182e1d8c70a8783058e26b42138a0113551e0e60b87650c7e287450d87830bf627f434d8917142a126420547839436305c3b18e150eca28645698dc30816158480489168eb31e6c7f8879b0eb22ad460b87631c2a0b1c4d684271356128c60b87631c2a0b1c4d6842713561d9402783f10f05258e2aa89628eb31e6c2648183144205d450f8c170eda1cc42e38a1b142e25e463d84b11432128c5ff83f10eb247223cdc17d09911b2e0f18642899325fc3658ab509921e6c5298e7f10ca112c62c8cc10ec612d45008a508f3739fc4268617135913264bf86cb156a264c31e84ad122a10e426446cb92fe172c0c1879b156a2afc365910514a633042f384b1096a1d94528804f094628d45ff46cb95822aa47ce84b1096a1b2c553812109462ffa560c915087a26b255fcab5132626a40bb8915088a21323acc46f01fe1d641ac8c8a956b060c4db4a01858e38547948e89096228045f44a59896a3dd2500c12114991876257861c8f371e6c52c8a008f370afc1618a2085f71294232877705f617e46434183830612b43cd85f915920bf421041f1833607c249cc5bb0fd923165c08e588f372b240c1879b093e14e4462479b95922ad44d78ce10a7222dc4c9879b0b7624e44808acd210124e649c8abf0b2e2b02704c631141b170c5064dff8d7a1512565c5f90c62373a564cac91595338631881830bf2373a565cacb10992f8e2ed8be295972ad46708acb03052c160f2888695a7286c2488a18959718c42fc8ad315962c14099869a88eb11d45e44ce1956a17e40c186311b9e33843cd89ae99c333844da844b1359338686489b499b31cd43a088868bbf0fa42ef4b3587d631dc0978b3498a707945e444d989b2027a5bcc63505ee25b21f7c4ad18ee106420f83ef07da05845bc4bf78636316a5bcce1f069524de49c8491126d2b4e4d68acd892226aa565c9ad0932269a403c80702512b2673f8182958f0aec7244ab78322409255ac6cd03052ac684489b0914707f44514aaf93ce2fda556c1a31fc2092c39f86ad1c152aae15e8bbe95470c9c4384183830613445488f2119152a868308a90953f17745fc4a9b8fb6130c670493b9d62163474f480b89360c9c1ce858b0b1a202c7e3491d888a39d217ec2b92241060e4d482fd0b7e060c3188cd90bf238cc4d789ab0926240429c855d13621b643998b7885fb26a44d5818312760bf466c8ff1135e1e6c4da849307ca049c3ba86d906361c5c7b18e9513622474079493b830624ce31885f91c66166405a83511daa23560c6862783e635ac11d86288c3b0aec03e88ef02920dd486e42fd8306189c4d789ab094e18743cd849307ca1fe4758831b1d320bf23cdc55d0aaa24ea313c1830c6217e4719807d236202d48318ba08c3b10e4141447b88f63e4a0c1c183134d165e7f081a3049611ee30e873e830726a40c18cd9135e11ec73d8ab688f70c9c2ad849b1d16382429c8acc830733640c18a991536124c54f87ef154615142b78f210d7a0af40b58aa10aaa1dd47948e6d0b1e172c1578e63142a078c49982d513ce0aec1649195013d0ab67718214830733640c18ab5154e45dc24d8dff156d060e66c849511aa156c0c18aaf15620ddc37d871f215e2ab479084b108f616343804183855a) (ReplayFast.packedGroup 6 0x25dc493483b924a29b45358559092232022b6c5db114d0ff6150892b0b96079c73f81770bd209a438087650ec631641fe856c8543179415086a30991133e2578b00854313240f385cb1cfe05dc26785e90eca20ec53f8a7914de0f94150483b8e6e25ec3cb44cf857636042e58229099e0b241a8819f0bd21d9439b8f931339185e27c85631ba11326264817703cd1326264883b0b96079c73f88410bd21d940278843108e185c7cf8944908f3e7c4a848438b9617a43b2804f087a211c7cf89408993079c73f883b1086218426484410c2e150454e44c98b9617a47b185e50b722b6c2ab86df09922c22430c1e7107639fc4218447087a211c2a08a98908f155c7374843908e41944214847887a2b74421ca2f1901210641d81e71cfe172c2f488410eca10f48e18842907741340f38e7f1076248c2e585e71082210c3b2483b83ce39fc15d883b0b9617942f3876504d221042a088430aae1fdc251853314ba25dc53148438b721bdc5d9849b14bd21065368a5b0aae126438047f38fe60b247c7809e89930aec264483b9072172c41d8c591c8e298241dc5cb0aaa28bc74f48399cfe079a200c5550802380a41acb15227e124c595464f8b4e35ac70c86288c2f155c24d8c808a57241424b89088803100438043d38b9617a43b2874d0ec628bc327826917d20ff448243358b724172150c07d180d080e1f58b511499079e09481e71092080c22282a103ce260a150c20303ce113425682a10a5625fa150c203095a079c226844b0542130418d86cd1312380c2e38990854328f450d855506ae3fac7938a3e83cf0f4c19a82a10b96080c30b85e90eca1d8c0278e1503ce20d47cf883b111e211c81d85630a6e210a41ac20305420cd41e9861703ce172c2f48765009e1cdc41a88390ab232042008797152120e641d8841111e270c4234835866a0f4c42841e78b9617a43b2804f0bca3e7c0f3461787a60cd4101888b10ce223c43782a1178a1d94027886087a721941018445132e0cd630b83d30542172c10184390bca16e4256895b0bd23d8c546833b066a1dec429906d0dbe213a30bc3d30542185c2e585e90eca013c563461787a60a8441c886b22da20d21e9c86507a6080c225844d0542172c30b84a50a56264a30bc9290c2e1564247870087a7172c43485e90ec638543b28737040611341e984c10d9a0c6c3cb89af13e60d5c81d856313d90f4e1e9820290d3080c225899b0b9617a43b2873709820c6c3cb899c90cf219c21e886887a7112c1e9848f095641946404a5390a210f442a495b8b9617a43b287370872215422383e9109a105c19d831b0f2e215a150c2a110cb0afc35a43d38896172c2f487650e6e10e41f4841706361e5c4f142a18bca0a84101895b10ca219c445843d10d2223c16d83d3195232ac7e448658bca0a842e588650b862b2c7e482db07a632aa432c4ad10d2111c432852b1b8a42b4435495b840611144cb8203089611342f284ad12b6185c25682bb14a61fda4adc203089a17941f7895b14a70cd42e18acb1f922b3c16d85fb186a01324adc2030896266a30bc52b14a5080e09482031092185c101895a94ab156447e495b92fa17b43b786e71166227447e46178c2e080c2f2895b0aae2604351c2bb095e1a8a4adc5e50406185c152895b1d2a432415d848f12aa1a8e82087f68c2f080c30b89890bda1d943a687370aaa13dc8b487971306067c18d8a771cd9185e2f282a504061a8c15d8e911596261c30b89908d47080c4be44c989462c021cec4c90f2d080e2f2839d054a080c4ad85410106279c3b98b6d0aee1a8c5f6495b8b82201628e8fc88d6f038c06e8c0a8cb73f7c594858484074134101423f848a160455582e6840729541ce85cb0bce1d9435b823f033e23fc0f285590406432428b806b091e0edc4ad423f873a179415285330cb61504041846f1b2622d468e8dad03a22ca411f8bbe8cb729541ce85e50a82020c550865b189a038c06e880518152a8649190c91542431252ad04d0bca0e7474a82a51d4a3acc23785331fb6145c52a88b49d6715041ce4ea5857617042a080830bf218c449984ff19ca11ca68ec1d71a3929566d681bd1c4a295274ac2bb095a2c062a087f6919f0764580472d9f061cb48d8439da09a1794152839d1339115e02888ce873b172c2f387650e6e3a543a6855509ee3e4c3cb819f063623bc1ce8eb308ae3a92759c2dd19723f221cec7970636172c7528dc5133626541ce89969d4b462c4ca4e95933a3e4c749c8b5034623fa748c51d1725221e0f28563110d3a3624b8986924715642ab892291133a7c5d9888895932b244f5456d8e9a013c492856d03ca102c5e4848f08ea0dd457f4a919f3e210226dc3751521136626d84d88c9f1554327493b863e24ea744c1831565193e71084f70c9e39d60cf831b11dd39be24c8c809cdb23bc4c0480b887a202a735c2bb1cd536ce0568db28ebb028c3ae40e18bb60382554c633155134be02e8d2e92e70fb44b94e638c0a11ca079c49101e5301e24b8c069aef16ec36c44038ba2100a589c0471d810e7e1dd839e814b02945894bb3892e2eca498c0ab1261016611180588e4b05443924003843e000a2b3c21d0acd205e6c188168cfb041c33e49498aaa2522563cf9f106d23be563918511dd24d649a8d77088e2542527cdb70b1a)) (q (ReplayFast.packedGroup 6 0x272a48fc0232045235648f8b5b1299188e2f285070c7e28fc1bb897b0fca097c45582d311aa188c80448d584be18fc38888d5216928fe31f85e50a0e0ddc4bd87e504be22ac0bc886104864022512c76514071cdc500cf93025125ee0d6837692a315744a8466f996219bc39a4923a01206b22b6c2bd0ad91fb68b9892288eb16e423a858b0fd925868958d45158524c656089be910b27ac4ea880b138d2206500918e90ef2204442831f10ed21fe43f89308c9f141c512449f8332193a101c49f04050e0676f8380893b18f424e48978bf238220cec50303390fb61f68cd0901b43c481c43c59e92323a117c22f07891e8e24f8af6873f0c241cf479f8aea453a1c0c23510190dde1bb82b912f6245c16a838102de1fca1c0c5b106ee25ec48b8fe30ac2386c0ba817d0702280c08a88970f3e044c8a7479f8f4604a43cf8962912f16c44a3896115d24324380844b112d280e15c816f0946453c6c187e092f70ddc31a85e512f6097c3f183f511560b4c388497b86ee084467043ff87fe43224b0c65312c22bcc5958b3b1bf2358a4b1c1e5041d1a4621c8bf68abf2e1c64f81db18890dde1bb855f0b6227cc46489c702fa27ac40589d50c7e097c3218dcf1cfa1a42444d0090ac2258a348c88906150e761ce812886ef157c1bb869102511f267d38dc28d232f143b582b70c7e097c7d3896288af15843e443778abe16c44df8457025218fc12f89fd1b9e27645c283770d21115e2d889bf178a1dac37987650e9a27340be89e31baa2304321817503c6215c22b89af0252155c29d900913da24d62b0916e88af0c7c22b455f8b62157c4bd86af1192271c67b817d13d6126449a870092f7157c4bd817d0aba2f143b285b9140628f65e2876514631cdc638812894532f14513c40b0ec925ee5e28f630b72240c2ad817d1aca24222afc5b113e616c4485855f02fa26fc4bd89e28abf157c4df4a25864e0c847444a03940622fa455c2b91d8a0c12452c8a5115524ee15c8428893b12747f3483b857620ea3edc49b088224ea2d8c5330a822afc2e087db0a3213f42d885af0bf2279c72c47db957e18c461244c38fb6130c5fc4a23814e329a41cc09d1d411ade2d786b71f810dae1f4833306d60d161a2833310710676135819c94370d640124339859e177419c4a03945222e24e1ce7f220221524bdc49922e5238613482b485530aa45bd487d8c220862323c6471566111443e48a58ab6157445248ab9156157c47047dd8fba3632346c1550d1925de15e915292df006c00e850492cb2ed4722495b8bf23eda4aac6310b0908061009161220d083e66c8f92807b00f4107495384ee33c415e856114f91b1e37b86c712c915ee31a82d10af525460d18890929f0c9c57c494587e241524a0c381036a18a2499c15d0c55052e26b814a88b7131c22d48978b92225a22dc45b23691abe3578932927b2b7c249849b15d50e1e2468386926b162c448492789ea148a16cc92705860b62499cafd0abe25ba498c873154621da496c2c70586280a1ffcc810a8d097636d825d1d621cec1ff4927950e0afc521491b957a37bc6fa48a7914e246c58f49239902291a3d2ce351b0e1e9248dc31f06462bea453c32106462b8a448c5bb20b520d641a8e2b17922c3a1e5c3cb1aa9149621290611501134e29284d29117357c5dc8d0091133cdc343486f808a0d2a435cdad020a353a422c84514ca028c69e486990d2345468381d91b1521a66d18e391afd0d36021834c84ab087c12a48678a2e2bba12ac0a903b2014e12a8f8900a521960d1847a90c3027479248478b763062421c5bd0db61cec19185090b223ac2213c5e308b603e42134841898e2a7a41dc5fb09463e1a41ccc0b1279208e427849510a5122e39b874d0f2e3a0446643838706187a101c3eb04060c44245461d99961404502438795fe3f5c1c3812b004915b62ee915681df03bc09441e7877a24c2077c1e702ee03ba267c1a30543092c23d40ef81de0a840f38e7f09933a344c144019cea1e5a077c56d1072132415085e5099e100448d855921921c0407785c90a6e2242267c8390ada0a842f284cf0c3a432438080ef087a14dc888461d85422952267c2bb0ada13242f284ce8adb20e41508e0b054216e42f687650dee15544c444c98542079c30e84c9054220e4411856d0aae0a8438085c90a662242411c2a12192155c4c044c98542079c264861d9cfe25522b6ca23087a28922a3d08f1461132615084c90bca16e441c86d91ec617a486485c901de14ec44844c98aaa155c51344758bd23d8c6bb42a1854204a21e9cec71f7e034430e42a188ea079c26483d3151e172c15085e90eca013c2f28177099e150430580830ada151c3808559126a41322a3cf9f121d11d626483d30803179435143d383ce05dc73f82a10a8e0f4c2aa855912a6258421e904c87a7079c150854702ee39fc2e585e90eca013c640847517660f4c7cf896087a7172c20083d288eb079c0bb8e7f0542151c2e585e90eca1d340278847217a124453a86310ada253c23a8b0a8a8f132415081e70b9639fc0bb883b1266172c2f487631c2a27344f189f3087a2ecc4118547207520ee2aa85e90eca1d3439b83fd89ee380c73a8f928543079c26483fd151e0a842f2854102ee133c04191050c1614cc2b682690b9620ec4448559125a) (ReplayFast.packedGroup 6 0xbe61348623045207d4478848f0bfa16bc31a857b05f20e5c1088243165e28642e581e5205a18d417c857b009e1d342ec84d70ca10e5e15c894f02ea1f8432842699442188c15c848f0c7e28fc7188397146609a452d82cf11e909a62478623072e23c41148243165e291472482690bd223d43b28a19057a013c56c4a338c7e38c431188f1178a1d943b1874d1c2a04a430d8e1e9443188c2fd848f14d123c65318a2f0c4617ec17e48e391e2238a50ccb3b092e2c7247ac63f1bbe18a40a5914e91cf23d424b88e693673b9c182490f93c614ae24b89cc845308a45174351887231e41ab86c28453243c531852b136601f435182bb091e36045108a19033e0d4411486229443188c15d86a31b0201f42478a21033e0d44114c3b3070a08a41644a218bfa42245194a198bfa201a4d9c9b30d46278a4d9c4971365281658f84971679270e16a809e8a6f14dc04149b38d4627324bcca8103011b4627b85fd1366163c368496186a237b476a490f8b7e18dc4b0890f091e309c2fd8622921f10a44874961857614aa479c5fb190d186e24785fd11e6186a4a4cbb71421248e4cb849713350b4e1698dc68553040c15442918a1e0a42351c53f0d4523b68188eaa8b1301f44c6449f87ca25220c6c5890c2505a631f8e7d05aa127c48b8d6f0c4e25041498169031a2ed44c648a985860802402c3cf149214c23e2c53f03051e8e6da8dd303b234923c1c53f068d0e2624183888e5b11344a686c915691c9602f8aba8dbb02e423b87248d23231c69f89108be7008c791804d04f22e942f9891f0c0a180c29f87f68aff17942bf45af857217042fc86351c5915fe4e18ff08ae312b421045258ac615543374501833e0dda275c5bb135d130e29f8cd4881b17a45e285c915a1071e1618992836b18fc49d40cd8b6a06440668a96835f087c0ea8fa082cf3a4c4ce412b9492178473f809481bf011401f8472812b04ac28381af012a0ddc022891f0a760d2a04ac0df0bca0a9c04a85c31009025609580df159606bc18d809502ce06d42568525189d06d62f687650e6e1e5c3b68731034e11d42ad8aed15ea45c458341af812a3eaa0b3c4ad22c9037e283812b128e025406f81670a0e04a40d78499092a194c2eb87a3098635120d7c4750d2243220b3d0c11205037e0958507128e025429d80df0636144439d876b02ce270c2f64167812a31b206fcc5b0872201a04ac0950a0e04ac071853b1941025661180df0256292428385e5035e06d415381c701be007404a809721e6059c2758f20838f038c52480df035e1794283812b081a06d4153851d01ba170c46d8a1a836b248c1bb41af8b86292407180dd081a04ac28385e50ae615c40d780df054e15bc2b885730a0e0d640b3c40d01be059c879846312f1059e06e80e30b8618b42878025140a071c44a8167210506be1bb87e5035a17dc48f8a21112a01cc3c1412b8b8606bc2fd83eb1a92360c60680ef02560d64502412b835e360c6a480ef07d63034280862d025629d20d7c1af0b5e13cc2bf81b5143218b47d4831b0b0f10e436e83b58f2e04a20dac4ad0ff20ed418b831b057623b43e28938835f0fa46068507149206d42c38e65236206bc13c88a88b0f12b468283e9181a141c52481b50b0e10e42e185b5140a09b419789730e5a0edc0a38b9d12b617b43b28737025228547c989610bae12443294a7394e622da0dac5c311b6399402691b1036a06b40ce4337866e020a542c495154d2a060ae815f1ff10806125820082b305640a44a7d8bd62ca473c4655982a06dc10a44698caa08520fdc4691d1d072e07d81fb039607320acc159197907ee2f181fa94f316fc2fc862f1c6529de6f0809e94eb09b48134a5587d617ec2e190b921bd0d0e2de89a886630cc41a1850e8317062c52a47238b761c8a47bcb25092e2d12474c8f7092e23a2539c1a31201235e15d896686730adc19c48d391a6125c46b4a6d8a0e194c24b852b034622ea2ebc8bd0346241a12ec5bb064609720d4c5d70b7e06a41444a6ba27620da0fdc26d03f5253e26b8d6e8f1711443c5833d81c60cf47e0446588ca3a3a20fc32313710fb62dd849b129d0d061f691b70682038c20f4a63963227a252fca73092e2a1252ecbb504291f163e284910f7d270e4e1844b21f912ce7f182cf1d3a12cc8854a338bca3fc447cc357146523ae47588f894b727ac24b89d494ab35cc32a858494a70c8c1908a5a946b0dd418d8dfc8f1728d43c54a49848603ba523c07d05760d4403d8f5894870aec7ac83509197179428385449157232c464407b895e01ec80b4835895e01ec80a4623a12244f44e5458787da46da26ac3eb09aa161a2bcd0531d51090e1218623057218fc34d8e310af2147417982ff009a418c6df4579895e46247d44243848618d431184af057205bc0ba81790fc228fc5bc871085f313542bc8f188487188c25782b9048601f441a82f905ee3bb476a83511c662ef40c68bd1172d20d60ba82430bca0a8c59c45f7923e216a2bfc63f1c5d090e0be8175129a05e4108863f0afe218417b82430b0915fe31f862302ea05f425782b90bca0a8c455825b0afe14ec2378cb90bed15fe0b7862302fa0844094855502f212bc2838a490bce1d9439b874d0f2e0c6c1d78a4306ea20d42bf4a43a206027a51fc5a32041253652984450896))) (q (q (ReplayFast.packedGroup 6 0x29c6f286b8806b369403280671ace0aac6cd40339a1234d46d080330dde34246d08d3500660e8c01a831b00b2019c0348d9b1b520ec40fc83090fde288c194843f06e236b2019c3a30cce1c1c33b8033140e07d40fc8d7b05f236c202ccda11a120e8c01a831b00b6040479a89f5152a022c6a18041010a0164218842d184101660238c5518ae353c435808d00b236c40bd830707e610ac19585070bed02360aa8268810b350c02380210182030c6a7886b1ace053402c817b1b6101de1df83bd1b6208dc6d74071874631ca036c077012202340478bb5016634d46d0806d03ea07e46cd819903d901b60428667011a023c0488bb51a6a3424014806d1b5602845c48e1100e2369c6d483911e8d02160428d43011a023c0488bb51a6a34240528f3513f6022e081810701fe353a042c08d011e02445da8d351a1200a40658daf00ee169c2d980a51b56022c62a8c57018a04bc6b38151010a02bc0c7885b060e06c40d585070a2e07d46d383a317122d2419540af811a023c0488bb51a6a016c6848029016636846d580cb1b5e0ef405280a1152a35ec4fa884503fa19641118f1d1b62384403880c91b5102160598da1011a023c0488bb51a6a34240528dab0082010c54a8d7b1b4e27d40fe81dd171101b62388dab019636bc1de80a5014202bc69a80b31a12368404284e31b5a08742168d4f00da32640668d6680db00a4023805b0d2a1a5c79a8669025a27d4123806c819b02cc6d08d09014a033409786a90206350a10ec0cb1b5e36ac2718dad02aa02262168d4e810b02bc69a80cb043a0214044421d814236ac05280cb1b5e0ef425d87270e120f7a0a9c3a322b61ae2066c0770b4e16cc0478c5503ea07e40a940cb9b5603346d382851a12380432b8ef7086a353c065881d1b4a359c707821c850b3424212838a819b36ac06683bf045f06fc6d84153878a366a066c0cd084a36b2066c0cd00ee10e4684815310d6041c142866b1a85054e0668d09019701dc0528091011a023c5da8d3513f6195c77b80cb1a9e20746b38cdd02f2134482340cb80ee0a14065817316ad0336048808f011636940578d351c4e368411080cd02a610d46a7421d825e350a066cd090052016c03b80a50142299454a818f199d01de0668d09045e01dc1c5837d0116024403b808f1c4e368468480a5043a1faa1c5c43510d50df603b8dab07220e646d483a31682369a117c42500ef36ac0488c5518ae36bc03b84e31b5a0dc42158423118908a61b9886e843b07d40fe81f9045235ea064c39107460e2c1888da680ef36ac6d783bd071e0df46d48313045e34d40588d091b42088c10e80c91b62366c383838b1e6a01dc1d586e51b4e2a543cc422f9b5e36ac1de822f0cda1c2c064422f9b5e0e3c684837d1b5236ac1de822f0626029411180c91b621c1c1c58f35072227d4123867686fb36ac1de84c90e0e1c1479a86ef097a08bc111821d1a1236c40528dab037e369c01783930f320c241be832b03b6083a264c0a51b5602841ec83991a6a02c43aa8da0871f022406640ff885a36b2064c0a51b5602841ef40899b5636bc1de80a50142016c0648d4f0092055404440c99b5636bc1de80a501420244047808b071e34246d08047005213246d4831309a61df46b380c91162015a064cd09005236840528dab0142022c54a80c913f619643308f1d0e16133c03740c98192315462b810101fe178c21684311b5a216c0838d4289a702946d580a10e060f64267cdb3074636c40df8da6899334240148da11b560ef4052808f0732288c7a881f503f22a54114cbdd1b35022637a80890e0611c41ec8391073208a2052cdab014a36b41cbc3671a1108a67338da8814b02440528529045102960488c5518ae10941cb8da70a3e0c3c5bb851b09a614b421684231a9e0294117c0b31b41029605280cd815e34d2052cdab1b62088c1228daf02aa01241df80a10122315462b805b1e8208bc3948da50ad238646cd8dbd014a39340668a94872f36ac1a8c3631a110be63728d9a84d310946d742299a1236ac1b1851f1b4d080610082f9045204a40f28d61049609a429f835084d30804138826901de23a21a8c201045204a47cf86cf0e6617f448784f7072e142a100c4c906a2135c66a8525040209a41148b4711ee133c5e284970ede2a4c53844cf84d208a45a388f712922a0a100c2690452080449784cf1c9108061348229040214ac2e38bc5212a1dbc5498c588a5709a41618a5e840308a429581e5040114ae13482290b8e2f1484a876f1f4a3162100c269045217f452f8a0503460802292c26911d623a448c88d289af14e429f839709ae238c47288eb04d2234c161852511cd135e134892314b608a45088e1f121e42847f0435186a2135c29f8a6289af243c11481f514da04a47c987350e7e1d0426b435186a204a429587650ede1d3426b452b9c3a17b226bc6e705f22f9411481e50bfa135a1a8c2290bfa0be412583510eca1dbc3a686e705ce0af409481e509af1af48a989351c3d0d462f2862320e617b41a88e1e85f3248c134ca2f11e2179431182b9045207d413482f9144218fc21481ad072e30dc29d8295129a11bc6224397845207d4536852b0ca50be631f88f104860be41348623045217942fd82b9072e2cbc7248a1914163ca429d87631236305a1cbc5c11c59) (ReplayFast.packedGroup 6 0x14fc42b403b87ca0f4a01ac1d31fbe084a019c25f056e0b3c48b8d6f0bba0b540af816914b9002e12582c51ebd001e1b38d88800b00146d3836f0015001601a8dad00160d7c0198d431a1200ac0028da9000e101402c8daa806b002c1af8d09000a36a4003836d1b56369c0558e010cc21c2c07a400b9a12002c6d3803506c636aa01ac0351b5e002c6d38d09000e00ec0218e5d0cba01c201dc00b1b4e00146d4803b072636aa01dc0070066002c6a18da71b5a10140028da9006a36bc1848d0900560ca437586f10dd219845e989fb014a359a01ac00b1b4e34240198d43000e10d4212842f023e36b420d840506ca21ca005c0331a86342402380051b520184003806d037e36c41e18dab0156002c212842d1b5e353c02180b702aa1a1478390ef11421c9478e821b044636946cd8da105ee09940fa82091c2234d2005c035001636ac0028da9061e34240038dad06ce00fc6d784e3153a21d473f803a807f36ac6848dad06ce00d418780051b5200cc0038435085e047c4389175007500d66848dab015600146d481bf1b620f0c0198d430056001c0368391006a36b41b380550cc21c2c50383d91b42138c6d7815f086a0f3408f81c3011500d66848dab015600146d480331a86011c030800700da10942168daf1a9e010c05b81551e0e43bc450821b044636946d082f723620992005c035001634d201ac03309be00146d481bf1b620f0c6a18c5518ae339409884ed1ace1b746d7403187a21892002cdab007e369c00380050cae0222002c0051dee00c2002c005006a36ba002c033001634d403783ab1b4e350c0338d67017236ac0038dad11f6001404640719c0236aa037c03f1b4e0f240198d4300ce359c05c8dad000e23ec33d811b022a11c409280810cfa342201fc00b007e34d2033c00b014900d66d680331a8634240158007040e36aa018c425008636ba005cdab014e00cc6a18031000e02146d680351b4e0d8420286b900e2199c00580d4806b02146d68dab0066350c01880671b520e641dd83970069019e0428dad1b5600cc6a18031000e019c6d784e3077a0242033c06f061e342403480331a8600c400389fb00ce0e44733838908e201fc6b3409196c63422042cdab0066350c01880071a122da46d3808500ce0e640488da8810b36ac0038d0916d2369c053806f084a36a46d78cf50cce3c1c021c0331a86001c2168042807f026c0198faf0066021401f83ab062215041a7409b80da0eac74182bb06e6320c46a845308221fda048c0331a86001c0378425085a36bc6a781551e62397432e89fb1a1102167d78c8280df01bc0488d0880df36bc03783c70136399c2388dab0066350c00383bd0146353c34683d7010a02960988d3481370f1c1d58dab1a6a029c1de80850146353a042c05b0066350c003806d016e0554669821b0d7501be684809106be00cc6a1802b000e359c04d8391075636ac0518d35014e353c042806e8137322c7338a4d0a660d1a048c4251b5a0d9c6d5407f8066350c05c86570cb2046c78e812500da05440a78daf1b4a0f2433f8e3d0121010e52b8d4e80770e441cc8349007e34d2019cc5718aa00cc0218d3500da00ec03f80431a6a00cc0a38c5518ae2e7203fcfc900fd02466cd875d1b41010e68480290122369c0218033000e04bc6b3809b1a9e1dfc6d5830f0146019c1c883991c7636a2051cdab1a120d9c07f409b817a053400386b31b56342401480a3000e198c32b8cf500de27ec6d4839106ce0c446628dac812334240038b691b55019e4fd80a316c900ce0338da706de00ca033c0671b55023632e80899c023422042cb9b1039019e6848007027a0222019c00700ce369c0198d091b56380432b8ef7085a02146a7408996d234d2019c033105e3fc46d640678112019a045cdbd10f1022601980430f0a144c06380c500861e14187834918aa315c8d790550baa0cda033c03300861e141878349025e359c0728119095e1a8c3ec81bf1b6236b4033806d18aa315c1ed8231046a366c1558da480cf34246bd8391000e368443186610e161de46d540339b5634240338dad0112353c1cb8007025e359c40e8e5d0cba00ca044c0671b5a36ac1cb80671b5a36ac03b8007086a36bc271810b10e9021640e812f1acd01de1b78dc480cf11446d58455082a369c0038d0906c6213202cce0107260c243768658806727ec09e8d34800f36ac0038033027a350a019c08b1a11001e0808c5518ae00cc6d380071a9e016404d8d0910d6040c6a18415061e0db41a68e5f06ba13ec8d78e4280b3001c02c886b1a11016602c80071a9e040462a8c571a12040c6a1806709de32f2033c0590606001c6a78c551a12040c6a18c570e35001e0ad8101000e3b440334007800e019e6a18d09020e03fa003c0590066369c69a810118aa0c3c03b806500ce01a46b38d9b1b5234240148007045d01de0218381052101660198da7061e00cc6d38d0900ee36b40838d4310d619ac2f1813f01820d9c69a80a706de010c69a8d090052315462b8059069a0d2c207839100de199c79a89f5152a1f942fb4077811200cc6d38d090206350c0978d67029a105469a8d09008e368402d81bf0fb236c46bd8a9516a901666d08d350a2e35ec54a8219114500d60538de500dd00ce1a88d35020231540198059070200d202cc0770746)) (q (ReplayFast.packedGroup 6 0x2802057cacb00cd01fe743885480cf019c4f2807f0a7227a2033c07f13d214fc09489e31212079428384f900fe27a445f86531fc2165c1078735133615842b186c50e5627ac0338fe3130d01fe484807f0ab204a203fc0af13ca01fc063848f017217e405789e50b92242409484f90bd21d943b781e50e9a1b9c2a6856114d2266c0779153057a441c45f40c7815e33344f240c3815e01c412140b99212179405c80af13ca335403fc07f13c502e62ae8cd513c502be29989e3015e261c2e589090aba1c040958200815f14cc4f18909117e194c0578e1b1336092c23d8128815f14cc45f890913c628f44f5407193ca01c4053c555025101c6844819f0bca01c42c485070ca501c64de80a71c3627940388327112e272a053c9bd025213dc2ad89e913d61404800407f8ca64222038c9e90b920212037c3e90f15019e6e8912d04ed016601f8067109e016442b803f0086217403f88550932150c057884c80b3213c0048855093214fc42e8541109a384c7b185b90252155c36c403f80b20324061803f019201bc426405980b2213c063853f0172029c42c406da06a337a02cc06d109e032402c406d818e150c596806d109901be038806f0251031e42e80c701872174041804310ad01c6004806d90ae010c42e853900da216202cc39100b2215400484a510ae010c210885c80b30e4442680590986215a037c0c9109a030c021806f10ba01c4229869d174d01c6021885d109a01bc42a8851093e01c447988528187032442680cb10ba14fc29c885710b2033403680c2819b032442680cb10ba14e442c853f00da032442680cb10ba14e442c853f109e029c25284208197010c223885700122152064c54310ba031e021854110ad030e42a8059909e126428380590173215c021853910b9029e42b804310ba150c42688510936300a03fc0a700fd010e2f2804280ff02e403f884d0a8601fc426884f0ab616ec42e80c318fe3d8c19386df10a2214c2318b3480ff17e44278cdf0e761dac06185bf00fe3f2441b40c3a0e62172057c321015730ec09440a78a0e019c053884e80ff0024094884b10ae07d4419808b054101666018858808701fc42f804310b215bc3b98a490bc2215402c87650bda111c1ab884c80b3016419a812880b301643b9885480ff217402188590b8e021429d884d064601fa021c12910ba02ac425804310be158c6ad40438b9202140218067109e0c9c5658850815721742e4812909ee15545248e2320e6067c3b2874d0156217c7f185610a9a078c5828643106d02ae42e90730eca1d3409484f70aaa1724711819f0156158c365854c815721742e38042814f17e442b855b014e02ac0cf808b056e030c4288543109a0c8464382fb131a123c29c885500d621641ea83a91de6337a055c0af014e215c05580c310a1031658281288157215c2ad884d0642144439a872b0d8a029c41980ab1092254c05c40c387da02e629c8858815f029c42b80af10a20fb429e8858815f029c41988570ab602ac29e884910b232c439a86c50e56254a055c791052e07ec2328339109a21540d6808b07aa3642053c857072221741218377006606b2051c5490251021e2b186170e8e40ea025c1290ac627fa004c0a30a7e150428b8009094e38fc0a187f6801312a4004400d83ca22a2004c17d0a7e335400485c10576095a004c0a30c7a00242c285411d6a1ac2004c0a30c7a137c28b854111261604299859d007a00247c3820d0f562dbc26186291d6a397a004c5fb04f23b7c78f86890d2603ac00486730d0e30d41d1800d010e017c053804b0cf1028e29f80a2814b13f428c4081938a27fc04089de8147150405187730105028e2d88cd50aea15dc3e88bec8137170472a40919a5622ca046cd4513e5022e53588568113067c10740859c0604a2040ca85025101be033885f00de158c42c853910ba171c6db807f82562142037c60f0c0a182c719807e80db019c094885709f2217c2b185cd00da1d0c29040678bf2019c09489550ac201bc2a1884d0a7e215c0388c87057601fe41b8a6b12c501c625584a1094e2144429849f10a901be03389550ade21642b0885d0b92217403785e90eca1e44033812913ce044c38884af00ea3a6424583b310ae0c442e083310a262514674406f80ce01bc42e8a4910ae14cc0388859109220cc15181bd000a2ca47e6407180de03bc42e406f909214e442c85d100ce150c426853f106629f442b81bd09ea001414e8fcd0ac2148c094874300db1cdc2458f0d09562142033c58100ce212403685391cf221644198a7d037a0014178829c80db019c424885d1492215c29988331fbe0a8c42c81bd0009019e2c082450c62019c0368fe31e86215442e884b057a0bac223894d0d922132036c06710aa09142ee87910b0214fc7f18e7900b2215c42582bd05ae0b9c370840b106e279c164406785aa17743c88aa9099630c202cc4df04022b2c248885309be080402c812910ba3524425803f106e20cc53582a080b3016403385af1fc6292442b40678922214c26f82010b8617e41f581f1181a123c077806710ae1e6c02185c910b206741c340678922214c3c884df04020cfc35b8a5518990166427882309322fac42a40438bd21d943a6812909ee155441b84090252380c2f48765106e102c247831b06ea0e6c1d7884e807f) (ReplayFast.packedGroup 6 0x1be1f4844f0382259411a823b1da9006e73f80db011e178c1f485c3017a006c565806e8037006c031896f1cc616d2037c0791b8a0cb41f4833d02ba0374037809b0bc6170c01280fd1cc2065207ec06f0136023c2f1918300f237141f4833d065a057406e802500de026c04785e30b8603f4087819b0bc6354c0db8dcc82bb11447d7406f8b8605742f18079011e0fa405e80db1e2225bc037819b0c85057603c84510d92023c2f182bb07d218042fc85a90bf6180c75f8419082e436c02680dd07ea0b341658a77021e44da05ec35700f302f406d809b05760fa403c8603083a398412f82190e1a339a03cc15d011e0fa42e18ccb057602f406d80791496084c0c081898eb23f020c0c2bb0b061a6a03cc2bb1d7e05740478f110a4e0fa42e188db0302177c03c8231174a178c149828b01fa3f6203cc2bb00f208620c0c5e301f62e94149415d81b603fe04d8544817b038c15d8ebf0bc60fa42e180bd02ba03fc0ca88d081ff057404780bd1e22036c1f485c301fe395c28240ff81fe178c0478293017a3c442d2815d0576170c2818d9708260bd4309415d811e02f42f185c3170102f607f82bb02ba09c434186890d0200e4024818100460c1c23981371e160e343ad80bd0d0a19140c2818708f21a1a0c0c5fb0c0206040c48379009a00c413c8584831317ec2f1869f1cca3d1413c830a83031a0428e85fb04e2146c732804d04fa3d343438279071a0614185821f0389057615d8ebf01b6023c1f4841503120c3c25883cd14f60d2c0ae85f90bf6250c44a8745042608ec566816b12c905763168f10821f17ec732851d1dea013207fc0e3013603fc087825f054d043e15d81aa81ff03ec15d8ebf01b6026c04783e90b86147430e854481b72e3425682bb0fee026e22990d301b60cfc199833b013618042fd81970a6a436c026827f1d4d026e06d90d308a6023c15d83e91e22026c28a8ebf01fd036e256845321a602642fd80db00fa399408740db86de32ba04cc2bb095a321a040c08113ed023e135808f0132114c22a845113a20aec06f807908e601047e1409987d2283a047c08f0b5a373a047c5ad05762e4c15d808f0a1e35f41818316811f18fc304826b003a036c0fc826d057607ec0c0813d011e026407e815d10f60a2450d84688303182418a408f830232f404781f083f7182413582bb03f507e6136826b05760c0418b81f9004907ee239813d062907e6180860904d6007406d81f9229a0a9a0fcc26b003a1824037826d0b5a07e41978345082a32ba0fcc609060209ac00e80db21360a9a0d5c13d043100660dc8584802f18c400c85330a82279c1ae8023002e309427e851903560aec2fc8f8702260b240b485851ad601cc6e041f190f6085200cc0110a82006c00e80190a66394a0eec4f512a1074e121868a80ff07740e988b902fa01fc29f85430ae222dc45d83471c0907760e985431d1e3d940be829b0a7e15c429c81dd03be0d740d6809d03a207c466d886883e30bfc7b241df8d6240220eec5d51d1e16fc2f9826e83a718ec2df82fd12763d940e1ce6512bd06ee7ee837e837338f44b641af8b7623020cecd9920ca156c57a41998c66133449940e181c220f20c7c5f502f712a4141416993ce044c4e1415b852e1472006c5590019054624884b52239053e2f080948017173c005414d8bf623b2096c4ad068104962248dfa823f053464c411b89421352083c313078e3c6c3ab40ff86760daa06ac5bb1cf5033615d87f2808b011443340cb9b8e1e7a064c009135d02fe2aa83fc80e300b470681ae80cf019c057807f13d2032408088bf001e261c12182a313c614cc4f281bd0195003e03f89e9015e0354007807113c5003e2a080af00ce033405780c900fe27a406a89e50b9226b422685e70eca1d3405f800f1fc6020a05fc0670bf61a8c09489d701fe26f2007c07f13d216c403380af0c7e0adc7c3848f00fe032408088bf13d203544d6844d00a227942e485e70ed61aac3b2870f0b82097c17281f50f821f0c0cf8517097e07840ef81bb0372041c4e5846f0f46389469180ad1e9e09ec192831d04a6222c36080bf001d041e0338e69015d03fe27c8d2881ab14cc03f89e9015e386c4f58bc50ed6019c12f82b713c6222409440cd8ac24022064c85502ea02ba03fc0af00fe14e403380af01923a3c0668fdb03a6190a066c067015e14e42a189ad117e01440648e8f13ca261c0de81010c7e1a1c6858dcf19b5032e59c85eb0009032605780670a7e278c2fa8543135a22fc02885bf0c7e0adc28e8613019226f41908d1908220d1a064c5bf015e18fc719806681730a5c19c403b8e1e1c6401d40af825202e44d680c913d2032c4de8557015e1f6c4e540af815e2794066853313c5033606489e9015e04ac4f240cb819227a405c8129015e27944d680670d4615fc4f1812b0402293c4e540c9815e14e44f240b9815e14ec4f240af8a3602e405789e923361dbc37389eb1ae2266a05cc0af13d6150c4d6853f13c604a42b180b91592392c3c3873719be1e5c4de831b183502e64d68201108e272a057c067017229e405c853f025226f405c89e3015e272c74589d711ae019a05cc9e90b72172405782010bd21d9405c89bd0252031e2ab86f6817327a42e485e90eca1cdc31880670bf21a8c15d8e3300fa278c05a8219033e)))) (q (q (q (ReplayFast.packedGroup 6 0x1345e287d51c36030a06dc09b01b6013207fc5330f9503f640f8bc1101d038e121809b0fbe172c2f4804c81b714cc061d0730f95026e3d9809b0185016e030805b0ab631ba061c7650e9a1f1c5ec812881371d9404d85c10e9a018402f800901863f8c70d856102521f2c27c855281871d94007863f0e32017403087d508fe24ec3de409b809e017402f88e10f5d01363e7809b01b61ecc026805d00be1f54632804f1ae9013602680c301c6277431785f90b7e3392071c62f0ba62502061c0c321f2038c24181650af1038e87c862f0b7e3fe40b18579026610a2061c04d0c5e174c02e806100be030c4a08d6881870134061862f0bf216fc09c813b0c25030e31785d300c2016c02f89411a6d013602680c300c2016c6978bab057604d464340c38186016c026805f173e235c15d91211ccd030e07188d7206641dc07e8c150186038c83b804d00ba016c6988d331a5a18643ea40fd91ae40c2071c15f11ae01340718c350baa018402d805f1a6e34bc754801f079a1374317862681c729e426e83c91d91037e15d8217042a0dfc0ac404d809a3c2c06f84a3184d037e06f862f009a3c2c03e80e31b9e08043dd87bd00ba01845e085bb0e3e435c3db40e38a7e1f1a06fc7d50576259c0268f0b0c6e373c100807d01c6037c07e87f5100616f43ba855b0a7e205207ec7b300ba018423f87210daa017c63240e380ba018402f87e91022272c3698c6481bf017402f8f2901be1f9c632881e81bf3ca438b805d00c2017c2ca8480809b04ec02640db8952036c026c04d184d030e81890491d510136030805b00be17ec785804d173e030c5d5404d9e1625742fd807d0c922e940f9804d013a045206dc09b0f661e8402d80090f8e14e43e584f5040a1e72061d049029902f622c807e8137026c3e787bd017a0174030805f17821c743a582b901861edc2578ca5025217e45ec87d50f8e406429a87ca818701fc21c806100ba39dc18f845d0f69026e04d87ce817b01fc22987ba81370ae431d85bf0851026606d80e301be026c2ae81f5017a030c07e831b013212444f0877b0872351440340fd94921f5c2e1855d21aa11d44fc849113c217ec1f588db0b0e04b205ec0db1cfe038c04d839101be036c2ae81f50a0e019c02c89a50fa61f543968fd50bda1d943b787370e9a1b9c176824d049204ac4fc90d5063602642488129183a02f4160856506120e52071c0df01b6026c07180fd01fe2c0c24c8a271cfe457444d40ff8256036a07ec0e301b6037c04d812b1685038e06f80db0136141c4e390d506420c6c6e28ab481bf171c2ae870101c6037c0fa80db01862f143b2874d02521244443812b13b5038e06f8d4901b5037e06d80df178a1d943b1874d1c2a28a4057849113320fac094861b0256267a06fc5c70bd21d8c70a855d0e02019c06ec91509c23e0206dc2010136157403391731d0a275204dc0670aba036c2f687650ede1cdc027874d0dce037424782010932026c09580df138232c418c8e7f130201641768fd5057a454c2b080bc81bf29240948a010f2e0c6c1d78375179223340fb856112ee0b9a04dc0670922026c4cc812903ca136c5e440dd81b6289c2f640db81b61d94033844b00b239fc100840a81b7019c22580590a0e111c0c190731cfe23e205ec129162e280204dc24300ce026c2f687650816225c100409b8896016414a84b28133432421c8f98810305bc32840798b8611bc3618cb680df04943978cde80cb12b415d801b00de1fdc03284ad057601e400d814900fa0fa418a818880f3020400d8e7f00f201bc56580011cd20a9407789b505b60f3c6ee8d1706ce376a040c079159600040408e6905b5023e137835c810301e473484150576006c2568e7f00de2b2c00082a50fee0fbc4028dd71a2e0d8c6ed407980ca39fc565800107d201e420a80790d120e342fd842d084a399435286810ea2047c34c8693061a0dea03cc5fb0b463994026882105b6218421b817d159901be565801b00020fa42e1845300fe02642d682db020e0132032c06f01ba39fc000808f00ca0a7428e85831b9d019603781370576086407180dd00ca01e40128215011e000466380810c6e006c25687f7123d02066e7814d009901be03780810042023e4fe81608103006c1f48fc1095a453415d8081011e1fdc1a5408f87d23f0415d801501bd0206037825f07d2303403e86a3148501be03784ad1cfe31b415d808f010201f40ac82251ffa3b52047c4ad229a006c15d87f6810312b473f83e91f8231b400d82bb0696062485b81591b9101be1f4830f1f81006e1ab806f003639a203ccf57043101be6e2833b0a86413c364806f00f22b2c040407988a231dc6e286c9025e080a037c00101dd006e00085f90d9217ec3018feb21b6013443083570a3d00061f4808f0136006c73f80010d923714196806f0bf638ec02683570bf617e42f18eb700f2330414783cd02d63ec426e406f8036170c06d80011b8a178c1f48ab68003036c07f84ad0002170c2f1801b07d2064406d90b70361000630185fb07d20d641ad8e650002107409e854e80030fa400d8603216e036c1a588950bf6399400085f91cfe09c40378acd017a2fd421686810d4a19d428e86a1016e018413e81550782153c3438279041634341858efb1e0102f61f48e7f0bc610dc03cc0fb021d) (ReplayFast.packedGroup 6 0x25fc0948035029a22dc0438992806b146c0ac82bb006a22dc0a680850b7e18ec49d812912fe26ac0de8687141a38cc1a18a85134d0566042853f019226bc45b81dd1201053e3418a0c819303240a6c0850f8a26da064c14d0192123c042890112fe053c0ad9050829f22dc04289930a7e26bc0e381450b9a17f4725866f1ebe1e240ea8739124d0536042853f135e13d416388b7080605162b181288193021429f89af116e3f8439a8741010a14fc4d78887025102164da81450192141c0428a48828b05344d78145136a26bc04b8082829b26d42dc8a4901363d8c0a680a70db1053610089b50132141c0a789371a9205320a7c201136a0004524414d830626d449f8919124102164d7808502ee01620a4c6cd01b5051600b80828227292410083fe80f701ec0d940db81b6025a07ec43d00cd036e00b80da81ab110406a40db81b60aec6c0807385aa0aec03940db8b72036c100809b0eca1bdc00b8a1480e705a44f3811304c201ca06dc09701361d9406d82d50bb6132c00482bb1b022fb206dca9b0b7221043fc81a50f4a1bda065ca9b176a2e84722409781de00ce04b81350065025e01985b11d7a3382019c63505a6025c0bc803301f9025e0be80330c6a025c0ba80db0bb618ac25880650402139c03340978066385c0bc817505a20ae404b867f08662ed46e080650fc1025e0bc80970195036e03281d28197166c80440338066225c0ba8fe3059e0ae431a897b095e1f84065405f898604d406d84c30c621a8c29f8541001204bc41d89b5025227147f889d313be155c02f413b931e06f44634135826a130a09cc23d20c615f209ac7e319c104be56580a58cca005c077853f0fa204bc09a8333014904d6299854113ce0d72097c3e90bb617e42e0819109ca04bc5ea8fc0825f01042fc90de825b026c3b285b90ded043e364897a81ab111c4e5409b81aa05f404d40d5821e026c31e85ed087217a42e285e5025a0354253861f04560e0c3a482df098a2ed42b981c90b0a354c73282790b42050c5ce40d5825e04d40878bc5025a026c00485ed15ce04ac5788139154a2b5406a8e88827311045728b270c9e2f3209ac10f013600242f68bc5135e11340bb8898825f14ec096d19b021f026c00485ed087217a42e485c50b16132c54d917d111e131c366845b0306187c5ca844d127a21fc528893881371794096812f013604b409785e90b922f1409a812d021e04ba09ac54115a104be09780010bda17a42e48bc5026a111c09c853b12ea02645a54139935e026449f4135967e02644b4412f8bda17a42e48bc50bca2b1429d8b22825b04b403380170bda17a42e48bc5087a111c47c8e88825b17b4033844b1cfe0162092c43b108501360268b12823f01347704115809a2992066c04d0c89025602684b8810b045404a85070306047c4db8129178a171c3b28085063629cc092812b019904963a684f70aaa23ba08fc4a9023e141c0c1840d0eca26dc4d48129136224742b1848b134d047e2838183081a1d9439b839c822b049408f812b022904960808507030626dc44085c71c4204a208fc0011201025604a88ca822b15745584095833e178408085070306280c3b28bc50bda025432340ff828a14746728c2700f100d67ed8034819b2374190841e818714e44ed4007800e03fc066862f0ba636ec3d581b8800f03fc06686150186141c29c8999120e06b42eb8b91117a1cfc12586ad000e0782070c62f0ba617e42df80e0800f001c6c24107975a3c8207fc5d30a72033428381ad051a29f408387fd16f22a5445e40cd819a063c08a408f93ce17e404740cd8c2a2b2c07f4073819a01cc15641158eee18547ad845901fd041e2fa807e81ff27240618323040202aa071c07f1341030e4f080c301c6060c2a189de81c715043e28ab88187038c06140fd84222aba071c7bf19c1030e06189ab01c615044ec40e39376156c28380e3103217a438087650f1a1cdc565812b1721038e4dd855b034e1c0429d8c128187030c0c1899913b214ec4ed85c920e61d943b786e702521554380848f0916158411f8954818715044d5409b86be020a030c28107f5017e1f28d4080bb2f7c5ae81051775016e12f896120110136071811f01861fec02687650dfa017402d8808809b03f4061810700990176071811f01861fec2ad805d00be1cdc0278061063614242c982b480c31c64030873701fa038c08f80c30ff6013404d82e501de32746a584670fe2337c0a787ca80c3047c06187fb00ba01841f183eb1036125424040fd81c6047c06187fb009a026c17280ef013220943d3880b01fd030e071804d17b21d3c7b187330bda1e5c21c831b0186308c08a40c3809a038c5ec874f0e661e5c18d8f63178a1d4c38f811f00ba018406184c115ce03f208fc0e3009a026c17280ef00ba01840948bd90e9e1d4c7b187330e3e2f142f485ed0f2e10e418d8f99022a030c4078bc1088a20642138794822b018402f82011ff5041e5e280c3106103fe000880881c703fc07184c3105503fe071804d020e1d3c7b18bc50bd220b42e480fe820f013407181070f96045441690050136017402f8b1a822b0134087c5e50a6d041e030805f09f240642a8882d0ab2155c3d686a31001038e3e3804d01360b9406dc01701dd030e02685ed087205ea04dc0db009a1ecc071809b0f66)) (q (ReplayFast.packedGroup 6 0x3d6405081ac806f00b401b802b002a0dbc1b8853b0ee2181c03085c10c1e014c32b8ef700aa06b40c581f500e2017405080411eb1028603e906080bb005402e8bcf17b62f2c5e34055805a00ac1a980150c0e16142b0853b000612c42e0860f0b7e0154018837917c604e4109869100af403c0464055805a00dc015836f00c2000c3068bc317ce041440e8c0f1e7a04dc1db405380560d7c00a85c10b860154080810500ba2fc40dd80b5016500b600a86070b0a1584015836f06e214ec3b8806100060f341af860d0b82183c2df85c3075e02a401684bf04720904029807904261c1c2be8f3501b61a44059402d806e0054015877106be17042e1802d0e0e3cd4050805500ae040402e81bb01ad02860508078815300ac00184b10c1a16fc2e18201093a07a48cb4053805600541b7853b0c0e161400183cd06be170430785bf0b8612fc11c824101b2084c79591cf01b61a446218193187900b600a802b0ee20d7c2e0802d035a07d4050807100a600ac1af8015193603d464b407180560d7c00a8070814300dc00a85c10c1e009c0178f59027a2f5a038cc95119e3172029c8cf18be03d4631402d802a1dc403c80d700a600b4050802b06be035c02b865f0c96195c7788ef717fa30fc62f8105103a01c42b3827504aa307c1388c7d19860b94663405380560d7c00a877100f2035c02b86571de216dc64a8c5d187a2fec10f88cf04ea04140ff8052814300ac1af80150ee2035c02b86610e16195c77885c10b7e00b407a8c631886300410f88cf04ea01c4082805303ea1ad43484061886a000a015c02b006a018400a86070b0a06fc7204061805600d400a86070b0a2e0c1b081bf16f900ae01580a9170d00ae00180150b82170c1e680a10152327c66b834719220c3c456843507222ec41a6909f180a2f7c030802b188902a62128002814300d41b18003084a33aa030c52f01ad014e0548052805707f4154400380c200ac5b08003085a2e1a030c02b0006005430385850ee2028405780c1015a00542df803506e20dbc64f8cf3196e335c1de82a300c200bc13f8c671992055c11081d9022902be00a86070b0a00ac0508003015e03062168cea815f005430385850056028407c83a101ee000c057803508be0b74088817f01d902be00a86070b0a00ac0508003015b0d8c0df842d19ad02862cc859f18021b5c01a81bf06c62fea016c01519362dc40748c968057039c00a86070b0a17042cc85bf0b3e1b5c2948544805300542af40038b32167c21c800301ce10da001c0150052000c3b880ad16e100a66008029006e2f6a014c0c10b8600ac6ca8028805704346594029802a18342e0860f0b7e170c1bf91351966310c1db8219054e0ddc34840038c0e183421c84f10b7e170c0018b8b16c20ef4271803716ba03040858d950d8644d45be835f02a62d62001c0af06ce00ac01687071e6a3cfc00181011c0234444fd86f90052045c0888bba805317042e18cad186e2e8c0d6891f00fa2ea2001c367006a10e400a85990b86167c21b8037000632340678e0701820dfc01780b5186d000e00a83670c0e16142df82a300c209c401480a1179e000c5e3402981ae00a40f3402b802a0d9c30385850b7e170c6518c09005632ec151803700c209c407d8be118d60dfc0388c4680570d9c01a853b01ca32ec08080151946181c086829517c2196c015825518d503962d085bf19760a7c13f82810ebd02be2df82e5015e302465d8111054d02be17286070c1a10e427884e3015d00b627183bd0b82170c1ef83dd06be0d9c1b083911bb100a60158029005a2f0c09e8b9881af035c0728b6703b230aa072c1db16d5035e00a8b711866075c62840b583b628e2059c015186602a42df888300aa30ac0808105186e0a8c1408be680f301e45be803916cd02862e085c3021a06ea03cc02f005a30f200ac0a10166168400a859901fd005605980a10b4202d4059828101ae040405085bf002a05f403c40158a76005206bc0b301ae03e402c40d78b42028405980b585fe0bdc63040b381420bfc00a853b006a160405080d70b8202d40d685bf0b8630dc65f8691048627342208cb70142170405a81ad186e098c557808d084a32ec30c82f71951028605080b5142e16fc14f85c10b8606b461b869102ce024406d82e1011a0b1465440a18b3216842df80a1046a08cc6a940a1816a39ca00ac015014203942df80b50b8206b411682a70d2202cc2cc85a102460a2c07740e5816a005405080e5002a16642d080ff81fe0bdc14540ff816a096c72d40e58b7e17040d682a316ea30dc002869103ae090c46040a182ea028400a80b5048a17042df85c3035a0a7c6f48545000a32cc61b845f0d22024401681d702ce0b7406d81e71ec20232050c015016a18342e085a10c0e16fc2e18e9b0ebe06b414a8235024630b43d580a10a8a16041af851f06a60edc51b80db107e1a440f78c3f188630f4625839f185d005600a83710b8216fc2a24015846602d40e881cd002a007c72d85a10b86033c0728b6f185102161618780806b00d404289b081470b0c25a85ff1c5229640a886d50b1e028c15740c98bea1472042c539010900d60a6814502b200d40a685cd0192021429f84eb135e0aec31b81290aaa05740ad825f02ea05f407f89b282bb021429f84eb052e056e0e38eae806b) (ReplayFast.packedGroup 6 0x25c16a863101361d943a68f630bba00ec2dc8b370dee001c40b83eb0296046c04a8c0d013e0cbc287807517e6287c1ba84f300c225ac2a585610031018604b809b0eca1d34204812880ab025c04d8765007616e44a386f7093226fa020c0a501b500ee020806500750106524803b00aa17940208ad7014101061008041014e45cc06d888480ab01041bb819f144a026a020ca4901361d943a68737007604a4500855509ee100201dc1290082001c01d8243013615547b185b900aa05f401d4041808200ea026c375008f1214003403b809a026402380610e9a1cdc01d81290f2e0c6c5bf837518a501360268061808e1cdc28385b901b612b40308d8300f6251c3dc86f680f7018c3fc83b701320c6c3cb87a880c3141c5248061008e285403d40bb80ea2fca03dc8410132036c095873700f60c6c74c8168812b12b40578c69028e0eda03dc79712e10186524809b1ec6011c28385b9128e018439186df000e2a6c03340618a0e251c06d812b008e1cdc4e08f9112060c6c2608098808f1d9404d8a48807701842dc803b025601ec48c88ff132a011c4cf407b8b72271c48989f9008f41cc86a8f63008d00ee030807b132a271c161803b117101ee03d8919132e31d4193803518fe14ec4cf407b93aa0c9c24d847480c31574026c8ff1232244a023c31b06421b7c01a8fe5000d00ee5e2876f0dce441c481402784e224b4436402582ea00940bb8a491cfe036c298899d1492036c17486e31ec600fc35a8546804b05d40bb8e7f01b608042dc809b0eca1dbc7b186e7004e009421e89970db20ba4176856b048a02643918555008e39fc01d4047932e036c073403b948e2b82013c17700cd009673f817501aa035c06d802513e603540b681771cfe05d404d876d0e62080406d84e909ce0ef425880f90bc609c463d84b7000e17ec67783f12392128c5ff8db908be047408c81310a36018401a83c7101a0f5c10d81c9000a0a24830809513de195403d8a94804b026c3b687311cfe05dc10084e909ce0ef4258876b0de61d94387873701f2178c080803b18f612dc00385fb07ee33bc1f891c909461ec46dc845f02320c4c0308035078e203401283d7064629041b4821b004e407c2c883e70176011c026850d0342047a01dce7f02ee036c04c891302e605d473f81770402036c27384b101f2178c0b6803b19de0fc48e484a3023a121c6dc83c702621aec0e48655051100ee73f81770402036c04d87651016001c096803b0aaa2c1a06bc99701b624544ea40d581363d8c0ba81771cfe036c10085b90c220aec0a1813301aa026436c80d701ca036449280e792322562072c969122a24a206cc09b0eca1c3c06c40d78132036c2f2824f123207aa06ac09b0ede1b9c7b180db040216e436c80d701fa026c3b2870f01aa036627384b117fe001c25a8fbf1d2e1aba06bc9970ad60ba206aca7f122a2cfa069c51d0bf6070a067c63f00b9030e31f80c281930f9424b817081870aec05640c198e2209c56c40bf922623244c889a5155a27e2047c459031e1dda001c003011d02f6001826e816b000c0c640b3800624ea057c00312b502b600184288153000c32040a180063f22043c003173901e60018e3280e3000c67240618006236a02ec0030c25015e00185b480ab2cdc03340539492013a016c02d01dd013e016899d1312013c02982bf1cfe415c808405380a61b34027405393e62624029805520ae412a02ace7f009d014e4c482c5005a1794027803502ee0a9416d8059089a16aa027c02d006a013c4ce805302ee0352029c0db0a622fbc01f404f81b627cc4c4802d133a00d45ca904a8083000c0da403f982e0ee2016c243131200cc4f98bc50eca013c016890b141604a2016c63f0066090c4f9898904be115c2c2402b80060ae431f825f0f9210a4003c007005a14fc4ec8041006a00ac190802d00fe114c1c8853f068e00fc1ea919e807f019c05e802c805726ec016807f01920bf2003c999005a001c015400d801e080421d8406800f000c029802d000e27841728985117a00342368543007e00d402882c300aa241c7e4812901d614e47518d5101a5015601487671421003645e802d000e27840948055120e175c0064055825200b42a18065006a2724100884680a722f4016800713c2014c043812880a7030c0164043889200d2020c543005b01044ef89e101b62b2c09786cd0059010602089991232277a020c9df0082014c02d8041008613d44ef803313c2171c1bb8aed2125010e02a89df0082090c04d87650e9a1cdc01989e10b8e276c09589c902ea010c48e89bb017e04a202ac9df0082014e121809b0eca1cdc2eb8a008083277c0198cd513b100de12e803480630c8c01a402f896215b2016c90701322762015c53f13b100a60d18bae802b2d3c57e8f93160d000e0158003096200542e0860f0c0e16fc2e180290a7616142b0802d097e08e45b382130d22036c02b402d802a181c01585850a76000c01880030b321684139802900560dc45c380150c1e181c2df8de9060a37dc151402980560d7c00180150c0e16143b8853b06e20dbc1a9802d19ae327c675802f006e311401480b501d2197c671864b04a200c41bc8c8517c604e201bc015193e00ac29d835f0b82181c0d6818b03ea233c633402d805600541b785c10c1e00b401b802700f2))) (q (q (ReplayFast.packedGroup 6 0x28a006c01d0252012c04f800d0032130c82786db0e76130c0078065006614ec7868034801b00542fd800d000d007602d803f0986413c007802b00320074003801f00ce0b0c0508c41025200b424a86d1009e078c2c08ed4805b0b0c37b87751d5e237c3c38f290b1e188423b8a2a803f0074003805b007e130c827802b00320b0c0a8401d825217ec02d803f0986413c007802b00320b0c00a86f70eea237c75787871e520dd400e401583ea028400a8200803b18842c784b1016a0ac2006c4930019006609485590aae1554012804f0d46003a00bc0030985005603280248023000c041400d80ca00ca001c015000614fc50a800c8007005429f82bb1b0201cc001400d8006023c0338017002a150c29f80110c6217e4006807915962734624803500b226e403789ce801b005429f80191182005431880170a7e00644e687cd095a00342a180351216016444e86e30d1e2ccc0844019803216ec006801705aa00542a1803505ca023c318801d120a1f3402c8ced120639cc4bc85851d3202ec094856114690076006824b10ca04a200cc5bb001a005c00a8543006a004431888bb113e230c3e68059089233b445c8019000e1244326802f0f0100662fc801522420fac04a8f7f063604a41ba8f911912314a00bc0150a8600d400c843b0c62023c29f85f9002e01e415d8967000e0f941fc8201024a35044df4019811e019a00bc0150a8600d4047800d0a7e0fe41008067024a16f400f908112150056008808f013e000c0208017001e13d400a83f90402025c00180410031005600e80030082005c007801100a6157400a802c80a7010400180170136004404f8003002e023c007801d09ea224400a8200803b000c02080170126013c0018041002e004404f808f001e13d404d801c80832b2c01986310bf201e402f800f0022027c1f6804e801b003401f800305aa245c02a8080801b14fc02082bb1b02003405c8002801b010456585f90c6201e42a1803500a6294c15d80ad000e265c1f28011011e000c4cf899500da0032029c53f13390106008853f0a86000c1468041057a267445a88ff0252030413380e08083000c146853f133a000c146853f125618c47a185610082059c65887350e82031447f40418022267a00fc0210a7e230200dc0bd06b9000e00d85430ba60044001401b802218c400d8b290bd62e3a00dc01b0022027c0578005003e0a7a00dc04f002218c432d80410036017c2a080350c6202942ed89410022027c019831f015e02646ce85171af10106008809f0036017c052819f09fe073c2a080350c62176c4a0808f00ce02bc04c83d51b3d006e008809f001e413c2ad80410136016c00d802100761b1c01f4041801e156c008809f09ea023c00ec0670932224200dc08f0c6217e46e78200802318c4008856f0b09004629d856f0c620f844f380110a6614e4827800f0036023c03a86bd006a091415e8107059239c4049809b1ca20c840204011806a006c0478011003a01a424680070a7214cc029812900c2003c1a583d519f1006e31885f900f21af405880630ade18c400d82ef0f560f8458840b18ade255204bc09b1121018e2b786310b0a018c35e8f21046a02c426c408f811e0024007888f025200d42838a9b0ee61b3400385610186025c509804e81871dcc2bb85db13ce066406540b582421e4a044c3d50069010671b804080b704a402d9009016a0bcc31f825f0ac204d400782b70a3a01740388dc1131a078c04440b5967218fc12f80b5013a418c76c82b700ba01c47fe8dc0816b0adc3f1825f0c7e030c069808100e202d411e8dc0816714ec04f400f801e27c2057c00f0275012e007804a813f003c4fb409b801e1a4204cc00f1661025e00788a68127003c4a5407d801e0f3a03dc00f1a4101d600790d080c3003c3ff4055801e1f42029c00f1051013e00789c48083003c533403f801e268a01dc00f131d00ce00789d2805b003c4ab402b801e27fa012c00f1221008600788c6803f0ae400dc4af015d006600780171699005636485448027007c00980210395003e00c84c3002a05f40074015805a006401d809b0ede1b9c4f98d7100762672007c00f00a6010400c8025005600ec48c899c801f010400c803b001e019c00a86c900fa39ac257898d076e0344077831b01361d94387901f009d0056033800f00320ddc077809b0ec6385400a8765007616e400d8a89018e298200dc09b0eca00ec2dc86f71232287200ac03b0065003e0208019002a003c00c8041002a009404d8765057616e401f80070946024c7ee801b04021bdc02a807d106a3d64764825911260e1481c80de80ab00ec498403f81361db4398803b007e10f4032804f94de2464590403f98f600ae01d89f2804b026c3b18e15007618fc12f80b3001e001c3e489f2802b03bc0328015004a074a00ac0ef00ca08040cf803b007e1d943b187371c2a1fb4069863f00f20054015819c80830104100804f142a04b2027ca150225010601d8041009e043c07740418b72026c7b18067008235240038a15166d010604d876500ce1d8c70a801900821b2401a8447007600644ce803b122a27ca020c03b0b72251c37b8033893242ec06e8a60803300640a480668033036c5658033008200644958055012e036c364809b0ede1b9c2f282e9057a37fa00cc0db00aa) (ReplayFast.packedGroup 6 0x18400b8013085a109400c8d03000a14740044005803609c4016835d060e346467f8d1f19fa00e40248155016e03c434280cd030a061c00282391a1d006648f851d00120d72009c01b0026005c02d8007001a007403080011c860d1c23e8a3b0a3a0e44681801900fe01c403a806d039a07b467d8d13152a345c11386be80330034000801700c20d1c23e8e6a800f0034030800700a2003400e8058800f00340308007006a009c2128de7119200640334027801a018400e80691159002600d809d0102002200dc00d085a006a011c04b00e5006e015801a804339ac8d88f8306220d3200dc00d00c200940358003002e006c0d788c90046009c45280370002080446c86f71b1e1e1c329809100de3fb400cc021003100de00b8003001a0d1c01b841500b2015403e83ca804f005c02d851d03ea373c039834711b205046ab8d190a3a351c081876100e234ea011c01b00d6005c02d851d001a06b448f8fdd03ea373c11488d91a32355c011803d1a761d84080810306fe351a011c05b004d006e01280170036247c01140279e9e1612011c00d06ba0074034401b804a01ac0118007001a017c001851d0036218401387dc804707440e7809d00460d72013c02700f101ae25783910a3a000c02d801700e606b432d808500d601da042c00500aa147454a807d1b96363410f86bf00e234e203bcc8b115a0eba013c089004d007e00f8d4d0089009e01380771459020e00188c88023004405f40278022009a040c011107101fe008822480fb004445540098352002203dc0111d2501e600882d880ef00444964075802246aa039cc27001101be008816680db0044739406b80221eaa034c01123590196008906680c70a64004406188ba002202fc5ef0011016e31b800880af00444cb405580220b6a027c011133d013600888b4808f00444ce404580222692021c01112f90106008829c807f17d4004403b802223fa01bc46b001100ce00481dd0a7e262200fc01105864662003c0090a86001a00ec4610011001e004888d001220bc004853f0066378c000801f003a00ac2578c8b084a001c1d840338012000465a85f1006601e43c140078262001a019c009003e01146c8853f011500b61ae80012089001e0348006803f00240168b5f027e007c0a08cb50be20172016c009001e0004171842d192637c2008c00900fe17d4008402b8a720022012c2e30011004600480110a3a0bf2008c009001e14fc0008025002200ac0d6891f03bd00ae1a38d8f005a340a008c0090a7e000c012819f00560234000800f00fe18ec0be84250ca6147401984b5002100ce1a38de71a3e00b602888d88057002431d80d3005500960128058805701c44c640259d0e0022010c4b50081006625884b50096322c023400f8a860022006c82f00130004001803f001a0804004900d003200ac01980670df61c7c010803b052a01d400783e5096a049c064831b01e6013a007c00d0572003a010c03f00ce00cc006805b004a000c0158c110251003e017804b019d0026001800d00b6002466a81ac8013003402d8021001208040128043005a003c0ee80b3006d010e006805b0085002600680030012018c61c80a8807f05f40064037806600647f88036801b00fc0268003001a0094015900d0032080437b86e100c10136019803f009a403400180190056003401282c300aa013c02b805f00290186508802080bf129c004800f028635c41d986e106ea04a43a68c5280af000c042802a80ab000c0158009093601bc258808e809b00fc01980030636403400c802b001a0b0c012804d09362c34010404d8106013c04083b700d6000c006802500560b0c010910722c23b32021c0170135005624980730401004615c804b00b900060328011035a39fc00a800105460054021805b0022016403b809b00a9010e0008015054a0044001807d05b601846c6401f9ab237c40828d1a802301dc008801588a600042ea80e307d222ba000c0010a7e00040088541000312b400085430c6e1084229801f1cfe005429c806700b2010c34e869b028e19c200fc00108a6007c2a18cae803f0004229801521362b4c31c807f0c3e04fc00f8c87098a36fa000c04d0002015c6e2831b000604a4007809b1aba017c0104057809a39fc00082a700b2026c0d6805580da0082026c2b90002026c0d68683019d00566368067229a000c007807b0aba0fa420e831b22c631b4545878f000201346068973010e0c6c827800f0bc60154015850f007e00546b8802f0dc2015c39b84f30a11021e31f809b035a053a026c003001e1574827802b009e126404486db0ed21bfc25884b5009a0e9203dd14d00020092037c00d004a00ac24d80190eea3ca40048087001e12a4094807b074e422c159837500dd023e00780190db61cec756858b0a11021e161817d007d02060168080810700b40074081803212bc025804f1c9e12a4001800f0b76123c3ba8717095a00cc0158ee500cd01d60338fef006501a60348dea80e700bc043406f8242001a00ec01d10ed01b60288d0280d337cc23b8d6c80c7003404d406180ca026a02fc00d004a00fc0158a930e7d00d61b1803480a3014401a4053888600d2003c489000d012e251800680830fc4003402f8bf6001a016c00319a9007e00182de803b141c43f4015858600642488a590b1a)) (q (ReplayFast.packedGroup 4 0xac00489130022006c002805100b1001e000800f00560024003800500b201440058019120a273c00a8fe0803300ac0058009001e001c002805900a200c400d80191219006e40980158d4e00a2005c001001e00ac00c89cf00160a1c15d80148017000400589ce803317340a2800d86aa0022003c003000e003400f801a801b0004283800d0012003c015801920761e1c3c487370e7233c44e78031076900660008983001700c405540078002141c006802b000e08040128009001640ec00c890c804b23f4019898a800f05dc0034009801e002400b8046801300ac027800900060112004c00109ea015c01880090076157403d85110e6a1cac2e681450a41002600180170002011c094804d001e015c01887970e7a1c5439a872b09ee009c015804f00ca37440218005001201642c08024804f000402b843900473efc017802280130014000805900b6011c02680570012003c018805100a60aec34e8d2300ba11f41a383ad10f9009602880531a4d00663a38cf0802713d4201400d805605144f6800d0026029c00c401d80b6161200cc5bb00320b143c0801b8c2a123c02a80eb00e500660a2804e8027051400688c3009e05144868a0914621b82006c1450056262a002c0630009002601f8004800f0104002c003004a00ac003800d003a) (q (ReplayFast.packedGroup 2 0x400b802b13d9000e00b8001000627cc2e681450002000c00689f28003000428380030056003c00389d513f200c427a800b0022001402c805300261c4c39d8b730a1a271c0cf802080270004001802313a900460038003132200ac4fc8009003e2d4c00982450ac20072005c001001e000c00389d50062) (ReplayFast.packedGroup 0 0x2400180010056230c2e6814506a9000e04180018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29298 : (runProg 6 (evenMask 217) (s29298,get4 s29298 0) p29298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s29298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u30 30),Z5431,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,(R Z6214 u104 104),Z2147,Z2147⟩,⟨(R u126 Z3195 126),(R Z7790 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4853,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1375,Z5633,Z1375,Z1375⟩,⟨(R Z2320 u61 61),(R Z6474 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3417⟩,⟨⟨Z546,(R (R Z5196 u26 26) u90 90),Z546,Z546⟩,⟨(R u80 Z1651 80),Z5745,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u121 Z2547 121),(R Z6760 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R u80 Z809 80),(R (R Z5316 u26 26) u90 90),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1897,(R Z6008 u68 68),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7503,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5453,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2216 107),Z6272,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z334,(R Z5060 u84 84),Z334,Z334⟩,⟨(R Z1443 u90 90),(R Z5659 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2382 126),Z6520,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨Z599,Z5235,Z599,Z599⟩,⟨Z1724,Z5778,Z1724,Z1724⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6852 u68 68),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3741⟩,⟨⟨Z868,(R (R (R Z5348 u26 26) u90 90) u117 117),Z868,Z868⟩,⟨Z1934,Z6060,Z1934,Z1934⟩,⟨(R u121 Z2953 121),(R Z7578 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4191 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u29 Z1556 29),(R Z5689 u117 117),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u107 Z2428 107),(R Z6568 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3547⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z5258,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1756,Z5845,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7033,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3784⟩,⟨⟨Z940,(R (R Z5368 u26 26) u90 90),Z940,Z940⟩,⟨(R u7 Z1992 7),Z6108,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4285 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1224 120),Z5602,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2278 107),Z6428,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3359⟩,⟨⟨Z481,(R Z5142 u84 84),Z481,Z481⟩,⟨Z1604,(R Z5713 u117 117),Z1604,Z1604⟩,⟨Z2455,(R Z6656 u104 104),Z2455,Z2455⟩,Z3615⟩,⟨⟨(R u71 Z742 71),Z5292,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1829,(R Z5962 u68 68),Z1829,Z1829⟩,⟨Z2825,Z7289,Z2825,Z2825⟩,Z3854⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5396 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2056 u56 56),Z6158,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3059 121),(R Z7740 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4575 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5436,Z1105,Z1105⟩,⟨Z2159,Z6222,Z2159,Z2159⟩,⟨(R u126 Z3202 126),Z7814,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4866,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1388,(R Z5639 u117 117),Z1388,Z1388⟩,⟨Z2345,Z6484,Z2345,Z2345⟩,Z3427⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z5201 u26 26) u90 90),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1666 1),Z5761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3692⟩,⟨⟨(R u1 Z823 1),(R (R Z5321 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1919,(R Z6016 u68 68),Z1919,Z1919⟩,⟨(R u57 Z2937 57),(R Z7517 u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z5460 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),Z6292,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3259⟩,⟨⟨(R u7 Z340 7),(R Z5066 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u29 Z1459 29),Z5665,(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6534 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3510⟩,⟨⟨(R u78 Z629 78),Z5240,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6918,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3756⟩,⟨⟨Z909,(R (R Z5353 u26 26) u90 90),Z909,Z909⟩,⟨Z1950,Z6078,Z1950,Z1950⟩,⟨(R u121 Z2958 121),(R Z7591 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4784 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,Z5502,Z1184,Z1184⟩,⟨Z2260,Z6392,Z2260,Z2260⟩,Z3322⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1578,(R Z5694 u117 117),Z1578,Z1578⟩,⟨(R u107 Z2434 107),Z6586,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3579⟩,⟨⟨(R u78 Z703 78),(R Z5264 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1760,Z5852,Z1760,Z1760⟩,⟨Z2735,(R (R Z7132 u28 28) u104 104),Z2735,Z2735⟩,Z3792⟩,⟨⟨Z961,(R (R Z5374 u26 26) u90 90),Z961,Z961⟩,⟨(R u71 Z2018 71),Z6120,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7678 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4831,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5607,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2282,Z6436,Z2282,Z2282⟩,Z3376⟩,⟨⟨Z514,(R Z5155 u84 84),Z514,Z514⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5726,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6672,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R u71 Z749 71),Z5297,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z5976 u68 68),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R Z2848 u56 56),Z7337,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩,⟨⟨(R u29 Z1041 29),(R (R Z5401 u26 26) u90 90),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6180,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7747 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4623,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5441,Z1119,Z1119⟩,⟨Z2173,Z6240,Z2173,Z2173⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z322 71),Z4883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1392,Z5646,Z1392,Z1392⟩,⟨(R u62 Z2351 62),Z6498,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3441⟩,⟨⟨(R u80 Z578 80),(R (R Z5206 u26 26) u90 90),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u65 Z1692 65),Z5766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),(R Z6825 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3710⟩,⟨⟨(R u65 Z847 65),(R (R Z5326 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6030,Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R (R Z7526 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4719 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),Z5467,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6356,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z363 71),(R Z5072 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5670,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2401,(R Z6548 u28 28),Z2401,Z2401⟩,Z3519⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z5245,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1744,Z5821,Z1744,Z1744⟩,⟨(R u99 Z2658 99),Z6929,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3762⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6086,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩,⟨⟨⟨Z161,(R (R Z4789 u26 26) u90 90),Z161,Z161⟩,⟨(R Z1205 u56 56),Z5590,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3337⟩,⟨⟨Z440,(R Z5101 u84 84),Z440,Z440⟩,⟨Z1588,Z5701,Z1588,Z1588⟩,⟨(R u107 Z2439 107),Z6606,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3594⟩,⟨⟨(R u7 Z720 7),Z5270,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,(R Z5871 u117 117),Z1764,Z1764⟩,⟨(R Z2744 u61 61),Z7234,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3806⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7701,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨Z270,Z4838,Z270,Z270⟩,⟨Z1341,(R Z5613 u117 117),Z1341,Z1341⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R Z519 u43 43),(R Z5172 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1637,Z5731,Z1637,Z1637⟩,⟨(R Z2501 u104 104),(R Z6688 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3641⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5303 u117 117),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5986 u68 68),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u120 Z2857 120),(R Z7359 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3866⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5406 u26 26) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6190,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3114 116),(R (R Z7759 u28 28) u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u118 118),Z5446,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2185,(R Z6254 u28 28),Z2185,Z2185⟩,Z3231⟩,⟨⟨(R u71 Z330 71),Z4893,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1430,Z5653,Z1430,Z1430⟩,⟨(R u62 Z2362 62),Z6512,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3449⟩,⟨⟨(R u80 Z585 80),Z5211,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u118 118),(R (R Z6840 u28 28) u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R (R Z5344 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u121 Z2949 121),Z7563,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4771,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),Z5486,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z6364 u28 28),Z2242,Z2242⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5685,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2417,(R Z6556 u28 28),Z2417,Z2417⟩,Z3531⟩,⟨⟨(R u78 Z686 78),Z5251,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1751,Z5837,Z1751,Z1751⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3778⟩,⟨⟨Z921,(R (R Z5363 u26 26) u90 90),Z921,Z921⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7637,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩,⟨⟨⟨Z166,(R (R Z4794 u26 26) u90 90),Z166,Z166⟩,⟨(R u120 Z1212 120),Z5597,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2274 107),Z6414,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3352⟩,⟨⟨(R u78 Z467 78),(R Z5127 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1600 u93 93),Z5709,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2444 107),Z6618,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3610⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5276,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5954 u68 68),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u62 Z2781 62),(R (R Z7252 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3824⟩,⟨⟨Z976,(R (R Z5391 u26 26) u90 90),Z976,Z976⟩,⟨Z2052,Z6148,Z2052,Z2052⟩,⟨(R u121 Z3055 121),(R Z7735 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z4845 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1364 u28 28),Z5626,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6462,Z2313,Z2313⟩,Z3390⟩,⟨⟨(R u107 Z529 107),(R Z5177 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u80 Z1642 80),(R Z5739 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5309 u117 117),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1885,(R Z5994 u68 68),Z1885,Z1885⟩,⟨Z2868,Z7489,Z2868,Z2868⟩,Z3875⟩,⟨⟨Z1079,(R (R Z5411 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7765 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4559,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),Z5432,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2149,(R Z6216 u104 104),Z2149,Z2149⟩,⟨(R u126 Z3198 126),(R Z7803 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4861,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1377,(R Z5634 u117 117),Z1377,Z1377⟩,⟨Z2336,(R Z6476 u104 104),Z2336,Z2336⟩,Z3422⟩,⟨⟨Z548,(R (R Z5197 u26 26) u90 90),Z548,Z548⟩,⟨(R u80 Z1652 80),Z5746,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2548 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨Z811,(R (R Z5317 u26 26) u90 90),Z811,Z811⟩,⟨Z1898,(R (R Z6010 u68 68) u104 104),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7506,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4652,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6276 u104 104),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3255⟩,⟨⟨(R u7 Z335 7),(R Z5061 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5661,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6522,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3503⟩,⟨⟨(R u29 Z615 29),Z5236,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1726,Z5782,Z1726,Z1726⟩,⟨(R Z2635 u52 52),(R Z6859 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3750⟩,⟨⟨Z877,(R (R Z5350 u26 26) u90 90),Z877,Z877⟩,⟨Z1937,(R Z6062 u28 28),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z7584,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4779,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z5493,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R Z6382 u104 104),Z2257,Z2257⟩,Z3318⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1557 29),Z5691,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2430,Z6578,Z2430,Z2430⟩,Z3550⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5260,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1757,Z5846,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7097 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3786⟩,⟨⟨Z942,(R (R (R Z5369 u26 26) u90 90) u117 117),Z942,Z942⟩,⟨(R u7 Z1993 7),Z6114,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7651 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4812,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1228 120),Z5603,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2279,(R Z6430 u104 104),Z2279,Z2279⟩,Z3372⟩,⟨⟨(R u78 Z484 78),(R Z5151 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1605 u93 93),Z5715,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2459,Z6658,Z2459,Z2459⟩,Z3616⟩,⟨⟨(R u71 Z745 71),Z5293,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,(R Z5964 u68 68),Z1831,Z1831⟩,⟨Z2836,Z7308,Z2836,Z2836⟩,Z3858⟩,⟨⟨Z1023,(R (R Z5397 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2083,Z6168,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7743 u28 28) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4576 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z318 71),Z4867,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,Z5642,Z1389,Z1389⟩,⟨Z2346,Z6492,Z2346,Z2346⟩,Z3428⟩,⟨⟨(R u80 Z573 80),(R (R Z5202 u26 26) u90 90),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u1 Z1677 1),Z5762,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u52 52),(R Z6814 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z840 65),(R (R Z5322 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u117 117),(R Z6018 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),Z7518,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4679 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5462,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6350,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3260⟩,⟨⟨(R u7 Z341 7),(R Z5067 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u29 Z1461 29),Z5666,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2391 126),(R Z6536 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3512⟩,⟨⟨(R u78 Z632 78),Z5241,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1735,Z5817,Z1735,Z1735⟩,⟨(R u116 Z2646 116),Z6920,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3757⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5355 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4786 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R Z5505 u117 117),Z1193,Z1193⟩,⟨Z2261,Z6398,Z2261,Z2261⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R Z5089 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1584,Z5696,Z1584,Z1584⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,Z3589⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1761,Z5856,Z1761,Z1761⟩,⟨(R Z2740 u61 61),Z7203,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3801⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5375 u26 26) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2019 71),Z6122,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7688 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,Z4832,Z247,Z247⟩,⟨(R u121 Z1276 121),Z5609,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2284,Z6438,Z2284,Z2284⟩,Z3378⟩,⟨⟨(R Z515 u43 43),(R Z5156 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5727,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2487 80),(R Z6674 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3632⟩,⟨⟨(R u71 Z751 71),(R Z5299 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1844 u52 52),(R Z5978 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2849 u56 56),(R Z7353 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3862⟩,⟨⟨Z1046,(R (R Z5402 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7754 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4624,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u118 118),Z5442,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2175,Z6244,Z2175,Z2175⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u71 Z324 71),(R Z4885 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1393,(R Z5648 u117 117),Z1393,Z1393⟩,⟨(R u62 Z2354 62),Z6500,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩,⟨⟨(R u80 Z579 80),(R (R Z5207 u26 26) u90 90),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5767,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 Z2589 116),(R (R Z6829 u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3712⟩,⟨⟨(R u65 Z849 65),(R (R Z5340 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z6034,Z1925,Z1925⟩,⟨(R u57 Z2946 57),(R Z7527 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),Z5468,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6358,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5671,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2403,(R (R Z6550 u28 28) u104 104),Z2403,Z2403⟩,Z3521⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5247,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1746,Z5822,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6931,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3763⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6090,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2963 121),Z7597,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4791 u26 26) u90 90),Z162,Z162⟩,⟨(R Z1206 u56 56),Z5591,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2271 107),Z6408,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3339⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5117 u84 84),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1589,(R Z5703 u117 117),Z1589,Z1589⟩,⟨(R u107 Z2440 107),Z6608,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3595⟩,⟨⟨(R u7 Z722 7),Z5271,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5918,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R Z2745 u61 61),Z7244,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3808⟩,⟨⟨(R Z969 u67 67),(R (R Z5380 u26 26) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2031,Z6134,Z2031,Z2031⟩,⟨(R u121 Z3045 121),(R Z7723 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4309 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4839,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1352,Z5615,Z1352,Z1352⟩,⟨Z2297,(R Z6454 u28 28),Z2297,Z2297⟩,Z3385⟩,⟨⟨Z522,(R Z5173 u84 84),Z522,Z522⟩,⟨(R u80 Z1638 80),Z5732,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2507,Z6690,Z2507,Z2507⟩,Z3656⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5305,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u116 Z1858 116),(R Z5988 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2858 120),(R Z7361 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3868⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5407 u26 26) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6192,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3116,(R (R Z7760 u28 28) u104 104),Z3116,Z3116⟩,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4635 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨Z2186,(R Z6256 u28 28),Z2186,Z2186⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4897,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,Z5655,Z1439,Z1439⟩,⟨(R u62 Z2365 62),(R Z6514 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3491⟩,⟨⟨Z588,Z5215,Z588,Z588⟩,⟨Z1712,Z5773,Z1712,Z1712⟩,⟨Z2613,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2613,Z2613⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R (R Z5345 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1929,Z6048,Z1929,Z1929⟩,⟨(R u121 Z2950 121),(R Z7568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4772,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z5487,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5686,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2423 u43 43),(R Z6558 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3534⟩,⟨⟨(R u78 Z687 78),(R Z5254 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1752,(R Z5839 u117 117),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3780⟩,⟨⟨Z924,(R (R Z5365 u26 26) u90 90),Z924,Z924⟩,⟨(R u7 Z1981 7),Z6102,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7643 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1217 120),Z5598,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2275 107),Z6416,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3353⟩,⟨⟨Z470,(R Z5128 u84 84),Z470,Z470⟩,⟨(R Z1601 u93 93),Z5710,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2446 107),Z6626,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3611⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5285,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5956 u68 68),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u62 Z2789 62),Z7261,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3830⟩,⟨⟨Z982,(R (R Z5392 u26 26) u90 90),Z982,Z982⟩,⟨(R Z2053 u56 56),(R Z6150 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7736 u28 28) u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4847,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1370,Z5630,Z1370,Z1370⟩,⟨(R Z2316 u61 61),Z6464,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3412⟩,⟨⟨(R u107 Z535 107),(R (R Z5189 u84 84) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1644 80),Z5741,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2535 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5312,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1893,(R Z5996 u68 68),Z1893,Z1893⟩,⟨Z2869,(R Z7491 u28 28),Z2869,Z2869⟩,Z3876⟩,⟨⟨Z1082,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1082,Z1082⟩,⟨Z2140,Z6202,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4539 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4560,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),Z5433,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2151,Z6218,Z2151,Z2151⟩,⟨(R u126 Z3199 126),(R Z7808 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4862,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨Z2342,Z6478,Z2342,Z2342⟩,Z3424⟩,⟨⟨Z555,(R (R Z5198 u26 26) u90 90),Z555,Z555⟩,⟨Z1654,(R Z5748 u117 117),Z1654,Z1654⟩,⟨(R Z2556 u117 117),(R Z6797 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R (R Z5319 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z6012 u68 68) u104 104),Z1899,Z1899⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7512 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4659 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1141 7),Z5457,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6280,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3257⟩,⟨⟨(R u7 Z337 7),(R Z5062 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1445 u84 84),Z5662,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2386 126),Z6524,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R Z621 u14 14),Z5237,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1727,(R Z5784 u117 117),Z1727,Z1727⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z6874 u68 68) u104 104),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3752⟩,⟨⟨Z887,(R (R Z5351 u26 26) u90 90),Z887,Z887⟩,⟨Z1945,Z6068,Z1945,Z1945⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5494,Z1182,Z1182⟩,⟨Z2258,Z6386,Z2258,Z2258⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,Z5692,Z1560,Z1560⟩,⟨(R u107 Z2432 107),Z6580,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3572⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z5261,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1758,(R Z5848 u117 117),Z1758,Z1758⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7128 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3787⟩,⟨⟨Z943,(R (R Z5371 u26 26) u90 90),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6116,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7656,Z3018,Z3018⟩,(R (R Z4288 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5604 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2280,(R Z6432 u104 104),Z2280,Z2280⟩,Z3373⟩,⟨⟨(R Z490 u90 90),(R Z5152 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1606,Z5716,Z1606,Z1606⟩,⟨(R Z2475 u64 64),Z6660,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3618⟩,⟨⟨(R u71 Z746 71),(R Z5294 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1833,(R Z5968 u68 68),Z1833,Z1833⟩,⟨Z2837,Z7309,Z2837,Z2837⟩,Z3859⟩,⟨⟨(R u29 Z1032 29),(R (R Z5398 u26 26) u90 90),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u57 Z2089 57),Z6172,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7744 u28 28),Z3071,Z3071⟩,Z4432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4584,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1113,Z5438,Z1113,Z1113⟩,⟨Z2166,Z6232,Z2166,Z2166⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z320 71),(R Z4879 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1390,(R Z5643 u117 117),Z1390,Z1390⟩,⟨Z2347,(R Z6494 u28 28),Z2347,Z2347⟩,Z3430⟩,⟨⟨Z575,(R (R Z5203 u26 26) u90 90),Z575,Z575⟩,⟨(R u1 Z1678 1),Z5763,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u52 52),(R Z6818 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3707⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u117 117),(R Z6020 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),(R Z7522 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z5463,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6352,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3263⟩,⟨⟨(R u7 Z344 7),(R (R Z5069 u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u29 Z1464 29),Z5667,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6538 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3515⟩,⟨⟨(R Z651 u93 93),Z5242,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,Z5818,Z1740,Z1740⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6923,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3759⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5356 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1968,(R Z6082 u104 104),Z1968,Z1968⟩,⟨(R u121 Z2960 121),(R Z7593 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4251⟩⟩,⟨⟨⟨Z155,(R (R Z4787 u26 26) u90 90),Z155,Z155⟩,⟨Z1196,Z5508,Z1196,Z1196⟩,⟨Z2262,Z6400,Z2262,Z2262⟩,Z3331⟩,⟨⟨(R u65 Z430 65),(R Z5094 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1585,(R Z5698 u117 117),Z1585,Z1585⟩,⟨Z2437,Z6592,Z2437,Z2437⟩,Z3591⟩,⟨⟨(R u7 Z716 7),Z5267,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5858 u117 117),Z1762,Z1762⟩,⟨(R Z2741 u61 61),Z7211,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3803⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5376 u26 26) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6124,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3029 57),(R Z7693 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4834 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1277 121),Z5610,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2287,Z6440,Z2287,Z2287⟩,Z3380⟩,⟨⟨(R Z517 u43 43),(R (R Z5168 u84 84) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5728 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),(R Z6680 u104 104),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3633⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5301,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u99 Z1846 99),(R Z5980 u68 68),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2850 u56 56),(R (R Z7357 u28 28) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3863⟩,⟨⟨(R Z1072 u117 117),(R (R Z5403 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7755 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4627,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),Z5443,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,Z3211⟩,⟨⟨(R u71 Z325 71),Z4887,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1426,(R Z5649 u117 117),Z1426,Z1426⟩,⟨(R u62 Z2356 62),Z6502,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3445⟩,⟨⟨Z582,Z5209,Z582,Z582⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5768,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2596,(R Z6835 u68 68),Z2596,Z2596⟩,Z3713⟩,⟨⟨(R u65 Z851 65),(R (R Z5341 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1926,Z6036,Z1926,Z1926⟩,⟨(R u57 Z2947 57),(R Z7528 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4755 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6360,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,(R u126 Z3294 126)⟩,⟨⟨Z387,(R (R (R Z5075 u26 26) u84 84) u90 90),Z387,Z387⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5681,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2404,(R (R Z6552 u28 28) u104 104),Z2404,Z2404⟩,Z3524⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z5248,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1749,Z5830,Z1749,Z1749⟩,⟨(R u116 Z2694 116),(R Z6961 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5361 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),Z6092,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2964 121),(R Z7623 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4267 u26 26) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4792 u26 26) u90 90),Z163,Z163⟩,⟨(R Z1207 u56 56),Z5593,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2272 107),(R Z6410 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3341⟩,⟨⟨(R Z462 u14 14),(R Z5119 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1597,(R Z5704 u117 117),Z1597,Z1597⟩,⟨Z2441,(R Z6610 u104 104),Z2441,Z2441⟩,Z3596⟩,⟨⟨(R u7 Z723 7),(R Z5273 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5942,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u62 Z2777 62),(R Z7248 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3818⟩,⟨⟨Z971,(R (R Z5381 u26 26) u90 90),Z971,Z971⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7729,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4311 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4842,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨Z2304,(R Z6456 u28 28),Z2304,Z2304⟩,Z3386⟩,⟨⟨(R u107 Z523 107),(R (R Z5174 u84 84) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1639,(R Z5734 u117 117),Z1639,Z1639⟩,⟨(R u57 Z2509 57),Z6692,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5306,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1871,(R (R Z5990 u28 28) u68 68),Z1871,Z1871⟩,⟨(R u120 Z2859 120),Z7366,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3873⟩,⟨⟨Z1076,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 Z3117 116),(R (R Z7762 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4636 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z5448,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z6260,Z2187,Z2187⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4900 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5656,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z6516 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u80 Z591 80),(R Z5218 u117 117),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1714,(R Z5775 u117 117),Z1714,Z1714⟩,⟨Z2626,(R (R Z6844 u28 28) u68 68),Z2626,Z2626⟩,Z3738⟩,⟨⟨Z859,(R (R Z5346 u26 26) u90 90),Z859,Z859⟩,⟨Z1930,Z6050,Z1930,Z1930⟩,⟨(R u121 Z2951 121),Z7570,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z5488,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨Z2425,(R Z6560 u28 28),Z2425,Z2425⟩,Z3545⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5256,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1753,Z5841,Z1753,Z1753⟩,⟨(R u116 Z2700 116),(R (R Z6996 u28 28) u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3782⟩,⟨⟨Z926,(R (R Z5366 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1986 7),Z6104,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7646 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4797 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,Z5600,Z1222,Z1222⟩,⟨(R u107 Z2276 107),Z6418,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3355⟩,⟨⟨(R u78 Z473 78),(R Z5132 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1602 u93 93),Z5711,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2451,Z6628,Z2451,Z2451⟩,Z3613⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5287,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5958 u68 68),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u62 Z2790 62),Z7268,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3833⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z2054 u56 56),(R Z6152 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7737 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4344⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4848,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1372,Z5631,Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z6470,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3413⟩,⟨⟨(R u107 Z538 107),(R (R Z5193 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u80 Z1646 80),Z5742,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u121 Z2541 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3672⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5314 u26 26) u90 90),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1894,(R Z5998 u68 68),Z1894,Z1894⟩,⟨(R Z2877 u117 117),Z7492,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3877⟩,⟨⟨Z1088,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1088,Z1088⟩,⟨Z2141,Z6210,Z2141,Z2141⟩,⟨(R u62 Z3191 62),Z7772,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4540 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨Z2157,Z6220,Z2157,Z2157⟩,⟨(R u126 Z3200 126),Z7812,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4864 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,Z5637,Z1384,Z1384⟩,⟨Z2344,Z6480,Z2344,Z2344⟩,Z3425⟩,⟨⟨Z561,(R (R Z5200 u26 26) u90 90),Z561,Z561⟩,⟨Z1659,(R Z5749 u117 117),Z1659,Z1659⟩,⟨Z2560,(R Z6802 u68 68),Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R (R Z5320 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R Z6014 u68 68),Z1902,Z1902⟩,⟨(R u57 Z2933 57),Z7513,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4660 u117 117),Z35,Z35⟩,⟨(R u7 Z1143 7),Z5458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),Z6284,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3258⟩,⟨⟨(R u7 Z338 7),(R Z5065 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5664,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6532,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3509⟩,⟨⟨(R u78 Z626 78),Z5239,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1729,(R Z5785 u117 117),Z1729,Z1729⟩,⟨(R u116 Z2643 116),(R Z6880 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩,⟨⟨Z897,(R (R Z5352 u26 26) u90 90),Z897,Z897⟩,⟨Z1949,Z6070,Z1949,Z1949⟩,⟨(R u121 Z2957 121),(R Z7589 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1183,Z5498,Z1183,Z1183⟩,⟨Z2259,Z6390,Z2259,Z2259⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u29 Z1566 29),Z5693,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u107 Z2433 107),(R Z6584 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3574⟩,⟨⟨(R u78 Z695 78),Z5262,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1759,(R Z5849 u117 117),Z1759,Z1759⟩,⟨Z2723,(R Z7129 u28 28),Z2723,Z2723⟩,Z3789⟩,⟨⟨Z958,(R (R Z5372 u26 26) u90 90),Z958,Z958⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6118,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3019 57),Z7674,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4828,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2281,Z6434,Z2281,Z2281⟩,Z3375⟩,⟨⟨Z493,(R (R Z5153 u84 84) u117 117),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5725,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6664,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z748 71),Z5296,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1836,(R Z5974 u68 68),Z1836,Z1836⟩,⟨Z2839,(R Z7322 u28 28),Z2839,Z2839⟩,Z3860⟩,⟨⟨(R u29 Z1038 29),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u57 Z2091 57),Z6178,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7745 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4587,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5439 u117 117),Z1114,Z1114⟩,⟨Z2171,Z6238,Z2171,Z2171⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z321 71),Z4882,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1391,Z5645,Z1391,Z1391⟩,⟨Z2348,(R Z6496 u28 28),Z2348,Z2348⟩,Z3434⟩,⟨⟨Z576,(R (R (R Z5204 u26 26) u90 90) u117 117),Z576,Z576⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5764 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2585,(R (R Z6819 u28 28) u68 68),Z2585,Z2585⟩,Z3708⟩,⟨⟨(R u65 Z845 65),(R (R Z5325 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),(R Z6028 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),(R Z7523 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4716 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6354,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5071 u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5668 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6546 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3517⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5243 u117 117),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1743,(R Z5819 u117 117),Z1743,Z1743⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6926,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3760⟩,⟨⟨(R Z913 u84 84),(R (R Z5357 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6084 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩,⟨⟨⟨Z158,(R (R Z4788 u26 26) u90 90),Z158,Z158⟩,⟨Z1203,Z5588,Z1203,Z1203⟩,⟨(R u107 Z2269 107),Z6404,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3333⟩,⟨⟨Z436,(R Z5095 u84 84),Z436,Z436⟩,⟨Z1586,Z5700,Z1586,Z1586⟩,⟨(R u107 Z2438 107),Z6600,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3593⟩,⟨⟨(R u7 Z719 7),Z5269,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z5859 u117 117),Z1763,Z1763⟩,⟨(R Z2743 u61 61),(R Z7217 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3805⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5377 u26 26) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6126,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3031 57),(R Z7694 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4837,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5611,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2294,Z6448,Z2294,Z2294⟩,Z3382⟩,⟨⟨(R Z518 u43 43),(R Z5170 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1634,Z5730,Z1634,Z1634⟩,⟨(R u80 Z2499 80),(R Z6686 u104 104),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3635⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5302,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z5984 u68 68),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u120 Z2856 120),(R Z7358 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3864⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3105 116),(R Z7756 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4628,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u118 118),Z5444,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2183,Z6252,Z2183,Z2183⟩,Z3228⟩,⟨⟨(R u71 Z326 71),Z4889,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z5652,Z1427,Z1427⟩,⟨(R u62 Z2360 62),Z6510,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3446⟩,⟨⟨(R u80 Z584 80),Z5210,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5770 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2602 116),(R (R Z6839 u28 28) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R (R Z5342 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1927,Z6040,Z1927,Z1927⟩,⟨(R (R u57 Z2948 57) u61 61),Z7535,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4768 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z5484 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2238 107),(R Z6362 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5683 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2411,(R Z6554 u28 28),Z2411,Z2411⟩,Z3528⟩,⟨⟨(R u78 Z683 78),Z5250,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1750,(R Z5834 u117 117),Z1750,Z1750⟩,⟨(R u116 Z2695 116),Z6976,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3776⟩,⟨⟨Z917,(R (R Z5362 u26 26) u90 90),Z917,Z917⟩,⟨(R (R Z1976 u104 104) u118 118),Z6098,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2965,Z7629,Z2965,Z2965⟩,(R (R Z4271 u26 26) u90 90)⟩⟩,⟨⟨⟨Z164,(R (R Z4793 u26 26) u90 90),Z164,Z164⟩,⟨Z1210,Z5596,Z1210,Z1210⟩,⟨(R u107 Z2273 107),(R Z6412 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3351⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z5120 u84 84),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1598,Z5707,Z1598,Z1598⟩,⟨Z2443,Z6614,Z2443,Z2443⟩,Z3609⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5950,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u62 Z2780 62),(R Z7249 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3823⟩,⟨⟨Z973,(R (R Z5390 u26 26) u90 90),Z973,Z973⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z7733 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4312 u26 26) u90 90)⟩⟩,⟨⟨⟨Z289,Z4843,Z289,Z289⟩,⟨(R Z1363 u28 28),Z5625,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6460,Z2310,Z2310⟩,Z3388⟩,⟨⟨(R u107 Z526 107),(R Z5176 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u80 Z1640 80),Z5736,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2512 57),Z6700,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z5308 u117 117),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1879,(R (R Z5992 u28 28) u68 68),Z1879,Z1879⟩,⟨(R u120 Z2860 120),Z7394,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3874⟩,⟨⟨Z1077,(R (R Z5410 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R Z6196 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3120,(R Z7763 u28 28),Z3120,Z3120⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5657,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2380 126),Z6518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨(R Z596 u68 68),Z5221,(R Z596 u68 68),(R Z596 u68 68)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2631,(R (R Z6845 u28 28) u68 68),Z2631,Z2631⟩,Z3739⟩,⟨⟨Z864,(R (R Z5347 u26 26) u90 90),Z864,Z864⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z7573 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4777,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z5489,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,Z6378,Z2255,Z2255⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u29 Z1554 29),Z5688,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2427 u43 43),(R Z6566 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3546⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5257,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1755,Z5842,Z1755,Z1755⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6997 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3783⟩,⟨⟨Z938,(R (R Z5367 u26 26) u90 90),Z938,Z938⟩,⟨(R u7 Z1987 7),Z6106,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7648 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4284 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4798 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1223 120),Z5601,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2277 107),Z6426,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3357⟩,⟨⟨(R u78 Z479 78),(R Z5138 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1603 u93 93),Z5712,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2454,(R Z6654 u104 104),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5288 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1818,(R Z5960 u68 68),Z1818,Z1818⟩,⟨(R u62 Z2792 62),(R Z7283 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3839⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5395 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2055 u56 56),Z6154,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7738 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,Z4347⟩⟩,⟨⟨⟨Z296,Z4849,Z296,Z296⟩,⟨Z1373,Z5632,Z1373,Z1373⟩,⟨(R Z2319 u61 61),Z6472,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3415⟩,⟨⟨(R Z540 u67 67),(R (R Z5195 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u80 Z1649 80),(R Z5743 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2542 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3675⟩,⟨⟨(R u80 Z801 80),(R (R Z5315 u26 26) u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1895,(R Z6000 u68 68),Z1895,Z1895⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7497,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3878⟩,⟨⟨Z1089,(R (R Z5417 u26 26) u90 90),Z1089,Z1089⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7787 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,Z4548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29298 ok29298)
