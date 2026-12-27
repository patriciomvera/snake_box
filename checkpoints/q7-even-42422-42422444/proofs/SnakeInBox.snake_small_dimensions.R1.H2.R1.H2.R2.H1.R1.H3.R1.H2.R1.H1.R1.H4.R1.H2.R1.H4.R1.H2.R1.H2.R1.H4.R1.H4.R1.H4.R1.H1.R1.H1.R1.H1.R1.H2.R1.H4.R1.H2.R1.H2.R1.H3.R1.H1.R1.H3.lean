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
private def s19563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486367059599694495788) (lf 57349) (lf 57349)) (node (lf 101717107957911) (lf 1130494775330652172) (lf 101717107957911) (lf 101717107957911)) (lf 122610245066907) (lf 3522871)) (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (node (lf 17248559289) (lf 134704671424600) (lf 17248559289) (lf 17248559289)) (lf 13134604253569890156580) (lf 3408249)) (node (node (lf 990895282450497676) (lf 8412724203990356328502) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1646789) (lf 8781623064364780814404) (lf 1646789) (lf 1646789)) (lf 2007267) (lf 1008916277022687304)) (node (node (lf 1400875) (lf 1035937872572366920) (lf 1400875) (lf 1400875)) (lf 51132995625029) (lf 140204310257855) (lf 8265096191712208519192))) (node (node (node (lf 1409392645) (lf 8265096202707324796972) (lf 1409392645) (lf 1409392645)) (node (lf 105565532897432) (lf 1130512368188047382) (lf 105565532897432) (lf 105565532897432)) (lf 14832853197) (lf 3227975)) (node (node (lf 10182981044251920580612) (lf 123159932829786) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8338874188302428700867) (lf 138002265931850) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 14966579351) (lf 8486421113790339317824) (lf 14966579351) (lf 14966579351)) (lf 44535388921925) (lf 958549) (lf 1035947770391609434)) (node (node (lf 97318390292645) (lf 9150566957436944203852) (lf 97318390292645) (lf 97318390292645)) (lf 14967054547) (lf 3162371) (lf 13422362664))) (node (node (node (lf 581639) (lf 9371981911925203976236) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 1103500666968145956) (lf 1564735) (lf 1564735)) (lf 140202833862815) (lf 3490133)) (node (node (lf 12282224791) (lf 136354877866086) (lf 12282224791) (lf 12282224791)) (node (lf 125908377215173) (lf 6272640672762163413028) (lf 125908377215173) (lf 125908377215173)) (lf 13355938164705535279146) (lf 125353654517800)) (node (node (lf 15235063971) (lf 9371954901322555981888) (lf 15235063971) (lf 15235063971)) (lf 120960037978252) (lf 17114783927) (lf 8412490000317058220056)) (node (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (lf 48933972287513) (lf 3244301) (lf 116555346772008))) (node (node (node (lf 9887797105876965343236) (lf 116561118134336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1144019871287591070) (lf 1130512369530224682) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 17248821471) (lf 3359079)) (node (node (lf 14564139161) (lf 9150485880549023481910) (lf 14564139161) (lf 14564139161)) (node (lf 15503794375) (lf 972878685722574886) (lf 15503794375) (lf 15503794375)) (lf 140203773452463) (lf 16644137080)) (node (node (lf 1026915284114751620) (lf 8412670170690432434248) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 53331750395977) (lf 2056413) (lf 7084369463003828371480)) (node (node (lf 91880723694654925561987088) (lf 9150593986731289870426) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123709622493385) (lf 3162395) (lf 126455380754476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8265042159511796252716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015642841239) (lf 1130512367516958732) (lf 105015642841239) (lf 105015642841239)) (lf 9224371956933029609626) (lf 3473723)) (node (node (lf 5436219409) (lf 125358016593996) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 134706147819630) (lf 5033730115) (lf 5033730115)) (lf 125909316706469) (lf 3506553)) (node (node (lf 6375596059) (lf 9371972910223507357750) (lf 6375596059) (lf 6375596059)) (lf 58829979639883) (lf 2023651) (lf 1035940073810214988)) (node (node (lf 783720904639398026) (lf 9372062992111659581512) (lf 783720904639398026) (lf 783720904639398026)) (lf 48933972254741) (lf 9445881521099733975230) (lf 9371900836136794882072))) (node (node (node (lf 4630683653) (lf 9371900847131911159852) (lf 4630683653) (lf 4630683653)) (node (lf 1116998273120780440) (lf 1130534358420930582) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1843421) (lf 3244363)) (node (node (lf 14295441557) (lf 136354072559706) (lf 14295441557) (lf 14295441557)) (node (lf 55530505183301) (lf 1130534363252768862) (lf 55530505183301) (lf 55530505183301)) (lf 2040039) (lf 3539327)) (node (node (lf 1843359) (lf 8043735284817523802176) (lf 1843359) (lf 1843359)) (lf 42336231399437) (lf 2023543) (lf 123154631311456)) (node (node (lf 846773498580123788) (lf 9150593979034708475980) (lf 846773498580123788) (lf 846773498580123788)) (lf 14966907031) (lf 3227907) (lf 15033172008))) (node (node (node (lf 13423018116) (lf 105565330604086) (lf 13423018116) (lf 13423018116)) (node (lf 69823350956087) (lf 101166210785318) (lf 69823350956087) (lf 69823350956087)) (lf 140202699612367) (lf 3490139)) (node (node (lf 153937533673492) (lf 139654620758136) (lf 153937533673492) (lf 153937533673492)) (node (lf 125907840311429) (lf 7453250307880231714852) (lf 125907840311429) (lf 125907840311429)) (lf 7315742765) (lf 918828891312324652)) (node (node (lf 12013887651) (lf 9371981922920320254016) (lf 12013887651) (lf 12013887651)) (lf 7449747535) (lf 2039929) (lf 100065759117336)) (node (node (lf 12819243183) (lf 9150593983432754987092) (lf 12819243183) (lf 12819243183)) (lf 66526963769369) (lf 3244303) (lf 1035951066443415592))) (node (node (node (lf 13758734477) (lf 126456722931776) (lf 13758734477) (lf 13758734477)) (node (lf 175926223028272) (lf 1130525563669954602) (lf 175926223028272) (lf 175926223028272)) (lf 7181475939) (lf 3539303)) (node (node (lf 14698111123) (lf 8265060179407863906358) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453701) (lf 909828291207708714) (lf 44535120453701) (lf 44535120453701)) (lf 2105521) (lf 900819990360948790)) (node (node (lf 88858040197222780681601030) (lf 9371900862525073948744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1728595) (lf 2105533) (lf 8265006119719660945432)) (node (node (lf 12953460911) (lf 9371972933313251541088) (lf 12953460911) (lf 12953460911)) (lf 136904298930329) (lf 3309863) (lf 7084369473998944649260)))) (node (node (node (node (lf 1597573) (lf 7822338316140471222316) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925142) (lf 134702523645972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321755) (lf 3440961)) (node (node (lf 1812127763) (lf 139651667968076) (lf 1812127763) (lf 1812127763)) (node (lf 13624713411) (lf 138001460625470) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3375485)) (node (node (lf 1302683) (lf 8043681241621995257920) (lf 1302683) (lf 1302683)) (lf 120410416455883) (lf 2056403) (lf 981901276328181844)) (node (node (lf 1417261) (lf 8486457149184428113996) (lf 1417261) (lf 1417261)) (lf 117112149942421) (lf 17249067233) (lf 9371972893730832941080))) (node (node (node (lf 1613957) (lf 8412724198492798189612) (lf 1613957) (lf 1613957)) (node (lf 3422904347) (lf 1130512368456482842) (lf 3422904347) (lf 3422904347)) (lf 1826911) (lf 3178833)) (node (node (lf 1237015) (lf 15033253984) (lf 1237015) (lf 1237015)) (node (lf 97926681115943860034904068) (lf 882806691430170636) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 2040009) (lf 954846693215076376)) (node (node (lf 123158188507288) (lf 9150539929242110165056) (lf 123158188507288) (lf 123158188507288)) (lf 100344827939107644646129676) (lf 8523800679) (lf 139647305891946)) (node (node (lf 3288719403) (lf 1035940071595622476) (lf 3288719403) (lf 3288719403)) (lf 1108004269683425430) (lf 3318163) (lf 16643981352))) (node (node (node (lf 352267) (lf 119858981978166) (lf 352267) (lf 352267)) (node (lf 140200686117047) (lf 1130512369261789222) (lf 140200686117047) (lf 140200686117047)) (lf 9371954918371161129118) (lf 3490145)) (node (node (lf 1253527) (lf 8412580088802280210486) (lf 1253527) (lf 1253527)) (node (lf 8412634141899923931268) (lf 7231889380094826070054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999) (lf 94567328989228)) (node (node (lf 55528088969251) (lf 8043699260418551283784) (lf 55528088969251) (lf 55528088969251)) (lf 6375989319) (lf 206716307144792) (lf 116558433779736)) (node (node (lf 16040452267) (lf 9371972926716181774420) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 3227925) (lf 100067101294636))) (node (node (node (lf 253959) (lf 112163608428616) (lf 253959) (lf 253959)) (node (lf 106115691421873) (lf 1130534360165761072) (lf 106115691421873) (lf 106115691421873)) (lf 15369789603) (lf 3457387)) (node (node (lf 1548443) (lf 9150503894947532996662) (lf 1548443) (lf 1548443)) (node (lf 1477229061658452036) (lf 909831590682116158) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 974947) (lf 1008906381418037302)) (node (node (lf 100067236438178) (lf 8412724213885960978504) (lf 100067236438178) (lf 100067236438178)) (lf 14295916739) (lf 1153058959936684220) (lf 7527172385566955733016)) (node (node (lf 450611) (lf 9372063005305799114848) (lf 450611) (lf 450611)) (lf 51133398212635) (lf 3391789) (lf 8264961094718503436332)))) (node (node (node (node (lf 1335443) (lf 918828889097732140) (lf 1335443) (lf 1335443)) (node (lf 106115288719513) (lf 1130494776001740822) (lf 106115288719513) (lf 106115288719513)) (lf 6510321741) (lf 3195205)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (node (lf 14161600707) (lf 1130534361507938372) (lf 14161600707) (lf 14161600707)) (lf 15504007335) (lf 3473789)) (node (node (lf 10671579287) (lf 7822338327135587500096) (lf 10671579287) (lf 10671579287)) (lf 981897982156300426) (lf 1728691) (lf 116557561544788)) (node (node (lf 26941055082509) (lf 8265123241897275113548) (lf 26941055082509) (lf 26941055082509)) (lf 9003002018649834406036) (lf 17249018049) (lf 94565113888808))) (node (node (node (lf 13221666949) (lf 1026915280154820652) (lf 13221666949) (lf 13221666949)) (node (lf 172626681348122) (lf 1130496975964553252) (lf 172626681348122) (lf 172626681348122)) (lf 15101321423) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 15301689444) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182403) (lf 828753600967917590) (lf 125908377182403) (lf 125908377182403)) (lf 61030076801099) (lf 94567328481320)) (node (node (lf 2886000675) (lf 9371927879724791709760) (lf 2886000675) (lf 2886000675)) (lf 990904631520952460) (lf 2040055) (lf 7084324427007554584600)) (node (node (lf 3154468903) (lf 8265123246295321624660) (lf 3154468903) (lf 3154468903)) (lf 53332287332425) (lf 3547567) (lf 1117004865827602472))) (node (node (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (node (lf 140200551833759) (lf 1130500274902138922) (lf 140200551833759) (lf 140200551833759)) (lf 12986944728738600517712) (lf 3424613)) (node (node (lf 1253525) (lf 7822320307239519846454) (lf 1253525) (lf 1253525)) (node (lf 1630279) (lf 882806693175001126) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 14630871130)) (node (node (lf 94569074278532) (lf 9150503904843137646664) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 2056411) (lf 126454038577176)) (node (node (lf 1450033) (lf 9372062998708729348180) (lf 1450033) (lf 1450033)) (lf 15101272217) (lf 3227927) (lf 116559775957036))) (node (node (node (lf 1433739) (lf 125357748158536) (lf 1433739) (lf 1433739)) (node (lf 12953575601) (lf 134703463465030) (lf 12953575601) (lf 12953575601)) (lf 1876069) (lf 3424627)) (node (node (lf 1548437) (lf 8486457137089800208438) (lf 1548437) (lf 1548437)) (node (lf 14564270279) (lf 111063023091786) (lf 14564270279) (lf 14564270279)) (lf 811059) (lf 1008911878976176192)) (node (node (lf 26940786663461) (lf 9371954905720602493000) (lf 26940786663461) (lf 26940786663461)) (lf 1728659) (lf 1720444884563640414) (lf 900803495471939608)) (node (node (lf 1499191) (lf 138000118751274) (lf 1499191) (lf 1499191)) (lf 12765570287955625000986) (lf 3309873) (lf 7822284272944942678060))))) (node (node (node (node (node (lf 155653) (lf 864785693569187884) (lf 155653) (lf 155653)) (node (lf 105015777091751) (lf 1130496974353940492) (lf 105015777091751) (lf 105015777091751)) (lf 122610245001371) (lf 3359035)) (node (node (lf 113261375897738) (lf 116561923440716) (lf 113261375897738) (lf 113261375897738)) (node (lf 17248559281) (lf 138003206307928) (lf 17248559281) (lf 17248559281)) (lf 107598678076771388835266596) (lf 3424633)) (node (node (lf 1302559) (lf 8486511180285328752694) (lf 1302559) (lf 1302559)) (lf 1777865) (lf 2007251) (lf 954875280517398604)) (node (node (lf 7181017131) (lf 9371981927318366765128) (lf 7181017131) (lf 7181017131)) (lf 46734814781461) (lf 140203773386943) (lf 8412670144302153367576))) (node (node (node (lf 2483134469) (lf 8412670155297269645356) (lf 2483134469) (lf 2483134469)) (node (lf 136352328261814) (lf 1130514567211335702) (lf 136352328261814) (lf 136352328261814)) (lf 1810651) (lf 3260743)) (node (node (lf 1243039678052057092) (lf 125358956118106) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1613893) (lf 1130534361910591562) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 3408255)) (node (node (lf 14966841503) (lf 918839884214009920) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 2040053) (lf 119856096428122)) (node (node (lf 97318390292621) (lf 9371927886321861476428) (lf 97318390292621) (lf 97318390292621)) (lf 14967054535) (lf 3187075) (lf 13690830888))) (node (node (node (lf 1245316) (lf 1116987273641803820) (lf 1245316) (lf 1245316)) (node (lf 4362592311) (lf 1130534359360454692) (lf 4362592311) (lf 4362592311)) (lf 14967070927) (lf 3359067)) (node (node (lf 819742003801809042) (lf 139653412798566) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 117111478853765) (lf 828753601907441700) (lf 117111478853765) (lf 117111478853765)) (lf 13355929156955920744490) (lf 11543863340)) (node (node (lf 11476983971) (lf 1026926275271098432) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 2023655) (lf 8486276976612030644248)) (node (node (lf 7449600047) (lf 9371927890719907987540) (lf 7449600047) (lf 7449600047)) (lf 66526426865689) (lf 3326221) (lf 1117009263874179112))) (node (node (node (lf 81000834017446539126980612) (lf 119859653066816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9371810785588483047582) (lf 1130514568553513002) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1153045214564942040) (lf 3408231)) (node (node (lf 1269787) (lf 9371846809433940754486) (lf 1269787) (lf 1269787)) (node (lf 15503777987) (lf 999900283486847014) (lf 15503777987) (lf 15503777987)) (lf 1144045712428351662) (lf 17046683655)) (node (node (lf 125355869642884) (lf 8486457146985404858440) (lf 125355869642884) (lf 125355869642884)) (lf 101553310987325458780586000) (lf 2056381) (lf 9371765728147973521432)) (node (node (lf 11215841098488869093392) (lf 9371954915616207143002) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136904298930389) (lf 3195163) (lf 11543593004)))) (node (node (node (node (lf 1138821) (lf 900814490588217388) (lf 1138821) (lf 1138821)) (node (lf 135802505322647) (lf 1130514566540247052) (lf 135802505322647) (lf 135802505322647)) (lf 9224362949183415074970) (lf 3350935)) (node (node (lf 1204243) (lf 126457528238156) (lf 1204243) (lf 1204243)) (node (lf 5570601027) (lf 138004682702958) (lf 5570601027) (lf 5570601027)) (lf 15369543845) (lf 3539321)) (node (node (lf 4228112407) (lf 1035927976967716918) (lf 4228112407) (lf 4228112407)) (lf 99739700883462732043010058) (lf 2023635) (lf 112159515033676)) (node (node (lf 95669055742090) (lf 8043735291414593568844) (lf 95669055742090) (lf 95669055742090)) (lf 102762974726248130400632900) (lf 9408965512754617893054) (lf 8412724187497681911832))) (node (node (node (lf 1155205) (lf 8265123224305089069100) (lf 1155205) (lf 1155205)) (node (lf 136352328261784) (lf 1130494776270176282) (lf 136352328261784) (lf 136352328261784)) (lf 14832804045) (lf 3391821)) (node (node (lf 117108257235077) (lf 139652607492186) (lf 117108257235077) (lf 117108257235077)) (node (lf 55531042054213) (lf 7305649320498383061004) (lf 55531042054213) (lf 55531042054213)) (lf 1892553) (lf 10201686040)) (node (node (lf 1581209) (lf 8265096213702441074752) (lf 1581209) (lf 1581209)) (lf 59928551710733) (lf 8523817079) (lf 1117015862219309152)) (node (node (lf 846771849111306380) (lf 1026932872340865100) (lf 846771849111306380) (lf 846771849111306380)) (lf 1108007568621060294) (lf 3252619) (lf 15301640232))) (node (node (node (lf 1638552) (lf 109963377180726) (lf 1638552) (lf 1638552)) (node (lf 8523341879) (lf 134702523793446) (lf 8523341879) (lf 8523341879)) (lf 140202699612319) (lf 3318163)) (node (node (lf 10268893333) (lf 7379562420672666271798) (lf 10268893333) (lf 10268893333)) (node (lf 125908377182341) (lf 7305703376888051138596) (lf 125908377182341) (lf 125908377182341)) (lf 7315693645) (lf 954857688331354156)) (node (node (lf 15235113123) (lf 1144019866924957760) (lf 15235113123) (lf 15235113123)) (lf 5302214727) (lf 1693419988264583256) (lf 105563317338136)) (node (node (lf 16040468655) (lf 9371954912317672259668) (lf 16040468655) (lf 16040468655)) (lf 66526426767385) (lf 3293455) (lf 123152416636968))) (node (node (node (lf 918828891447050372) (lf 12885770304) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 21475369022) (lf 1130534359763107882) (lf 21475369022) (lf 21475369022)) (lf 7181492323) (lf 3359083)) (node (node (lf 981871590588432522) (lf 8412634131997808754742) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 972878685991010346) (lf 48933166964805) (lf 48933166964805)) (lf 17181819056) (lf 918834388870463542)) (node (node (lf 88859811084653856798556166) (lf 8412697192288196706376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107603027) (lf 2007261) (lf 8412580072309605793816)) (node (node (lf 12953460909) (lf 9371981940512506298464) (lf 12953460909) (lf 12953460909)) (lf 9150593986187708924056) (lf 3408169) (lf 7379517379178834346028)))) (node (node (node (node (lf 1204363) (lf 8043699245025388494892) (lf 1204363) (lf 1204363)) (node (lf 9076626847213796245654) (lf 1103500665894404116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241869909) (lf 3506497)) (node (node (lf 10134659219) (lf 119860995244116) (lf 10134659219) (lf 10134659219)) (node (lf 14161584323) (lf 1130522266477199422) (lf 14161584323) (lf 14161584323)) (lf 13208400242012121219142) (lf 3391869)) (node (node (lf 1302679) (lf 8265042170506912530496) (lf 1302679) (lf 1302679)) (lf 120410282221763) (lf 2056371) (lf 1008922874092453972)) (node (node (lf 26941055131685) (lf 954875278302806092) (lf 26941055131685) (lf 26941055131685)) (lf 121510599237829) (lf 17249067201) (lf 9371981900930087698456))) (node (node (node (lf 11074117765) (lf 1008900881645305900) (lf 11074117765) (lf 11074117765)) (node (lf 172627486720042) (lf 1130514567479771162) (lf 172627486720042) (lf 172627486720042)) (lf 69825498701915) (lf 3244369)) (node (node (lf 84022336846697872777953286) (lf 136354475212896) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 117111478853827) (lf 909828289194442764) (lf 117111478853827) (lf 117111478853827)) (lf 136354878750920) (lf 1008889888743620632)) (node (node (lf 1335331) (lf 9371900858127027437632) (lf 1335331) (lf 1335331)) (lf 121509793849541) (lf 8523800631) (lf 10200875032)) (node (node (lf 3288719399) (lf 9371981929517390020684) (lf 3288719399) (lf 3288719399)) (lf 1108007568620961942) (lf 3416479) (lf 17046683688))) (node (node (node (lf 614411) (lf 123157516910646) (lf 614411) (lf 614411)) (node (lf 140200686117039) (lf 1130514568285077542) (lf 140200686117039) (lf 140200686117039)) (lf 1843297) (lf 3514795)) (node (node (lf 12416393367) (lf 8486367065097252634678) (lf 12416393367) (lf 12416393367)) (node (lf 8412670170696942895236) (lf 765703201487142950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826438324327) (lf 1116987274916986924)) (node (node (lf 55528357437477) (lf 8265060189303468556360) (lf 55528357437477) (lf 55528357437477)) (lf 7449731143) (lf 16711884985) (lf 119856968712216)) (node (node (lf 12819226791) (lf 9371981933915436531796) (lf 12819226791) (lf 12819226791)) (lf 14564368537) (lf 3326229) (lf 105564659515436))) (node (node (node (lf 385055) (lf 116561655005256) (lf 385055) (lf 385055)) (node (lf 12953575613) (lf 134702926594110) (lf 12953575613) (lf 12953575613)) (lf 15504007363) (lf 3285391)) (node (node (lf 12684845205) (lf 9371864823832450269238) (lf 12684845205) (lf 12684845205)) (node (lf 13490512069) (lf 972881985465417790) (lf 13490512069) (lf 13490512069)) (lf 974931) (lf 100064887128118)) (node (node (lf 126455515504802) (lf 8486511190180933402696) (lf 126455515504802) (lf 126455515504802)) (lf 14295916691) (lf 2089087) (lf 7822320290746845429784)) (node (node (lf 12282388643) (lf 9371981942711529554020) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3522861) (lf 819749697295401004)))) (node (node (node (node (lf 1597587) (lf 9150503889449974857772) (lf 1597587) (lf 1597587)) (node (lf 136902151184567) (lf 1130496975025029142) (lf 136902151184567) (lf 136902151184567)) (lf 6241820749) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 14227947604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235342531) (lf 1130514570432561222) (lf 15235342531) (lf 15235342531)) (lf 16040911047) (lf 3506557)) (node (node (lf 12819095707) (lf 8043699256020504772672) (lf 12819095707) (lf 12819095707)) (lf 981896882577490058) (lf 9224480056518695862450) (lf 1117009265149542484)) (node (node (lf 11068532859376786292772) (lf 8412697194487219961932) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 9002984002601856041108) (lf 2105569) (lf 1144008871808172072))) (node (node (node (lf 13221798021) (lf 9150611975841031946284) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 134702523777060) (lf 12953559213) (lf 12953559213)) (lf 17114603743) (lf 3391829)) (node (node (lf 10268893331) (lf 136354743648356) (lf 10268893331) (lf 10268893331)) (node (lf 117111747322053) (lf 909828289865531414) (lf 117111747322053) (lf 117111747322053)) (lf 61030076604459) (lf 1138728)) (node (node (lf 11208532131) (lf 8412724209487914467392) (lf 11208532131) (lf 11208532131)) (lf 112713499443340) (lf 16712130743) (lf 7379472332187444281368)) (node (node (lf 4228243499) (lf 8412697198885266473044) (lf 4228243499) (lf 4228243499)) (lf 66526963769429) (lf 3383707) (lf 1144026463994478632))) (node (node (node (lf 1663115) (lf 139650191573046) (lf 1663115) (lf 1663115)) (node (lf 864796144030826654) (lf 134702523826218) (lf 864796144030826654) (lf 864796144030826654)) (lf 1585320401457348696) (lf 3457381)) (node (node (lf 12416393365) (lf 8043681236124437119030) (lf 12416393365) (lf 12416393365)) (node (lf 12027628456416746422278) (lf 891813892429758502) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 17114718415) (lf 15033524320)) (node (node (lf 125355869642914) (lf 9371864833728054919240) (lf 125355869642914) (lf 125355869642914)) (lf 14966972615) (lf 893021) (lf 10201415704)) (node (node (lf 35737416622125) (lf 8412724223781565628506) (lf 35737416622125) (lf 35737416622125)) (lf 16711885001) (lf 3277079) (lf 119858310889516))) (node (node (node (lf 1695883) (lf 126457259802696) (lf 1695883) (lf 1695883)) (node (lf 17248559295) (lf 138002266783818) (lf 17248559295) (lf 17248559295)) (lf 59930162274341) (lf 3473779)) (node (node (lf 1548429) (lf 9150539923744552026166) (lf 1548429) (lf 1548429)) (node (lf 1646791) (lf 7969876249829001691198) (lf 1646791) (lf 1646791)) (lf 13651122103079349665842) (lf 1116998270033264704)) (node (node (lf 162730472685604) (lf 8486529204579442917448) (lf 162730472685604) (lf 162730472685604)) (lf 14698569875) (lf 1720444884563640382) (lf 9150485864056349065240)) (node (node (lf 34638307581975) (lf 138004682154094) (lf 34638307581975) (lf 34638307581975)) (lf 12765561280206010400794) (lf 3359031) (lf 8043645201829859950636))))) (node (node (node (node (node (lf 548869) (lf 7822320301741961707564) (lf 548869) (lf 548869)) (node (lf 105015777091735) (lf 134702523580428) (lf 105015777091735) (lf 105015777091735)) (lf 9224371956933029675210) (lf 3391803)) (node (node (lf 3288473613) (lf 119860458373196) (lf 3288473613) (lf 3288473613)) (node (lf 9445602264933595545776) (lf 134705074077790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13134604257418382180388) (lf 3449251)) (node (node (lf 2080595991) (lf 9150593966940080570422) (lf 2080595991) (lf 2080595991)) (lf 1663051) (lf 2007219) (lf 981896878281670732)) (node (node (lf 7181033515) (lf 1117002666804592712) (lf 7181033515) (lf 7181033515)) (lf 51133264076869) (lf 9445881521099734106334) (lf 954846691000483864))) (node (node (node (lf 4630618117) (lf 954857686116761644) (lf 4630618117) (lf 4630618117)) (node (lf 1116998273120780440) (lf 137998776270870) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15101305045) (lf 3457353)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042021443) (lf 138004682096720) (lf 55531042021443) (lf 55531042021443)) (lf 16711999717) (lf 3441023)) (node (node (lf 1302681) (lf 9150503900445091135552) (lf 1302681) (lf 1302681)) (lf 51132458688581) (lf 2007269) (lf 1144034161448697946)) (node (node (lf 97318390243469) (lf 8412724216084984234060) (lf 97318390243469) (lf 97318390243469)) (lf 14967054487) (lf 3195139) (lf 14227767336))) (node (node (node (lf 13423018116) (lf 1144008871808679980) (lf 13423018116) (lf 13423018116)) (node (lf 4362592287) (lf 1130496976098770982) (lf 4362592287) (lf 4362592287)) (lf 17114587355) (lf 3391835)) (node (node (lf 1253401) (lf 16643981418) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 828755800930730020) (lf 125908377247941) (lf 125908377247941)) (lf 7315742821) (lf 819749699509993516)) (node (node (lf 12013854883) (lf 9371972915721065496640) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 16577781943) (lf 9150359763266782461976)) (node (node (lf 11879702699) (lf 8412724220483030745172) (lf 11879702699) (lf 11879702699)) (lf 66526963769417) (lf 3162383) (lf 1144030862041055272))) (node (node (node (lf 11610988677) (lf 123158187999296) (lf 11610988677) (lf 11610988677)) (node (lf 1144019320927797406) (lf 138000118448170) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1859683) (lf 3424615)) (node (node (lf 10404368998033136959498) (lf 7822338321638029361206) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1035941177416278210) (lf 1071957877524906022) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2105583) (lf 17046683659)) (node (node (lf 1368103) (lf 954873079279550536) (lf 1368103) (lf 1368103)) (lf 12396576851988690042896) (lf 2105589) (lf 7379562404179991855128)) (node (node (lf 106114751783085) (lf 1026943867457142880) (lf 106114751783085) (lf 106114751783085)) (lf 119311307448473) (lf 3227943) (lf 136350985551916)))) (node (node (node (node (lf 1204357) (lf 9150485875051465343020) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 1130534357749841932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956382669815962) (lf 3375425)) (node (node (lf 1543675923) (lf 13691076684) (lf 1543675923) (lf 1543675923)) (node (lf 5033746499) (lf 1130512370872401982) (lf 5033746499) (lf 5033746499)) (lf 1099004218327990436) (lf 3187075)) (node (node (lf 6375596055) (lf 9371981917422762115126) (lf 6375596055) (lf 6375596055)) (lf 99740291179273090748661770) (lf 2023603) (lf 1117004867103031372)) (node (node (lf 94569476931722) (lf 8265096220299510841420) (lf 94569476931722) (lf 94569476931722)) (lf 102762974726248130400632852) (lf 17249067257) (lf 9150593950447406153752))) (node (node (node (lf 1220741) (lf 8486484153190006341676) (lf 1220741) (lf 1220741)) (node (lf 4228276251) (lf 138001058578458) (lf 4228276251) (lf 4228276251)) (lf 1810645) (lf 3457357)) (node (node (lf 14295408773) (lf 125359358771296) (lf 14295408773) (lf 14295408773)) (node (lf 55531042086981) (lf 828753600296828940) (lf 55531042086981) (lf 55531042086981)) (lf 2040037) (lf 819738704393715736)) (node (node (lf 1843353) (lf 8412670166292385923136) (lf 1843353) (lf 1843353)) (lf 44535388872717) (lf 8121147495) (lf 1035953267949748324)) (node (node (lf 846773498580074636) (lf 9150611993433217990732) (lf 846773498580074636) (lf 846773498580074636)) (lf 999917878626533526) (lf 3260675) (lf 15435874344))) (node (node (node (lf 106507) (lf 112162400469046) (lf 106507) (lf 106507)) (node (lf 106115691372719) (lf 138001058676774) (lf 106115691372719) (lf 106115691372719)) (lf 17114587343) (lf 3408225)) (node (node (lf 10268893333) (lf 7527136373262611120182) (lf 10268893333) (lf 10268893333)) (node (lf 8412670172896167502018) (lf 855785095276511268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693613) (lf 981879286095626284)) (node (node (lf 8338730055520019054755) (lf 9372062987713613070400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989323) (lf 206716307161204) (lf 109961363914776)) (node (node (lf 11745452199) (lf 1026937270387376212) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3178773) (lf 1117015860944044072))) (node (node (node (lf 253969) (lf 136352327729216) (lf 253969) (lf 253969)) (node (lf 175926223028272) (lf 134702523875376) (lf 175926223028272) (lf 175926223028272)) (lf 15504023779) (lf 3391851)) (node (node (lf 1269909) (lf 8486421108292781178934) (lf 1269909) (lf 1269909)) (node (lf 48933703852103) (lf 7453367404769078444074) (lf 48933703852103) (lf 48933703852103)) (lf 974965) (lf 954863185889493046)) (node (node (lf 88859811120685952352403462) (lf 981894677043822664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1745107) (lf 2007229) (lf 864774698452910104)) (node (node (lf 105564995961004) (lf 1117015860944126048) (lf 105564995961004) (lf 105564995961004)) (lf 1794139) (lf 3457321) (lf 7527091331768779194412)))) (node (node (node (node (lf 1335435) (lf 8265060173910305767468) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651826838) (lf 1130534358286712852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241869901) (lf 3522881)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (node (lf 15235326147) (lf 1130525565012131902) (lf 15235326147) (lf 15235326147)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 1564831) (lf 9150485886046581620800) (lf 1564831) (lf 1564831)) (lf 8043708269824413548682) (lf 1859795) (lf 1026937272601968724)) (node (node (lf 26941055131661) (lf 9150539935839179931724) (lf 26941055131661) (lf 26941055131661)) (lf 119311307415701) (lf 2105593) (lf 11543085096))) (node (node (node (lf 13221601413) (lf 9150593961442522431532) (lf 13221601413) (lf 13221601413)) (node (lf 172627486720026) (lf 1130525562596212762) (lf 172627486720026) (lf 172627486720026)) (lf 15101321435) (lf 3293521)) (node (node (lf 10256524826167014998022) (lf 139653010145376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 117111747289283) (lf 101164465651724) (lf 117111747289283) (lf 117111747289283)) (lf 61030211084363) (lf 94560953106439)) (node (node (lf 2617548835) (lf 8265123235300205346880) (lf 2617548835) (lf 2617548835)) (lf 112713566560397) (lf 7986798647) (lf 864774695634141208)) (node (node (lf 4228259887) (lf 1117004865827848268) (lf 4228259887) (lf 4228259887)) (lf 1108007568218308758) (lf 3449251) (lf 954868679756480552))) (node (node (node (lf 1155211) (lf 125356540198966) (lf 1155211) (lf 1155211)) (node (lf 140200686117023) (lf 137999850012710) (lf 140200686117023) (lf 140200686117023)) (lf 53332690051161) (lf 3375461)) (node (node (lf 14563877015) (lf 864791191127326774) (lf 14563877015) (lf 14563877015)) (node (lf 8412670172895966150788) (lf 828759099599880230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61030076833871) (lf 12214951990)) (node (node (lf 125905692565667) (lf 8412634141893413404744) (lf 125905692565667) (lf 125905692565667)) (lf 13893198023) (lf 9445854497302812229816) (lf 123155503644696)) (node (node (lf 16040452263) (lf 1117009263874359380) (lf 16040452263) (lf 16040452263)) (lf 15101272265) (lf 3162391) (lf 109962706092076))) (node (node (node (lf 81605370723245044590002182) (lf 119860189937736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115691389105) (lf 138001461477438) (lf 106115691389105) (lf 106115691389105)) (lf 15504007331) (lf 3482023)) (node (node (lf 12684845197) (lf 8265096208204882935862) (lf 12684845197) (lf 12684845197)) (node (lf 13490512069) (lf 909834889216999492) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 1116992772475125814)) (node (node (lf 126456052375714) (lf 1008916274808094792) (lf 126456052375714) (lf 126456052375714)) (lf 1794259) (lf 69826975227967) (lf 8265042148516679974936)) (node (node (lf 12282388627) (lf 1117018059967381604) (lf 12282388627) (lf 12282388627)) (lf 50033349713947) (lf 3178801) (lf 7379562415175108132908)))) (node (node (node (node (lf 1597603) (lf 9371864818334892130348) (lf 1597603) (lf 1597603)) (node (lf 136901614297241) (lf 138001058545686) (lf 136901614297241) (lf 136901614297241)) (lf 15101305051) (lf 3162439)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 138001997496390) (lf 14161633475) (lf 14161633475)) (lf 16577781959) (lf 3539325)) (node (node (lf 14966579355) (lf 8265060184905422045248) (lf 14966579355) (lf 14966579355)) (lf 981897982089117834) (lf 991349) (lf 1008926172627337306)) (node (node (lf 11068532857727317475340) (lf 8486484170782192386124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 9003002017000365523092) (lf 2105537) (lf 12214255656))) (node (node (node (lf 188423) (lf 9371972904725949218860) (lf 188423) (lf 188423)) (node (lf 1581245) (lf 138001058660388) (lf 1581245) (lf 1581245)) (lf 15101321375) (lf 3424597)) (node (node (lf 12282175639) (lf 139653278580836) (lf 12282175639) (lf 12282175639)) (node (lf 125907840344261) (lf 828753601236353050) (lf 125907840344261) (lf 125907840344261)) (lf 13355938164705535475786) (lf 112159514787880)) (node (node (lf 11476967587) (lf 1008911876761583680) (lf 11476967587) (lf 11476967587)) (lf 120960038027404) (lf 17114783975) (lf 7822194189957278826520)) (node (node (lf 7449468971) (lf 8486484175180238897236) (lf 7449468971) (lf 7449468971)) (lf 53332287332377) (lf 3178765) (lf 1026937269984591912))) (node (node (node (lf 1155085) (lf 109964048269376) (lf 1155085) (lf 1155085)) (node (lf 1144019871287656622) (lf 138001058709546) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1585320401323098192) (lf 3506533)) (node (node (lf 1515673) (lf 8265042165009354391606) (lf 1515673) (lf 1515673)) (node (lf 12027736546106338197510) (lf 909828290939273254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 17114718383) (lf 15301959780)) (node (node (lf 1026915284114751620) (lf 8043735289215570313288) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16040714439) (lf 208914994790492) (lf 136349643374616)) (node (node (lf 35737416605737) (lf 8486511200076538052698) (lf 35737416605737) (lf 35737416605737)) (lf 14564270233) (lf 3293463) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 13422641224) (lf 1433759) (lf 1433759)) (node (lf 12953559217) (lf 12348989520) (lf 12953559217) (lf 12953559217)) (lf 13134604257418382426180) (lf 3252619)) (node (node (lf 1810573) (lf 8486484158687564480566) (lf 1810573) (lf 1810573)) (node (lf 14564270277) (lf 909834882237677636) (lf 14564270277) (lf 14564270277)) (lf 2023669) (lf 918844284475113544)) (node (node (lf 162730942472230) (lf 1026930673317609544) (lf 162730942472230) (lf 162730942472230)) (lf 1744981) (lf 1720444884563509310) (lf 9371846792941266337816)) (node (node (lf 11437512784544503578662) (lf 1130485979237498892) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610379350219) (lf 3408183) (lf 8265006130714777223212))))) (node (node (node (node (node (lf 548883) (lf 8043681230626878980140) (lf 548883) (lf 548883)) (node (lf 101717107859607) (lf 1130507969470382092) (lf 101717107859607) (lf 101717107859607)) (lf 9224371956933029675162) (lf 3440955)) (node (node (lf 5435957261) (lf 123158993305676) (lf 5435957261) (lf 5435957261)) (node (lf 4765294659) (lf 138003608961118) (lf 4765294659) (lf 4765294659)) (lf 15369789637) (lf 3473785)) (node (node (lf 4228112411) (lf 8486529194683838267446) (lf 4228112411) (lf 4228112411)) (lf 58829979623499) (lf 2056439) (lf 1008918476045942860)) (node (node (lf 7181000739) (lf 1144024264971468872) (lf 7181000739) (lf 7181000739)) (lf 51133264076821) (lf 9445881521099734106302) (lf 9150539907251877609496))) (node (node (node (lf 2483200005) (lf 9150539918246993887276) (lf 2483200005) (lf 2483200005)) (node (lf 136351858475160) (lf 1130525562327777302) (lf 136351858475160) (lf 136351858475160)) (lf 15101305037) (lf 3195211)) (node (node (lf 14295408787) (lf 14630600794) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 1130534362850115672) (lf 46734412161093) (lf 46734412161093)) (lf 15504023753) (lf 3473791)) (node (node (lf 1581215) (lf 9371864829330008408128) (lf 1581215) (lf 1581215)) (lf 59928551710789) (lf 2007253) (lf 1026943869671735392)) (node (node (lf 846773498580123812) (lf 1008918473831350348) (lf 846773498580123812) (lf 846773498580123812)) (lf 14564253847) (lf 3219847) (lf 14630469672))) (node (node (node (lf 1638532) (lf 9372062976718496792620) (lf 1638532) (lf 1638532)) (node (lf 8523358271) (lf 1130500274633703462) (lf 8523358271) (lf 8523358271)) (lf 14967070879) (lf 3440987)) (node (node (lf 48929945346069) (lf 17046683754) (lf 48929945346069) (lf 48929945346069)) (node (lf 117111747289221) (lf 7305676355290286866468) (lf 117111747289221) (lf 117111747289221)) (lf 7315742797) (lf 900814492802809900)) (node (node (lf 15235080355) (lf 1035933474525855808) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 2023607) (lf 9371720692151699734552)) (node (node (lf 11879702695) (lf 1008922871877861460) (lf 11879702695) (lf 11879702695)) (lf 53332287234073) (lf 3211535) (lf 1026943867054456872))) (node (node (node (lf 13758472325) (lf 125357211287616) (lf 13758472325) (lf 13758472325)) (node (lf 1581121) (lf 1130522265135022122) (lf 1581121) (lf 1581121)) (lf 6913040483) (lf 3457383)) (node (node (lf 14698143899) (lf 8043699250522946633782) (lf 14698143899) (lf 14698143899)) (node (lf 1646665) (lf 855785095679164458) (lf 1646665) (lf 1646665)) (lf 1958065) (lf 17046790270)) (node (node (lf 56628540153895) (lf 9150539933640156676168) (lf 56628540153895) (lf 56628540153895)) (lf 12396644407632502259728) (lf 2105565) (lf 7822284261949826400280)) (node (node (lf 11879702701) (lf 9150612004428334268512) (lf 11879702701) (lf 11879702701)) (lf 136903762026649) (lf 3260711) (lf 139649520484396)))) (node (node (node (node (lf 1335429) (lf 9371846803936382615596) (lf 1335429) (lf 1335429)) (node (lf 9076653869361651925158) (lf 1103472078591655956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810525) (lf 3408193)) (node (node (lf 1812111379) (lf 136353133035596) (lf 1812111379) (lf 1812111379)) (node (lf 13356277955) (lf 1130514569895690302) (lf 13356277955) (lf 13356277955)) (lf 1892455) (lf 3219847)) (node (node (lf 6375858207) (lf 7822320312737077985344) (lf 6375858207) (lf 6375858207)) (lf 113813212455107) (lf 2056419) (lf 1144026464867303500)) (node (node (lf 95668988559498) (lf 8412670172889455689804) (lf 95668988559498) (lf 95668988559498)) (lf 102762974726248130400518164) (lf 2105599) (lf 8486529178191163850776))) (node (node (node (lf 1351813) (lf 981879283881033772) (lf 1351813) (lf 1351813)) (node (lf 4228210715) (lf 1130507970409906202) (lf 4228210715) (lf 4228210715)) (lf 1810637) (lf 3490125)) (node (node (lf 954846693886673028) (lf 126458870415456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926090784102505085681668) (lf 855785093665898508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1876169) (lf 900803497686532120)) (node (node (lf 1843393) (lf 954868681233039424) (lf 1843393) (lf 1843393)) (lf 100344827939109294114947140) (lf 8121147447) (lf 136348770959466)) (node (node (lf 1433647) (lf 9371972922318135263308) (lf 1433647) (lf 1433647)) (lf 1108007568621060246) (lf 3285391) (lf 868392))) (node (node (node (lf 221195) (lf 116560447045686) (lf 221195) (lf 221195)) (node (lf 106115691372703) (lf 1130507971215212582) (lf 106115691372703) (lf 106115691372703)) (lf 17114587295) (lf 3440993)) (node (node (lf 101715094462613) (lf 8043645207327418089526) (lf 101715094462613) (lf 101715094462613)) (node (lf 7822338331541218279556) (lf 828755801064947750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315497005) (lf 1035922481624170540)) (node (node (lf 1351717) (lf 7822338331533634011208) (lf 1351717) (lf 1351717)) (lf 7449731147) (lf 1693419988264583256) (lf 112160387203096)) (node (node (lf 12819226795) (lf 9150611997831264501844) (lf 12819226795) (lf 12819226795)) (lf 14564368585) (lf 3195157) (lf 1144037459110920232))) (node (node (node (lf 253963) (lf 139650862661696) (lf 253963) (lf 253963)) (node (lf 21475369008) (lf 1130507971886301232) (lf 21475369008) (lf 21475369008)) (lf 15369789635) (lf 3441003)) (node (node (lf 1269901) (lf 918834386655871030) (lf 1269901) (lf 1269901)) (node (lf 48933703852101) (lf 855785096081817648) (lf 48933703852101) (lf 48933703852101)) (lf 958515) (lf 981884783653765174)) (node (node (lf 127005875298467) (lf 9150566955237920948296) (lf 127005875298467) (lf 127005875298467)) (lf 14698586323) (lf 1810621) (lf 9371810764144247308312)) (node (node (lf 1466419) (lf 1144037459111002208) (lf 1466419) (lf 1466419)) (lf 52233044189259) (lf 3522857) (lf 8043600165833586163756)))) (node (node (node (node (lf 1597579) (lf 8412634126500250615852) (lf 1597579) (lf 1597579)) (node (lf 9076653868811560468630) (lf 1130488178931875862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321749) (lf 3547567)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1130534361105285182) (lf 13624729795) (lf 13624729795)) (lf 15504007367) (lf 3441021)) (node (node (lf 1826975) (lf 9371846814931498893376) (lf 1826975) (lf 1826975)) (lf 927853687049044106) (lf 1859763) (lf 1035944471856726100)) (node (node (lf 24741897609229) (lf 9371900864724097204300) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406084) (lf 17249018081) (lf 981879282806915112))) (node (node (node (lf 11074183301) (lf 9371954890327439704108) (lf 11074183301) (lf 11074183301)) (node (lf 172627486654490) (lf 1130534358689366042) (lf 172627486654490) (lf 172627486654490)) (lf 140202833862875) (lf 3342673)) (node (node (lf 10256632912558071889926) (lf 126459138850916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 125907840311491) (lf 828753600833699860) (lf 125907840311491) (lf 125907840311491)) (lf 61030211084331) (lf 94560953106443)) (node (node (lf 2885984291) (lf 8412697187890150195264) (lf 2885984291) (lf 2885984291)) (lf 120960038027460) (lf 17114800375) (lf 94568200896536)) (node (node (lf 7449485359) (lf 1144026463994724428) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3514795) (lf 1008911876090232872))) (node (node (node (lf 1269899) (lf 12214681654) (lf 1269899) (lf 1269899)) (node (lf 140200551833775) (lf 1130534359494672422) (lf 140200551833775) (lf 140200551833775)) (lf 53332690018385) (lf 3391845)) (node (node (lf 12416393367) (lf 7527172402059630149686) (lf 12416393367) (lf 12416393367)) (node (lf 8412670172896167501956) (lf 855785095410728998) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 17114718439) (lf 13691347020)) (node (node (lf 125905692565637) (lf 918844282260521032) (lf 125905692565637) (lf 125905692565637)) (lf 14966972619) (lf 2089211) (lf 125354526933016)) (node (node (lf 16040583343) (lf 1144030862041235540) (lf 16040583343) (lf 16040583343)) (lf 16711950553) (lf 3211543) (lf 112161729380396))) (node (node (node (lf 1302667) (lf 123158724870216) (lf 1302667) (lf 1302667)) (node (lf 12953575609) (lf 134703329247300) (lf 12953575609) (lf 12953575609)) (lf 1035953273856082082) (lf 3359091)) (node (node (lf 1220749) (lf 8412670160794827784246) (lf 1220749) (lf 1220749)) (node (lf 14564270279) (lf 107764488208452) (lf 14564270279) (lf 14564270279)) (lf 811091) (lf 954868683447631936)) (node (node (lf 126456052433063) (lf 9150593976835685220424) (lf 126456052433063) (lf 126456052433063)) (lf 1728707) (lf 69826438225983) (lf 8412616101106624823320)) (node (node (lf 100067571941522) (lf 1144039658134257764) (lf 100067571941522) (lf 100067571941522)) (lf 12765570287955625001034) (lf 3211569) (lf 7527136367765052981292)))) (node (node (node (node (lf 873787397950750852) (lf 8043735273822407524396) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 136902151184537) (lf 1130507970141470742) (lf 136902151184537) (lf 136902151184537)) (lf 14832853205) (lf 3211591)) (node (node (lf 1243006692703223812) (lf 139652204838996) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 15235375299) (lf 1130534361642156102) (lf 15235375299) (lf 15235375299)) (lf 131407143297191) (lf 3359103)) (node (node (lf 12819095703) (lf 8412634137495366893632) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 958565) (lf 1026940571136852058)) (node (node (lf 11068532859376786243596) (lf 981896876067078220) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 9003002018649834291348) (lf 17248821441) (lf 12885426216))) (node (node (node (lf 319495) (lf 9150620983040286703660) (lf 319495) (lf 319495)) (node (lf 1548461) (lf 1130507971080994852) (lf 1548461) (lf 1548461)) (lf 140202833862863) (lf 3473749)) (node (node (lf 12282159251) (lf 15435907174) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 972878684917268506) (lf 112713432342661) (lf 112713432342661)) (lf 13355938164705535475754) (lf 119856096297000)) (node (node (lf 12013838499) (lf 9150593972437638709312) (lf 12013838499) (lf 12013838499)) (lf 990904631520952460) (lf 2089207) (lf 8264916047727113371672)) (node (node (lf 4228243495) (lf 981901274113589332) (lf 4228243495) (lf 4228243495)) (lf 66526426865737) (lf 3195149) (lf 1035944469373550632))) (node (node (node (lf 9887652990688889487364) (lf 112163071557696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1144019871287656606) (lf 1130507971483648042) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15101321433) (lf 3539301)) (node (node (lf 1777817) (lf 8412616117599299239990) (lf 1777817) (lf 1777817)) (node (lf 13893181639) (lf 101166210482214) (lf 13893181639) (lf 13893181639)) (lf 140203773452495) (lf 1138794)) (node (node (lf 125355399856260) (lf 8265096218100487585864) (lf 125355399856260) (lf 125355399856260)) (lf 16040845519) (lf 2105595) (lf 139648178307096)) (node (node (lf 35737416605713) (lf 1008926170412744794) (lf 35737416605713) (lf 35737416605713)) (lf 16711884953) (lf 3424537) (lf 125355869110316))) (node (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (node (lf 12953526449) (lf 16443179088) (lf 12953526449) (lf 12953526449)) (lf 13134604257418382426148) (lf 3375481)) (node (node (lf 12684796045) (lf 9371927874227233570870) (lf 12684796045) (lf 12684796045)) (node (lf 14564270277) (lf 8191327254005001420868) (lf 14564270277) (lf 14564270277)) (lf 2056437) (lf 954873081494143048)) (node (node (lf 162730942472228) (lf 9150611991234194735176) (lf 162730942472228) (lf 162730942472228)) (lf 48933972369429) (lf 1720444884026638398) (lf 7822338305145354944536)) (node (node (lf 11437512784544503578646) (lf 1130493675819008012) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245066955) (lf 3424567) (lf 8412580083304722071596))))))
set_option maxRecDepth 524288 in
private def p19563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6840c64b5783d606a235bc51d0d6d2d4e0ee826e966f091c1344b178ac606b40d58aa9838a063a302c60f0c2a1a5430b86050d5208d427a857c954f1a5430246378c6e182c2e14a2d953203745164a9b8d06184254cc5cf008529c60a181cd031d294601981009473071c0b84a158a9a27fe2ae86810d2a1a4a2f6c6750bd907fe42b81ff0aae092c463479b805a010a3cccb3f08b507fe0ff88568d6f14ac2a646458d2a19120ffc79913fe23140ff879b0bf907fe0f8853303fe02c435b8b550f361a8a35bc559114e141c288843108661adc45849ff8a6614742a686810f371a54302866c8f33155c46346b787ae0eba301cb530c051a0e34286828c771a5431d46b584d22d5c301434f951e0d3c54b469f82360992039c11900e519b60f8824b04691886350869f16b917de0688042823f047c10280c28bb317dc2ec8a028bf31564531867314c117de0cc81951471179e06b8042816b00f405a45a1807a16822f2c08900e9178e35086028bb701fc13245d9832627fa2dfc68f0b7d175627d855d162e19da2ddc5bb0af9173e2b18561005600b40804353869e0d4c54d45cb8b9201d22dec67d0c4116c622883aa8b5f00fc0208a5085bb0a3416e407380ae01ca2d5c55f09d5168e2d180748b4f19f42ec45a38bb219f42e445a180ea17242d585d9017113fe2d885f88927134c3f0434d8d1a1752184c02b054b12ac0234163818a010a0aec0d70761017e02f816314e1017e152805f0ac607640d381cf02ba2a2a152c2a500662cbc54542a580be09860b181e084bf1a3c2f141e18ac6061e0d481ad00b2073c09e818e830b1a3430e41698c420b6a0b1c1150aae072413c826080bf2a2c02f815d8aae045413b82608213024c061405f80e229ac02f81c914e2064c5218195141a00cc59740858d1e173a02fc109151609d4538811500be124c2ab806f148605e452b808504060992084c1150aae0984042c05f0926074c0e48a5714e205e40378a4280e30164038406d80b62cda02fc5590a22141c3cb806d00be048c08d8aa9146e0fcc55186730769017e03687990d7201c45358185030e124c3ef84c508d21ad435b85590f2e155c3cd805f0a26141c12084ff04ba09840fc81d30392295c1098a7102d217942d585c9021201d40428a0d02b703740a8c02b008504261a683090afe12f4081c6a301471a5433640958bd201d42d885ca80e715645b84071839e062a02fc05f146e0414514806d80da2a2a037c15b001e058a036c557040a09dc12e405f820601c4037806d09261f7c2ac805701d603b4077800d0032022c04b8a15141a28a4010805f0b7a16fc2e085a30b4e16ac2d085f70ba201cc0ae8a4302a2027c0518009018e0a945538b2d153101ce081807300da155c04a826104ce09e40f08a70812b040c03980710ab2155c03c808103a6073c0848a5714d62aa409c8451025e09740fc81690bce16bc2ed825f146e03ac0458097012a28a450a80b7018e117c553425f820a097c51441098ab204340848a29146e2dc604b80ea869b15641a8834d153e19cc55144938926155c12e84ff84ee2a2a09dc13b02e5124e257849309fe27ee06f804889ff143c27f802f0062123241fc031008d16d62958b5b0af5124e4fd84ad108627ec2578aa70aae203442384a3107e14c42358b710d4a16d4332849305da2a925b8c557108e09042bd4b6f8a622db62bd85bb8d3e16ec348c6910ab927ee12f89fa96d7015c07549fb848227ec2ab85110a0e2c344228b6b101e129c420846b0a5a153433f85bb0cc2124c16c83b096d7155c55383cb077e1d1c5a58828961b14ac5864b698a22141c5b3c2e506b60eba12fc2051515097612f807d04b92d962c784d70b0d2d8e2a38219017a07cc10846018a4e0aec21583968b7316e430041478a4e0f442aa4145828a051c28d4b5b8d3e16ec5ad45b38aba16cc3494b6185460d025afc52d0a952d76295857c968b2d143014b5b8cfe152a5acc1f3003d184e29d85230b32086c2aa45b38b66193422d45b788b619442db861304d52d5e2dd860c96ab14cc2be4b538b7618341354b5184d607fc5a7c60d0bf71a842fd4b4d88b218ec34a864c9697149c1b683d3085a02a41cc4b49885a15c2150c2e3054119e633c84fa8c7b1a1431e4b478aae14dc2c346438d42190a5a2c6a10cfd2d0e0f48082963f143c2808b1e968308f42b84189839e062259fc6830d0a193a59ec533049207f2285c2970a1519ce02d8355052e0c72002c5570b2608ec2b84003967a0ec2000c005000600041a382ed05b602d4311849d8ce6176a24bc2e5092e127428d4b3d822e14fc2284b3b80f6007a59cc51f090a05062ae86590d0a1a5a09fc13f0282146a1d6c543075a0d541724b3786ae0c7259ac35f01052cce213833c9663142428a83ae965f03740214b2d81be0bfe17f80449657109c1a04b298a4614dc2aa4b278602011a285c05b06aa0c521d9c3b30a160eb2592c55d04d21a4c34a860e8a9f14bc1e4854e964710bc11f8570964314442818b1f847a2c7621785709637105418384c716330fdc2ae8643162f1a843484b1583a2062a589c51d0a9a11fc588c6810caf1a5432b4b0f884e15c21fdc415060e0fea586c54d0af62c2e33f8b098d421a7a583c51d0a5e153a582c37106e6007a581c1f1048608ca2a5c51d0a95) (ReplayFast.packedGroup 6 0x161a16fc5570b090b762ab858885b3149c1cc42a58ab2101a0ffc559081107ee2ac840a83c7156420241c38a4a12320e0c527073d06fe293839a8377149c1cb41b98a4e0e720d9c5230aa905b62ac840c82d300c459641638b2215c2089c02b0bed042608980d30185032e08980cb021104d611d81a6821f13942b840eb8226034406140b982f2078a059c02b02c5022e2288375081501ce56e81fb1575014601681ba807f1a342f0402380a229ec011805114e9008e011807300a2044407185130a0e08440ff803f14e2156402b80eb003205c40ea81b2807f008c07185130a0e01cc028821103fe157c01f8563050a03bc2b08169067a05b2028c02300ae156408880eb001a2cba01fc03f038e008c02b8559022203ac00c800d054a05ca01fc02300ae156408880eb00322aa42ac802300ae0444075800d00e6144c2838217037204d42ac8057022203ac045800d01de038c0ff8073165e010c062812b02d2043c01f8561067a02e45318aa314462a845058051021602cc1a480870b45043e2ac805701d6022c07181ff00e615840e58083067a0d0c1af810f02da298c5118aa1141601442d0416d82da233a0b4c169143906ce52e84bb151502e64678a35060e02e40fd8a450976295a0b6c307017105a60fd8a4c817302e4466403f807a00fc50c4023945a008c25c41358086037453a4023845e008c538816d14b9025617083b08047008c516406380b22c52011c0230abe018c54784eb149e29bc2ac8557037e045c1af8a9108a2117c5498095147e04e453a40958ab2155c1af845108a602241a2803f009e02540828a1f07522a3414682ed0c3902560bc813501120d140d9803f0aae05a404a85c5091e1a3427185f503a207040f141bf949e2a541f98a7514de04e451f817900ea29bc51f85630ab2297c0d381930f2d06d60e884e2819b00bc023406380c6008c2d540b98aae091c479407580b2037409c8043001e00ac58b818c80c7018c02c81d1031e003c03a80b9165e29ea03ac06300b207440c7855700fe01d427140b98046018c02c81d1031e003c041835f165e2a1c0664075801e0a92031c1070aae018c03e807f09c6123c03a8a5314c6044c05c8a2280eb155c031807f00fa138c08981170612008c11785630352144c28382170ab229645228a6914360fcc0fd80cd0fde04e42ec40638bf2018c1178a4480c7008c2ac8557007e018c1af845108be08bc03a4169868a179203ac1b5020e013c52c8a6514ce02241a2807516ea1724530867d051a0bb40b4406380c608bc0158a6907e62cbc06640638ac20cf41178062827300bc59740cd8ac6144c283855f041e0a1446740638ac606a42ac85130a0e155c52c8a0314d229941f983231026268c2ec824b005e2cbc10788e6804728b401180630226144c283821714ea037413f822080c7008c08b85130a0e018c10b84e7019a0b64011807d00ee04e40e1818e827308bc5358a45143607ec25a40b983f602440df803f027202e2066c023022e0d4c031c11300470fd402c81c5031e070c1fa802309ce28dc5158a33145e192c2b085130a1e141c2508a310922033410b8a1703f60cf42ba402387ea01640e2818f03860fd40c08063140e068451f8023149e00fc273834f00be2a3c0278059038a063c0998a8d051a12440668a1f012200242d2868f0c3e0b720e1c00f02d70bec023406387ea01640e2818f00c6003c04182df008d018e273816b07ea192c28985070386033410b806314a6288c5508a0b010e291a031c5610c960cf402c81c5031606440c785070a1e12842d781330302018c2ee85e702da29322f3c561067a155c0fd8a2513fa28841918491049626ca2eec64b0302155c2ba85e71402177452a45758ab215d447e45e78aae124454e8a090bbb0c8c47784d311e515d6485830711d9018e0278a29154a28345218a9f0122018a066c50707ea01640e2818f0032192c2b185610a2615d410780c3019a04022d0c0870b41018e14680230646021c03180090bd217022bac00f0bcd0fd651683f5045e12e653a816d81ba2a6205cc0b902d90fd62738a2d0a26141c49c821714be298c5228a1b14d607ec1fa82d9096a15642ab835b08a204b454c44b58ab2155c53485dd0aee23fa1faca6b13f2156428785070aae29842508a2711fa2434485822d07ea0fc42ba84b9096a175249cc5cf0bed06ee0668042837324e40dd81b9149d24e649c8a5e950f0fcc5434a35945212ec50d4a2794d612445224939837e2912087c10b021e289c0398a34919f24e446745c780ea171c313c68f0c4d0c6602d8318940329143258a00940f281c3258a5e952f156418ec05b0639187616d861d0d1a18c41b34a0d94d6192c5064a47820e013c54b41b5836a06fc5234b7586be041c02783a916ea291454b8a1a96eb155c0e8849b09c52a5e04881fb0b41192e0e28b7480bf017c54b45f9845e298a2f4c67d0b5117762fc83f314d10d4e28385110769070e1a98a9f06962a8a0e0c19314bd05ae0b581c10386293a0b5ca57037e2a5a04ac09502d502e62f4864b0bba02e25bcc13d035924e61218b78919f15642ab88cf049624e2521ca6b0342290a5bdc06903552de62ac8557048e23fa0d0c13d03412dde037815f027a06a25bac0550346062a5b9c27f045529c602c8a7096e32a6c13741a180b2)) (q (ReplayFast.packedGroup 6 0xf5c535454f95161ac4361854f0d311b562138a908d331a64095812f00b6016436a842f08461c1c38e872903060c1c574471989ca0e2a36ac23d00270154009800b00ae02bc080454f8d861ac42a78699885a08f434c454f8daa153c20784170822034c388454f88a604ac2a783bb1549153e2a784c90e312a9628e805b00aa2c1c340839d099e1c2c551c42f06792a86267870a951b107454646998a4e1a6254fc4c70da12a7602a800b00b200540af81aa9533015402c81a8952b0f840dd416d847605b2549c543012927f621289fc95172a2c37d46dd8a3a092c58646bb8d76054c36e4a9180b6015419e4a8f88d211fa546c05b00ae10dc0ff46b180f201dc02d855704ca008a2a7c51d0d621bb438989ff0a9d1c2e264870a9517002c10f8042871b0ef41b5838c8983060c260471b80b6015c20f871a950f10641cc4a7b860e2b22537c2ad03060c1c576472f88d2060c18384c28e370dbc0fd46fb8256089a37cc05500b206aa37bc00b002a0562379c59305b91b4e1ef859514d5182632481aa8b9312d4304432b8736102c23e425b8e4a092c377422f801600540af416d80aa01645ab410980b6015c1ba844502d9035626486f281a7016c02b837503f502c60098077018602c406a80d3021208bc0098077018601e4095825a845f04ac1178b4b0b920cac37b83bb025a1be22e4cb4b0dda0eec09686f0845f016402b8abf15d608bc579432b8a5e07c41218b508213004c03b80c301a6035403c81090ad208fc11e825b00b229ac37a86fb0da6090c57381830e5d04260098077018603545a5807900b6015402b812b0196042412d81010ace103c2178a6b0e1a1bd438d86fb0a42090c5578af104d60cac2e44a6b8a7206ca534ca0b0715299e28e866a839b14e41ef85990365050e0e6814302e504ee0e3813a94cb00d40354a638992134c5b74a618992060c34885e30465052e0a4814b0a35182e147860a94bf09fc0f64a5d862e0c74210868c94b314c42bd4a57822a020a52ac1170105294e08a81c904f2096a017c02f00891886310867e949f2c442a64a4788d20392522c2a9060e2bf2521c221036528fe1ae82de946f00dc0574a358aaa0e7a2f0c0290bc128ce02c81cf0105161e2c380a08c3b03f430e4a318392096a517c59105bd28b623985450a35286e1aa8a1a8237046c0e7825a9457092c5838b0b0af928a631c8b090af1289e233847e944b16642b84a23884a15c2510c4250375287e1b781ba942f148c50b4a1d843e06ca50dc29705c928662d0866e85af01a40d642cd859a004416b4a178b2a15c2506c035066a0a441674a0b89ca0e7a504c4330822116a503c41f06de0b62501c6810d39280631d865708fa13dc1c549fd86da0f3416c49f986de06e249cc0bd1217151c1da48ff8a8e08420dfc36d037d23f61cd84b5098523ce1b682d891db0b140e148e78b3615c2467c647119b1a0c2a647ef88620a923cdc64d08b11e5e2a380bd07a60eba350c36d085a06ea333c6670c9d1a7e26484c28d3b14ac2a5469b8d02152a34cc59d0ae11a5e05681b88d2b11c4237801e8d270eec5b0838a8d1f0dbc0f1468d86ea0a92342c1e7010519f616f84dd09b619da33dc4dd010519e654d826a8cef04a4041467581520b62338c24104d519ae4ff854a8ccf1a0c2a5466588d2130a330c1cf0d3d0d1629f83448cb701540414659801a0562329c42103f5194624a848d072d192e18c831d05222caa324c52502bd110e221864186ea078a317c53f068518b60188b268c57033c061462586ea107421a81e28c3b03ec2b8461b8876118a14dc29b0532146a30cc427066d01ce0398af085270a4c167427d850609f42b8461786da06ea30ac4db05bd182e17982e48c0314fc2c8843b05b917fe09080c28bf32d3c13445f788220e622fac593068517ce21585708bdf048c2f745f1879e0db4300420b847e06aa104c20b0412146a2f7c1d7166917a6196804c801302d424e80088bcf0a3c16745e5803a0b422f0c389014117662ec825a8bab08c42ea45df827e05822eec02f008517660eb82de8ba314fc16f4091820a024405a45c98b0a0ea22e2c64307ed16be1d4858504d50a4e14a82930a3516b62c68b288907164429f843b05bd120606c879a875b0e7c2aa8458842b151c10b420d841a143410a430d875a0eba185c51f0901039628f8482809f013c07242db80a60c3205bc04105b500f601e80b680c3014c185404d809a01821c7c521071d0e36290838c8a9b14742a645518a3a15421c5c5210715121628f848488fb147c23e447f8a3e11fa2d5c6850cf116a634286648b4b1a142ff45a38d0a177a2d0c6850cb10e7634a839c8b171a5431545898d2a17c21a7c67d069d161e33e85d08b0b185c30a45758c2e17ca2aec6170bdd1556329865089f7194c32444e58ca6190225cc6530c5d12d633a8670891b19d4333445f8cea18b2206c6750c49102e33a865a86a71a841a944098d4219aa203c6a10cc11016305861a87eb1a3c30c43a98d3a15721cfc69b0ab90e76349855c87371a642ae43998d2e15721cbc67b09f50d4e33b84fa801316b4004434f8b5200220a3c539028d0d262ab8b64831301640c4431580b60c52035c05500d50c5e02d83168637016c18d418f80b2063a0c5c0590315063602c818c868b155c2c543438aae) (ReplayFast.packedGroup 6 0xcc40cb8a4697a30e6c25a8bce902f131440b4afd803a004457e4bcd81022f325e7c46b09a612f24d5c4c9098e1f5a41cc3990b422cb240cc839099a132c40c48399072133c4d548178992131c40b4bcd83da0d6257ec29f05222bf25e5c1c3059f12bc1674bc989a621a25d8c4c7098a2692501ca0114050d661ac84ea9417132c35f48fd898e23f21c7ca0b071d0d565d888c6852f0a5c1aa8316978f1eb43d987af09a629625e2c4c507391cb61b5872c9787050423f46c788d21314363446d88da150c28d40cb81960eca5e0cbc112e20f2c3c54bc1878a0f243bb46678cce116a34bc42b058e1a5a5dfc23b14492ef628e851f11752eee1218b9e971f16345c74bb984922e7a15ec2bd0b8d1996262866496e32dc42a5469387761a4c2a845338a6609242bd4125824a020a349c42f0d0218ec3494bb78d0a13aa5dac54307552ece2a184a08e5b11ac296872c89cb139432e4b9d973a1a925d8c24910ad2336340854c8cdf14ac466866e975f1a042a848fd88d623f21a4c36b0691233e431886110ca21b4437836b069214ac467437986f2146a5d6c379017e242a04dc0bf06f2026a5d5c01102bd2ea627e8570974f0b845a74ba587760e3a512c52314492cfe59f85508c4318842a54ba3857e0d025d0c4b50d4e15ea5cfc679160d2e7634186b697371474290889c973304440414b9783d6126a5cac39d0d021ada5c9c3b9077625fa5c8c52b16252e3e29b82dc971b131423488fc971714ac33549ff93fe15425c4c22315012e1e1dc83bb10fd2e161dd83bd0eb92e0e1e486e8945714cc5154a47898a291a2d5c4c50b55194629386508bd3021c2f44b0d8a3a2c3254ac42515291bce06f86f28807047420145c7885e171a5c0c24916a92d862c98b608133047404c46998b2e1a6254fc4cf153d1af62c786bc96ff00ac02341cd843e07325a3c58d168d2df61e7861696eb0d7c0e8808296df0f8423140cb86d2032a5b2c3e106de28825b0c2510dd52d6e0a984cd144d2d5e0e381768bd7195c2f54b51803200340af45f58a7e17d22dec27f0b792d3e29f8375088a0eaa59ac4450d19291e1568a468803109416c409981321002597c36f05492c2e23a801e8c6714ac585449b8b3a13aa1aec49b06b9100e1ab840308a118ae04b811e8b7b04c40f683f5885208fc473420181260804315436385de0cb40128087068e0a1c378861f0b7a0fd431982af077a0d8a180c03106020112596c4cb08f91afe29684670d7e1532594c4670e5b1cb42a64b27954a0faa58bc42d03712c56209836b07152bb6209836b15d92c2e5ad8578946b28d422e4afd82b2070a578c42f067d2bb631d838a95d7163c2b840b5811a02d2574c10d016909b61368a9b0aa12b9e50382ce954b10b45524ac9848e28ca55fc42d11e52aee28a81b8955310ac552c36d03712a2e21781b894fb1a1c2a84a6f8b0a09a2530c183160528ce31086b68e630db4510472f8856185a396c3530cfd1ca623484c508fd1c9628a850907611c8e233847c8e2f14942b847158a5615e22e3c069068101862e380608ca7091c5ae40f58842194c07a833c8e2716745a0425b899a096a387c59914d51c2e1248b550e1309a4354c5850d511bfe21185708deb16340a346098ada1822379c30300951bc614382eb016d1bbe015804485ff00c417f435d86ba0b9230ac58f0c291bb614883148dd715041a1440188022daa221c4210622110a374c6790aa11b3e1ea84628d9b0d6414f83168d9710ec2c883cd08c51b1e1cd84b509791b1607182348d8305cc00a80828d7f1a0432b847c8d7b135c35cc53d05bd1ac6267832e8ca30db4326c5470a350e36265838c8c7300b402445ab8556153e234847c8977150412886f287b70dd40f18a1b07690e36154847c8707045451940e589ee0e0c07243698a8e0eaa1a4c41108660fda19cc23f00d206a20cfc4cd02a607740cf4265959e2b7425d8ae482e305b4039c12f0a9e01cc37040d58a7a0d22069c4170a4207c41258a608163168430340739516015400b800b0b3201cc0588a6b01a60f6c1db8339059e035438987010e3a1c1c209836b054e0e2c55886390c860fdc1918af681ab2a2c2cc83db00e602c400b800b14d60ce416783b701a608f429186b104ca05c41c686c90e1603520b8c6c702e20352132c6cb0dfe1c44381817106c2104422c864d14fa0e7212dc153090905c658e8aa081ab105c29085b2816316640a3407381a61b14217842d081e2a2c2cc8539086205c406a80b100f6005c25684a909620b9403982df09a20ed41b486df002e002c16a81f104b616ac38b87150a3e09922d5c05b00b2148413286cf0e1229bc396426583e214d423586510b56059c33786bd0d721b04263872e84b71c4438f87210d7e1484234853502ce1942039c0b100f201dc02d826500e61ba437586cd0e4a096c38887210a42298a375c3070e0e10cc38746e98e521c8c21987308d8b08f42cc85230d6215c21edc3db14d51ab621181fe867310bc19c417180f200540b8433980b6015435682fd06711ab602d8055002e002c25682d3067d03562a78a8b0dea04bc06a86ef01a7108c06940d58b32051c36286ed047a1bc42cc80170016073453586ad07b61ba406a842f0dd60b3c1c6c361054e2bda06ac5210822035402a805702020274505838c8d33))) (q (q (ReplayFast.packedGroup 6 0xd8422e497786d2030c1d9477b92ee1dec62d89c892972f245ce886c924f253449389411296147420c84c70cd532be263891c988b18cc519824b11a7235426988d297932f244354bd9882e10644cb42f186c20bc24f8c247170526262168b05003e029c16c4979931225e462249d9817a2f641d9837705c924e60348aa2926b02f4106490592720faa47dc90511f5245649a891512620ee449f4935926a0efc1dd8912931326244ec83b913e125e61df83bb12f132b64a68917077e24ca655c0c1121532a603f8130994f108c0f14b3d83e2059c59e464790ca2174431885f10c210cc32349498a5a2522473c42911cd32961bd82a49887153435b8c42980f092c4244b9d973a1c524d1c9a3180d328e295851f149e0e145ca430f861e2cca650c33d061f192c187806c903321f41e588188f0b1d441e588728e771e141df83c30e751e1640283cb0e791de63c283bf07861de23c2c96507961e1264fc2ab17f917fe1d885ff0755327642e84690719324e4538c931119326e21482bb0382326607b8340992f224420a88aa992b060418284c2842708ac10944bd88d212f2537c1dd14dd324e20a866a84c7072413146bf85461afa648c43b0d79186e2c8861a991f054c59c4a1d8d5215ea4e0c59707d228724d0c9a1082610544ca49a19382106c4d04c8d855a0aac4a8467d8b2219f2645c42d05b1322628e8b94990f10cc22d4c8588d612fa150c2b5054130ae20a8c2a9617150c28d847388e62c2a641c52f17dd31f628f8c7c99031d6c5a5889a97df11a42628bee8c4314ac3104c7f94fa11fa63ec4cd17152c462628b1098f70edc4794c79879e23ca2c4c5890c1d210e26684c5108531de1e4855098eb163c16e4c738b1e0d0a53ec40b14f931c62c786ea951f2a3c2a84825899a13144124b118a962a3e5888a8e8b8b171432a49e3813a31ba4e5c9e31395270e20b84111385193e2d0864e98df0f444794197860e065a636c417180931ae05483e705b12e865d08c6698d3134c4004c6788d212fa632c21d0365318e20b84111375318620b84111125317e0a9873298bb059c24a481996961d6a40bc81710310ebe1d783b106b6114262dc3c712cd2f4e268843117a531660e885f498af13441208b4698ab14745c54bdd97ba0ea2337c35706310fbe1f7866e98a70c141518336969b021430f432f87720cba323c2a706c20ee45a68b148c7b191c31e8b1498a300d40804a3586c228d2627c423142d30d61538a688e1707743854c23885e285a4ccc419082e220a4c5c39d0d4615fa477c357062d204e4098b8a8f3720cc5ca445f9332262a197c36b054e0d841978b15060e18ec61d879a865f0a9c1b0838b065e117c31f47f388621af23f6c7ed099e131c3f947ed91de13243f649939326133c26388249327264c2648810935726ac61a87e2842b02f410a43fb86d60fea4c5cc23083210444c54c23931a10544dc4aed95da204e61184c70992204a419c833098e132440a4833934e133c4194c4d88661fea4bbc9770ef5312e1dd83bf07861dd2624c52f0a5a23e2623c673075525de1de83c112ed31164e583c512d1241648283b911c124d649a892a988714b44614c4183ba09a25c3cb8710fe22cc1dc889c970f31045c383c510e5310643b83bf112924d61e2890e8f1b23d41df88dc8f0f104c49a477b8f1a1dec1dc8786987f0c4419b4bd5916222d44598bd50c652e9620b8ba4921b14ac297852d121930f61e2874c9877231c21988a698730f2c43b4c37885a02a45328100986b133c4464c33883210444424c3180ee04c2617c05700aa0402616c415102930ae348864307f530a62928aea984f0b141488316908b211426384c91039211642284cf136d1ac61b086b0984b0f241e28b4b0ef928d61e38a34936b26d426384c9103526d642184cf1369308e41784cf133d1c26384857a97eb10b44f0c36d13c10fbe35b8b950cfe2c241f78bf482b304fc0ac49bf882e10444df4c2185220c6a5e9c58d17a5307e2968a66983b133435f499b883210444cd49e187a206ea4d4c9e1082a10444d449e193c210644d04c1b8a8a11d428d4c19910e10544504c178a3a27fa22cc36108b1305660a891d082a24d260ac4110832246a609cb110a9530460a987a2981f107c1b781bb140e0a4401c82d08fff13143ff43e587ca0b62606c2491772115413586a916a9302e4f48419135d302620f836f007600dc0dc49bd83ba2c924c8c9bd082a2642081c4d3179e040c52c4c07938610544cb498f898e13144c74c05903e10444104c038a5a2852600c2a3149f1314527854e97ff13341ce4719855616ac32ec7190cb92ff60a0854e97f7104c20d888493bf104c20b89de9347104c20d89a297f316843084bf78852118a337c66f179d2fd626985310af12fce1b58a6897e30ab45004bef82a62c4a5f6c14f16252fae209841711412666209841b082e26624f1c413082e278a5f4c3bb12011ffe26487fe97cf109c2314a39801e28e25f2c41b032d2f8e233852d16252f8626284c90fbd2f7e1dd88ae97bb16145a94a698a4229a25edc37517b3151c05e83ae97af232426988c097932f24437449389261f9a5eac8b509a622ba5e9c53705bd291e57e8a46971b14b42a64a47979a0c5a25cc4d109d50cc628e8a14832f0ab42638521073e0e645c684b90b42) (ReplayFast.packedGroup 6 0x281c054807f01da07ea03fc2cb05720dbc38d8559143623bc243807f0549022e46a891480ff100c1868b59012d01e65c382b68007332c15b83b709de000c30b82f08007332c15b800306360bc42b18569056e13bc0658487056e0edc277836d169623cc05382cb0572332c15b83b709de122c03f82e5011613ac0da84e300f216c40ea89890a1a0532045ccd31602022c1d98b59018501fe03f880d09d60d744a4897681970edc07988f28007332c15b84ef16fe0bc415c8119076e040461b839119520b9406584510242000a08cc2cb0572015c1db898900322dac03f8119023a182c1d942f1922a117c3cd84ec856f128c29282f10b36332c5bf83a916562ccc15b8bcd0c962a5c473843501e229721d4c2f1075221142cd8ccb148e2324312851d192e27fa081c9b502050ea666582f10b36291c1d489b50c4a040e43682471152230444788c5060e040a1d4cccb05e2166c52383a90926189434e868b0b0a19fc58485b50a3a233c5c58863082a217a249c69d0d1616146348431196e32fc206c51d10021fec40187f7098e0fba1d4c2f10b36332c1d48a470c490ea6665840d173626844da886d075216143e2440d85e2332c2cd8a470c4a14ac28e89ab1716324c5fd899107de224a197c19304d10bc617884ef16fe0cbc1a0840d11910cbe178832f11920b14206c8450a3a22444ff841911690bc6251832f09de2dfc3588ccb05e221b412387c50c1a2c2446088c517ae296218dcafd06350bc624982f1048e3112178c4ef05e20cbc665840d06de06e405680a70e3615642c58afd052e23bc00f84c108e22d622c5ccb70862252a249c4ef05e20cbc665840d06de06e405680a70e3614946348431196e2bf400f84710c9a13041238492881b1034416851d182a248a206c40d167631a2178c32f199613bc5bf82f10fca21b4276857b848e0dbc2bd8cb703f610c407186050f8915ee243848b0e360b2c15c8525184e203442344ed936a26a412387c50c1e18341ce8b0909da15ec61d857c85e30cbc1518ccb0b160bc465b843119610bc6178840d105b1a7434585850cfe2c242dac247178d103628e8c69048e16d44168433185a20ca178c69d0d0e103428e8c1505e2248e5c588cf899e1324491458b99961a74345858505460c1465f8687081a1a042c582f0908f091c5a5864d0456097455746b1858a0d022c5c8650b16217c42e84190d610bc63fb87f505e21ff21bcc54306f10cbe19788c9065e332c25187e51736227443688b3082e230453188c49027105c44e47e995fe2bea3e2c2470fd1117602d8812865f13bc5bf832f067a128c2a8868108ba028c182869e8f77105c3e2464d8ab21932323c2470469117646a832f1996128c2778b7f08ba191c65984311981191e66584a3198210c42518a1b16fe332c277832f08ba154434083750d1a038c4828cd688bb1544340863b119e0c1419f82a310c22c54431432f9996128c197845d0c8e21145778bd48c8f1174665832f194a332c251845d065e2bbc4a5445d99960cbc2a884a315fa191c493884711021a2c2c286890aaa2d4c3e7845d0f75191e47788d30c8d124e2da8c4509261f8a469c8d30aa111765ec845c99af2a9c3368848960301e40f6469f9186231c3f3846b03061a7a57fcaff0aee2c02666c20f042a08aa653c24310b532965648aef886232ca326cbad0c992b360748ca48c9b0dd432649cb811607fa18bcafd062d203604081ec8c8f191c1ba8ca7052e2412323c37509810cbe22f832e89df10b4214864712f2332c48a842f081e1e6c40689b5139609ac2d7860f0a4213bc55389d51387060c119479b8a3a25e4666879a8c8f10a4665842f085a108c207832f9386191c123832e955f2bbc5578199159933560ee817e99a701f40f64cd195fa0c722f4c0250bd1333e09585dc812f046404b80c28cb3006432c4ccb8256012a409c291003d0cbe5cd8ccb1736204c4da832e999b0eec4c98b94865f227444788a9065e21fa409ca330866204a5e5c00f003a2f2a665c833116533260f581ac989b073c0c7483390662e2a417ccb50fc90c5654b8022853b0a7418a478d8f1a0f14470482d905e134c4164c458d6e19fc3458b090b0a2f1e6208bc686b70d6c1724c3b987622ca4e1c9791385191e22f8646967731343fe49c39386211460b88c891ab1adc469c68b0b0a32fa3f4c7e518821ec2260c4230d6e31143408431154e329c152830501c6130433688d289831adc34080a30dba1fb446a84c10fd116c603e808105ca16c21bdc42306f603a459d8cc791de07ea59dc423194e0a9418b80e916753316074801e9987039c1524cc1979218ca65fc24704d530ee61d843309a62292470c8d911ba0eec4704905920a0da265ec545175a146a51ac419146932ee2c28cb9848e310265bc36f194d272e12389149387270c4e54a63848e298a65ac183118932c65ce8ac917912f5628e85510d022f545ec839c8e5b1474396480590120eec4024c6998d218ca622cac9188919ae28e890d0cd52eb60f98cb096b32eb45ac8650961b091c586480d901a20d41dc882698d32b246348802908f20dc4238841108a2f6460f4cb386ea329a658c1f5003d25360ea81728eeb1dd43b983c912bd1dd61e183bb0ee925261af808b00fa138a493c9271292253262dc41908b9272608b813088bb)) (q (ReplayFast.packedGroup 6 0x25161e183c913892426484824312892346123824b11a11d8e37682430edd1bb637687628e8b2c1c4844447888e272a357c6af0e89272e2118cc28e4f163c501416b885e0cda05dc52303d602ec06e822a817702ec3798a80817705ac05d852701b202ba31bc16b15010dfe2918b8882d708b450840bb801a010c023816b060602ec1bf43658c6e0d9205bc007016d1bb6123876087fb2d6c3d0433386660ff4376471f898e30aa38ec4c5099a1b42388c00b002a057c3634707960e2d1458146d78db21b5c20886d50db51c1636a87050e4e104438f470588560b1422841638852058a381c7030e0e10443824703882a106438e46d78db2105436b46c780aa0164105440187c2100218dc31b0e221054381466985822df203bc55900f601dc02d80571395191628f86c68c1310a42da41e5885a08f430641e19826153a0b1c55702c501d611f806903d6167419c8b2303c201d414240e7847e01a407480e7003e07945bc833883cb0794188833c8ba311142e845b9848e287465f45b587aa186a1fcc01500b2002c02a860900e508b61db84fd0a0608b41fc82fb07610fe629183f914c500f6046803c845b034411643f9825a08b21dec7a9115a054c3ee43878b7219a21bfc4fd0a060ec2116c22d070e0f0c1e483bd00960544291812f06fe08ac50282fb14fe0d8c53c43bd8a4e22521c3c5230a4e0e1c1de889c870f148c293837f071222721bfc523025e08ac1808a76845b08b4291875c845b0edc29285230a4e1d445c287570eaa0dfc1c383bf15da1d343af8aef0a5610c421a875309561d6435b8a330b6a1a04322822d07f12bbe2b5856508c52bb62b5861a8217042c05a4acd88ce0caa55dc4c517f92abe276848289df14bc2774a97889a1852531c527170d29764e78b9313cd29561df8a5492e325c45c9896094ab0f144e243bd8a460ef445946cf88721b3a143c029050d291e29a8c5c9443149c11f8b489403054c394469b94021a6a2f2c00f0bc9248e49188f2943f10ac16281ba83970d7c0e54a038a7e113c16e49ff854e106c2658a0283fb059c0fe49b586da26862a380bd0761264e2938559083e15c24bbc4330e29252e2b781a88d4f10b4353406b805601aa18ac3150522008a3cbc36d0f2d1716209836b08d20ab459683070b8925262d583bf1825249e4fe8425079a248e01c81ba91f7092c0f8823283a307440c746b18a6a059c35846b59606090c35a48ef8b26130416e48e788560702423c1531175211642a81530fa11bb61ab86ec83c70c140f14833801a20ca41ac1f10469058601d801f05720582419c01b05a1170e20285c2815f00b4057482d83aa05da40cc41f1669058601d81608e7f10942cd8b6e8af314b42698578853f145415281fb053e23ba39ec559189d1abe357873f07761cf23a2c827106a0ef43a246af87920f0c41046a7960a06ea246c48d0d4d12d6234840b096a1abc23f42bf8d0a0ce42e38069047e0afc0d6813d003d01b60368c468f8b11146594145828a05d2086c10d01691bc61a886f085d70d2c14680b6850f0a1c1758389055d1e6e20f8b2e8d532e043548cbe8d8b07c4362478d88320e7233ac42d0ce91de60c184c287cb10b405483e483fb07c40fe4701885a2d02365c3c50f322d7a359c4170776199a358c1f1048607f2357c617029e06040d3464d9576070a24fc49f1299192e0348af0897b131425e463d885a31aa30bc4c518cd18362ab8c288a9f13142a7460588462b322cbc41f143d06ce29d8597043a06ca2dac51f165116c628f8bfe871f14841c741e583ca020a2c5c415073115ee21286ca89c314f4270834287d32a042b841b387d206ca277c6790a9913b626d867a89c70c440f1443f887e18520e5c1cb14a9130612a82530105124e2198b5488e300c4024445180aa016c19f440d80ae016c0fd43ef817e2d9c1d843a98a3223fa1c8cc3318310c6e209841b0e09055e2098bf282ab05541e283c90d5d055635983cb0e01040e3408aed1325032e3c688fa8007000c11f8b7f0c5a032c0ab8103025a0122081c00316fe08fc31680cb02aa332c08182c902ae10b458281b905e302a431c42c9885a30bc0548c30856f098401141b5820204760888b6a82072dfc081842f0682000c5bf810309160472081c0cd0205047611f80cb0592011a081c003047e2dfc04580f388e22f2a065c1ab035a070c0f38471031d022e0d581ad03ce063a03cc63d0691000e25180030b360adc1db84ef16fe032c03c88c90a4a000c277808b1996040c03cc0030b360adc1db84ef16fe01e4065c463086a328203cc2b700f2149400184ef076e03cc07c88f280f3332c03c80030b360adc6568a470c4a211428e89a3073a183c096826f0e7607743d940798006166c15b83b709de332c5bf80791666118c5e6843519a101e600182b7076e149403c80f3019603e450340cb99960adc03c88d5019504660c1819a81e7239c41f85111441032e20688cf0a3a21a443183ef103101e600184ef00f21494045c55911ce03c421a868c80f3000c15b8079025a1de4264851d172a01fe5fd8893082a220a03cc12d0e75000e00184ef16fe1ac403c4003856e000c4bc88c9184a22d2001c2b7076e13bc001807f143e2e1a03fc00319960adc2778b7f00fe21b43f2857b170d01fe0018ccb056e0edc277808b06de) (q (ReplayFast.packedGroup 6 0x17b4265888d00d20ce418980e719920afc007803b10fa07440c782ab039e04ac1f587e88bdb0e3462a44598e2e22e463e88c684ef0d14462817d00ea10c411e838d0dbe09dc31986bd0bd90d1603a823d071a1b7c3d7845904ee0d143f14459825222c446384330e2901d61c6817d00ea1f8c22c88c50f5e0d161a284b110fa13340a98b3905460aac5fa889a88b305f403a87e3047a0e3428e84590bea22e426685b10d022e2c5338b5f118e14bc45f88570c2b135c5b045f58a92000c31984a30bdb307c45f445982fa01d43f1838d095612bc45f88b90a5a18520bec1291162116443e84b10bda231203ac6df04ee0e340be88c50a4612c443e8075028222320bec8c7071a04a40be88b084ef14fc54b87990a7e2a5c13b81270cf617d23ccc1eb047a167426082848c671f8c4d584cd085e183445c4615899a299a309c13d03a1173e22486148b4b10b45be457d84a20a1222cc12911620f141e38a291189059621888c70a56059221cc23d0b3a264a201c23f142d0e362ce823d02f704a445884170822226c4c988a682cb231c0b2817b118a12b445c87af071a09042018439048e21aa21cc4b110fa04a4458861304360f4450f889b0fc6105c15584cd191d100e463824b10ad0e364638165117e05ec46284ad1172119c3d784b110fa1654291857d0d461a9432b85a516b60e343f1888d0872100c3ad81cd14d621ac59e8856880704a40628b230046100c2e78048887316542918b2300d209820bdc17b10fa12bc45c84390f5e22fc09488b1118e11642f6c3bb0792320222cc63316be1344340865716b62e5c3f14439918e2b24435417b85ce152400184b282cb04a445886df095612a4251887d118a1ebc45c83c50c661a7426886810d0e1a2432b85ed0aaa116444687990ab6105c208889b114e05ec0b28a2305462bc412d814f0fc610e416b4799878a05f63cc869c82f705f40bd81d9029e054c3f182d7847e0b5a514c1cd0eb505360b7814c94470db434b8a8b0b2e029c1d1847317651c2e20d8bf08d1f106c61a43ab85c2150c1b683aa8c031ba4435427d8c020454557412984fa04a436f83e38a7e19f2094c129025a1d6a0a0c4ad095222e40a088be825304a4097886a868b12b445c4129868a04a20a0c51f08ce132c0a0838c825322fc51188c5085222fc2568129111a1c2c43e827d1172147c23384cb071a102c1cd84150836229c44d868f07c6303a511c8c702522234385887d0a920f2c34e86810006195c45c89c188ce0e321a2c70b068a270238ac73d114d0d16463824710fa0f2c37441299446231438a812f04fa166c36f812909da19f41a284eb0a8228c2511c27d0b360f5c5f349c18952231238ac8c704fa166c5f383b7025e234c435470b87aa09f42cd8bf68d332d6c3d7443d8a4e288a21cc1d903d61c2a18ac4af117109f634c88c50a3a166c36f831509d6270443e84af117209f444d8435087610e421e88a7118e1a1420987e3099a2e5213ec715076e09f24e0c715076e1a6446283bf04fa226a38ac439087a1a64462859b062a2cbc345858509d6076436f8b4310d610ec59b88c6862b134434c88c5086210ec5ce88c684fb166c21285270d32231421d843906da231c0dd86b7118a10c433f868b1612161438a8b5d09a20904275831503b209f4137886a8e172dc44354699886a1a64258853907ae12b4385889b084a31bc06180f719411c2e25688b9095222fc3d784b110fa10ec4638435114e14e421e84390862166c36f836b08260aac51484d10e161d6c1e0838b0c7e102c12d8b328e1710c429c843b118e12c443e87af095222fc25688b9086a229c1b584131452134421e84390b361b7c0d989c110ae21ac3858b33976e1f8a514c2ab08ce14c4514838b07821d6c0d989c110ae21ac523848d170127fe1df89fe965f1a7421d88c68bbf30242ef4a1f8476167450f4b0181ba012a51cc4c5099a200a4a6c51f0a42258237fc4af000517fe21581ba852b0ec404985fe8423156437f42018a76184c10d84bb16c2094425483a5042208340f9894c823f119c51c40cf96020b72061c36d11e606ec01c82d100360a54148828f07560ec409080cf023e030c10080230ca12cae29783308b8711145ed4025804a0abc2e1804c96530f2434e4a6b843a0f7e1ef8a6a88b3106422c4b0f88562782583c4c5193d2c16260872709d92c062c9828503960d0a57fc871055a21ca0ccc199032a2b0248bc53d05b917662ec82dc875b090c1258916864f0c8419383ac94a300dc528438783fa0e1c52345c9897e17241194afd8b2a051a4fbc4cb098e27da1eec23b132502561ee809495f714fc6394af198261212577c3bb14cd2bb609180d494c7166c5874a238b36288a4cfc4cb098a267a52bc8a30f4e1f6c5ad88a494730ab459647219472120c3908a398a5622aa390c4d70e4127761a0833d05220c72390c52d13ba14b421d87210a5219f250fc1eb050928761b7852b140e06e41db82a303c123ee1b68a1e8fdf0f4c479466d830623ea310c66d0496038c3f786208ec70a8c2e345098a2e142410741d783ae295a376c6ed04961d8a22ec03508b91e0614787809423052c0c7429b85360b9205cc1930171281651c8046907f0bd441f478185e60d723bdc58f09da13aa3bac77b0eea312c1e583c50f01207626684cb1039) (ReplayFast.packedGroup 6 0x12ca38ac5570b1e2882078c71501e120662c781230aae2882078c74d0d9a20ec07881228fd3060c30b477191ba104446d40f18b1e155c3f48771103203c42f943f187e2199241dc6cd0aae048c2c78a21107608c443c483b907621fc1e488769077305c43f480b8caa102430b472586da2c2a226c1830cc90dce22680828397164c13c81ca86530ca41b9832306422ac21b9caf5065a2aca194cab515f20ca457b411d885a281c16c81c106e60dc408e8724900f0a8c0df47258e4a0b423f9c8090822201a3f4c8770fc7104443a477190ee1064438471f951e01d238acb4b02451bf611f8b7a8d9b15ec091465d97c621ea2eac35d0e2913e61208afa89870ab43b841238baa048c26185570baa048c21184f9184603c459a44f98aae108c29b85230b1e0dd422285d10f8a2e3c35e84f90d9a08241ed45d58cba175409184210b1e155c11e8b210ae2103427e85cf0e29197609183e30b1e0dd429f84450f8a272c35e8a1b0cb917562ea81230a7e1114084835d11dd17562c781230baa0dd429f84450f8a272c14b865d920a17622eac3e3024517162a0867c87c72a3421b83e2898708f42ab842314490ff653484f314cd0fee20d82ad02ca13c4279865d16590fde1e187e885bf08f4611412390e60b7c29181230b1e25342ab8b2310f221d420987d50952133443d83990b420ff216fc87310ea048c1fb82df129a2e1c43c823110fe104c1b581570d220e6415186430d062d7c43d87f302810fde09183978b1e155c59184fd01760b5c19c813d039f063c0e881cf06850b7e091827d8daa09f2118c4cd098a202a08cc1190e51048e091887082532d6c0a981dd0233046432f412390e6048c4a6887902521fbc4b64129855a132c20d8839159a12a44c041238252253c4a8841312aa1bf44ac84b309ae1af406a812312ae13143f1852f11ae095c1ae808282532534094896b12ba323420d8abb12d904a64a684150baa132c094896512ce0c1c1cf84fb1806258c35e843107ee13cc198412984621af421884cb0b8a1af42188415130a04a46488974846325342c7836b055a132c20a871f060e11a42e2854f0e1610c432a840b09a20b7c32184090a520fec2618231072d1c7e56689808e170c1c38545d5882a25344b0897f06d625f426383070e3e2c6c21886bd12f614b423585d511f920e615683070b8a2f4c385481b8776305a3f7c2ad08362aea3f4c459175d1f8e577848312a517fe29683308a7b10dc51744f98a6e16344e585d8846714f448b82df0482134411984f9097d0ffe15a85fe803301a416b81e7085e04041ff89390622022c00c811c8f5f16745104799860e01d222dcb3f08b51e5e20f89f8865f090c1978b028eb7131c198416589960592393c4cb08ce20e2392c03918a114ee0e78538854b14ec152472184b21c9a38acb0509822bea385c54f143212f2374c18313c90ffe02b8b98823315d408c429d87fe0d5c14e415f822e118a019c03302bd016602c8b748be7149c2f9435b86b62cc236fc3bf07762022365c7b30d53054c3f3469b80620b520e5c34303960b7234cc699135a133c41d4699899a132c40d4603908620ec26489f48bf3090c2fc86b08c03147c55d456f8ade27721bdc2430c061802064c3c701910a3e29f828f01560b92052c36d0fde0f4c1bd80a5051e06ea333c52d114918ce28e8aba8c57118c21886a88c0b2a6c35b435b86b61c92300c243106917d65848a588bdb10d40bb45b791a2242229cc50d0a0a144c28c8a108157113451f40a5814a02ac00f445989961c2a04ac543012904662648118862b006418a43e187c2326a1eec59d07b90e362298720826b07ac09a437b87a626d2063c0c702190d7629f8a9686b30db44934355898a328a1a2c4c517410c9e2ca8a42832f104c0cb4315801a0dea17bc25318b10a6611d8cc884ef114c63641d383e6306a0bec28f053206e20bdc0ad014e11ca0bbc59b17cd05ae0e9817682cb106415683bb0d3504a628e83bb06d601e61cf815709f60c9c1fb407580f2231409488b102d6226c1dd8165048201d4300416b82ca090403c88c5025222c403a886b16962e0c3ad416582ca231c29f858f00f2231428e81291162035416e88bf0862111429688a708221b2c43e86670776226c2f88a15111a132c18a416580ea21ac123807510d601e446285730dd201e4462816500ea21ac09488b107760f2444d875b0f2e215c1aa84ee82830fdc182816a81f30f44061814680f3165403c84b110f901e603c888d025222c420c814080f301e444d842f18de05f407c817a82fb09dc25688b90a3e0e6c205839d00f2226c17b88c70aae12a4510817d117d0bde3078075197e21aa13bc079113604a425688b904ee22c403a886b0ab613343f1823f14421cf42ab88a7118e091c21985b680f312c443e84ad117210bc13b8523025222c415582f7099a1f8c11f806916461cf42ab88a7118e01e4182833c85ef12b445c84b110fa0aac09488b1082e147c13b839b14d2102c27b847c857f14e42228b35171e18ac1ed42a587ce319213bc129116212c443e83c707723202067c593019d07f629a81fc82fb1a643f140e785ee0d7203ac075086208f42ce838d025222c436f817d068a231413b88c70866229c2ac83751966108c30289cb054a1c5c45c84590fc607ac1ee83591136))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa277c75107761d5222cc52f0a9a1a0432b83b70eaa0f141b6874d03760b04151854f0ead02a6054837f848613ba112c3c90a5e15343408657076e0db40dd82a30a9e22b2054c549044a0594054837f0ece23841dd87690c1209743768a7314ea0fd21bfc549044a14bc1bf85270e2a0fd412e86ed14e90dfe2168769078a1d9433485a518021daa054c165078621840b283c90796152421680a905fe10b411f84590c1902a60b283cb0a9202a41bf845987c2149c38a83f50e7e09742ac866f00450dfe0b283c910c90bfe334891282cb01d40b2874905fe05941bf43fb89921f421bfc8490aa21a2c2c2879d16a61f4217fc2ff02ca15241bf84c7109a0af611f842f05790dfe2a4816505fe08a41bf8907182e08fc207882b057b0af430642ff82ca0bfc42a85510d02028c32b84c508d231fc2a7884f029e0a8c22c83fa85ff15241148165122e08fc17f871510a627c442d491782ca2122488c42307a9047608e854e86ff10a411f837f06061832053c0ad014e1a52487cb57105a13aa27cc1d909ce13e4134416582ca12bc025490981e618740454907847e23f621683d5895e183217fc425087a23f417f8a8282cb2eec2a4822910ce14bc2a586810cae241c05184c508d21ca42a7814f0546192c0b2837f07aa24221bfc37f15060fd20b2c54f054614bc48485a510ca217c0b288609213327442f490790ce1ca4482c79f02a61f4a47ec43d0a2206e454a86388c2f060c269861691f3105c42948f589921fde26387f68f0f299c0d887868f171e2c45a482381462a9c3fc8823030616c4332840f04720c1432048ef94c21d02227c3050f890dce227837283c313140f043fd854e0ff2471c0f112d10786588846903c216460a782a30c95158e20c8b2a87f7192c426431587760fea00cc23f003102ae29f80aa8037006c18a44418b221102016c00d0ac615842ac802b005a06d20a0c41102811a4e20b8692900b147c1cc43878a6a0e1a0d8c41715dd02e60d880b88e0b1c6c38246fd94c21cda325c6fd192a192a36fc8050dbe0f144104719929213cc38c48e191c20f0c1df876491c31d9c1e5890e88bf117c60b477f85560aa43bf47898e06305a1c0c3bf07961e221a9c51d08d2293c1c0835291bf27bc20b89d691b7274420b89e8919723dc20b890087e3277c465423983e229840c1823907e224a246cc27711b2060c4ef48d98306232a46bc1930c2d234663189c4919726fc4e348c7884a20d23e3c4170f8d23164578417113120a64eb893314c220a245fc88b08362262411c823126522e63d483bb0f4922c642983bb109d229e297852d120d226e49d84171259111622384450bb122364e983bb13d521f65ef889890d7240c1dd88f88d1b25143464857885a2d2c41ac54305c20f3c1b6829518f11c4e29287128edb266444a841b110d1d863b68760905720ac474841b11e920ae20c841711c920964a084171265208e41187f88edb1db43368738904719b449747ff94721ffc4a14819904a208c26489cc901315ec001460d8c1a000a400c947099220023f5c871082a21d2392c5270e491f8e0c187068f070f2c1df878284ef09dc602841310551f26216866887b7111420f83da84af095c26e8c708c831114320459f8852167c5a041e3979e10c40f147bf8f92105c3df478b848e21923b8c4c700e90fbe2a383ee8e632eb432846cd87a623ea362c549000511062a0825908820b72183c4c7060e2f42359c4cb098a26c2346c78b07761e0a159c2b31311107620e8570888f0dd422343ab879e0eaa33ac5270a36158416c463d93ee26ba315c15104151886216851502f60b62019c1a7006606a22efc0bb19a512d65f08074892710b449143dd87860efc3a643ad86de0eb21e6c4bb06be2d821d6c5270ab2177a1bbc37716150c36439841310e9092e03282d0815302a443f4123879a2bca08ec2a301f30f3439840a981f208f42ce83ad061a048c1db8877049602a433a811d0a2217ca125c3c90e99048e11e82310d3a19fc58483dd049621dc249812310e90f7634e86810b3a237c46e84b50ab20f742f987eb11ae10642d844b591ba1a7433f8b090d02236c3b889770b6213445cb87ea861b0eb45c383ad061a08c434e867f1612092c43b849310ea108c34e867f1612092c43b849310ea1a0455383750c410ece26284b4861b0eb407c80f111c604ac470869d0d12155429588dd11b21acc504843111b6108c3468375061a32ca1d6c12f01f10dee0c0813481f3212c07c823106f60eb44898b4b0eca0f245948a2b0cfe10cc0918910875b2d2c3a689f110ed0dee42580f9046221742cd842d11a60edc31540f9909614bc07880f904620eb41bd8915122628ac2a5843108661a044888aa708461b14346437b8766257c519843108660dec4ae80e308461a321d9c8d3077621da1d6c23110ba21cc09688d307861d32186c3eb012e0ecc18682e3143508c607888808247092c58485e316aa10c441a80e30f3503e607c83ad119503e6121824711c503c6091842d0b1e08c42ab80f105be14dc07c418d8296063215fc51f065508c6078858f024618f41528231083e2bf425482be846303c43668879103212a43d0885d0462147c40487d50fc62f7231ec12301e22bf41b6863d044120264048973025225d2421c58f0e03149c380483b81aa) (ReplayFast.packedGroup 6 0x3f414c46cd81521b3411e854911f91b360b1852f13561db4198464d8a921bfa0b1c54902c608f405442f7885a070c053864c831f0bdc0c741638a4a058c37f46c990f60f14457459b8a8e146c1d8820500450fc62cd83f087030e044b483c30ef9121e24386508d8f09046384015802a005c23b46bf8aae2baa358c58f09d5066e0cd858918811abe40587288bfb0e742fe86b08987130c60b46958aae052c0e744e18b26094c27044c389860cc2349c15307c119be15687268cd3018c03883428c83112c4e543d988760f62312c52d0f1d0f661ec89d8874b20741d245db9322104c20d899c87ab04241ea45c589e20f822c8c4670929130e296852f10d50e964d784cf10790e3e3b984c30eed025e04b83a50f350bfe59582fe81cb0e6c1c78a69081603922b1c97114aa297220ec41d0ac6273a2b4caa1153e1b222b1c2a7055626b220ec2a9055626521f8c55908390f8628f8bc286f30f8446c866507e10a5e1d18297196d0dde1bc8377003d0cfe215833e807300e416944f782a60462040c0810bb512de28f8b0688b314841cd840b055611f427b8a68888b1f1450d8b4e888710ec2e244358ab2108c38b44258d2a1cc21fdc74f082a1d4a187c6570146153c62984bc83f70c3c0bb40f986de03e414881fa87ab190459a831319890e5e2a08c74815302a403a40cb886a18941ba8458815302a409680ca86ff054c0b2c1dd0231032e065816501522d2c11cc8f9109d07862c8854e81970dfc212823902ca15241cb81e10fe2132460b8331019614b4253886a872f10941bf81650a920e5c1ea8c170662032c1dd84a718910f560b283fa872f08fc1bf82390a920f521bfc42502ca22c40b2851d0aa21a041ce84c510a908e60b280a9072e08e40b2842508860dfc2638165066214b4251886a8887059460b84c7109908e60b280a904720e5e5a5882a86ff23941dd88e885ff2fa447b423982ca08e42a4851d084a0e64341854d182e14b406584ab10d508e626284c711d506c62a686831009059603a823901520dfc0d886cd0a5e05942a68681154e152409683d5095e15a4001844305fe0cc426486df17750bfe530827684730dfc0d881e18a920af20d8c0a9025a2d2c0b2839703621314264881910620eec5dd41b1815205941cb812d169614bc2a68681154e2cac11c81b103c2298441841e18a5e0bfc0f04239815204b45a58165072e14bc2a6868101462a9c3378c0d082220a42c78443103e08e44dd439786fe0594054852f169604b422283970a5e153433f8b09112e22b445e83bb03621c1c25b8532888b13142a686810146195c1a9c469149e1644394416581520dfc1a986cd02ca1524257812d07aa000c48a85690946110c0f8852f088a1e1c26488010e5a1fea222c7f9125624a426484111655110e29f844486a705943ff852f01522d2c096854d03e20cc4340867f11360d4c41141658a92059415e837e87ab10bc1ea416586fe02a42978b4b025a110c2a686810ac624ec49b892d06d605922b1c6570ec6153a221c23f153a14bc22384430d0a0b5c0a7854d0d02195c39488668a1b11ac2698a4686ff0dfc09680a888b30a5c5da437f8a1a116429780a9169619a42a68681154e158c337837f14c22052337ca611041158e297854d0d022a9c1dd856314c22042286c0a91696116433786930a1a0efc1bf84af12a51436297854d0d06152428e898d098e162c28689b88d2702a422c8b4b0cde0f141dd8563095e253a2b1c4c70ac519be3498bb10cdd1a4e1dd898f0cdf1db4595466988b202a45a5852f0a9a19a434083bb195e19ba22ccbbb01522d2c22c88f50a5e152c334866f0d0111660548b4b047e116429785490a961a040f88669095e19bc263860d0846128c48d872d124119be28e839d0362106c48e4669925624642638419066114ee36380828a1b08fc4884459884a14bc22c889b0eb6247a22cc52f098a1db45334425969602a217fc4c505fe293a1f0c8d118c6104c4ed41d18a1a074429d8342870b1c6c381437f898e106c59543558fb2105c3ee42ff870a0cc20f0c52f0a9a1a04051867f0eda07840f887e306a61f62112c51d17890596034869281f30dbc663879a815301d4054874902ca0f0c07c80a9109d03e60b280a9079610b407c8669109503e60b2842d01520f2c1e4822501f20a8c2bd8855149e14ac42d422592022374262883516fa1afc48140a985fe0894054852f02ca0dfc2a686810cfe2a9c58483e106aa298439d86090e8e14cc26984a70e850d560b280a9044a0bfc1bf83e10a5e15343408aa70cae10941aa84c916560e142a788ee86ab1cec3a0860906aa1d1a212c22505fe1d421f0c52f0a9a1a04553854914c21aba1bfc2ff044a0594470866f0c121dbc05486b70d022a9c3b042ff86fe05941e18861044b0bfc11280a90a5e05941db85490a3a10b422c854d0d06202416083e10b2e1d4c4d5858b0e9d0bfe11280a905fe14bc2a68681154e1bf217fc22501521ce43b58c830e6908961bf822502ca0f241e580a90a5e0bfc212866910b90bfe3fe82ff0992103c19842258a5e1bb42a6867f16121a0432b81650796089407c857b0546153c43c88bd118e14cc26988b6844b08940b246ed82ca0f24432852f0a9a1a0432b80f90546153c433466f8ece0eec3b4422587920894207842b1762)) (q (ReplayFast.packedGroup 6 0x74074871502f60a8c04d816f037e0fa42a4822b047e10b429384790ae20db447981d3052e043c2748033097229c428b8bb2837f154434086570a9e1a242aa83910362132c4cf89a7190e26da0bdc09b154905be2168c7a81d311e400e8817013603a40b7847900ea05ec20c8415077a14641ed84370d9505ee0d883b5182d05be60887d681d3007423c8817013612ac07482a3090a102c343816f031e15420b7c09b13f903a60df83b70e3d026e25582f0803b149c00e855906de10e438d86970152026c65e83130541026e00e871b087202a41b7869708e605ec074809a803b007428a8465042a05bc310817b15160a8c117c3b714fa153c03a416f885a1b5422882c9054608fc38e849f057d00761b68697085a11e454883e9003a08bc25589fa80e3160c3d0401d8a4e00740e9816f00e20c7433984d9094101c6011893900e201bc0a642e1882a0c1a0c2c2e10a860a5205bc34d030a0d4405b8ae88337045408b8b8e822307740cd4101822204020d4c16b105a2d1a09dc13b03510cee5bf833a8223044409846498a46155c2c68b228c4b1b3c041409b83ea026a2fac36f0ab2149c60481588bcb148443945c593aa105c4f645b58f9a105c3e1458382a61f522bec23f0e79033e11d80ce8a971ed420b87b68a7711e41de841706aa054c3d245198f4e054c3ed40e58a3e0aac072450998be1cda161c44b09750ace1e782b3015a0b0c58b43718556220a163c51f083619ba0e0c37113120b1c05681c089df204c45944e39262105c49f44df8cb606a224fc6db08221b620c7c18f079230e21d4c0bd16c209445b189350752127c4d040958a922e1c04a887c899f1eec3e744c3916a105c44f41b580ca06d225ccc4d14e2083a224c2ab05522462159c2b30d4d0fa60e580a886f3152423c84b280cf10bc0338ba285772fac6308894845f0dc44c441d786de112427141cb839608bc095859d16421a5c0eb82bb0089075e2178c991515072e0eb8593045e10bc11e81270256004c24b81cb0ef5098622484df0d71075e117842f047a075c034837904f609e4130833905ae2c8c330813d14a219221bcc12b03ae15241138a1e842b167458f41d7825e04ac1e180730b3a0854040827903ae13aa10ac59d045e04ac097842f047a1524113821503d20de425583eb15060fa21bcc127045e04bc0398075098a10bc23c890d0a961a0432b80a30a9e0a8c19b84b9060a0de433544b9987e020a24bc50717510f0e27783c30792225223ac01d175511762f2883308b908be2a484790b3a11d4031841f045e07ac10a8255090f07ac3bd44758b3a152423c8063083e08bc0f582150102075c5cb445f8cae10d63948074883f01bc03143ff899a1a4a1cbca270bea1952195c241072d06c628e81b109e20caa1eec77111110c5645a889f062a22421c7c3dd0f090a4e3bf838e83a311e414941498292074207cc41f01f10ff62ab8842829b11d40a6437186e20ffa1edc41f1439058e29f83da80c7058c22f83cd04ae018c093853a80c700140b1845f079a2d842688615025604bc0318487063210d41fe87210cf50ff636180750d760ff221ac005102e10d44cd8c1706620f243124487847a049c211867b0e36004a22fc1630b26152422f81eb02da085412a877a82e305c42ea445f82c6111603985d485ff0bfc60b4435877a20c44d289db13ca1ba453d43fd83061aba1dac3b7100d0ece0a88298874b2e5c26883b2823b047403a4385897225da165c4d10db9058e0b1829902560542147c4d11909058e0028163051e0e943d988910d5204bc45a84190b8a0cc2147c163059604bc26686b70d02147414783778d6e1a0432b8a0100e90da635b835b8b621a02165c6b70d0614743eb84cb025e2a1c3ee4163800a22f400287df059604bc444816311590b2e267888885270ab415488e2851f130c3d44215847a1bec1424173847a08420aac23f0869040e20d83bf07f9001625184af0d8a155c292858f000a08fc5108908800b16d408180050386029c1c285690d9205ca002c0050d8a040c2da8557042a0a3c1db815507dd0a3e16582b90d8a16d40028173175a155c24342159696040a0b9c56906ed040e2da83b50d8a001412b85250a9203cc10a877507d60a3c08181c302e608ac28a851708de14242ab835d092e0da42c18292820715243ba82a302050a3e2a485b5042a0fac22286c4842b03cc2da83b50d8a001412b85250c9a0a3c0e1817308de145c28a855706ba02f410a849706b6242c2c183b70527163c2a8845f0d1615f42c284f909d50a3e32685b50d8a00142c7852505460a3c08182570a82155c1db89a106ba146433e829282071544081845e8cfb002c092464d8d8a00142a085cf062e1f122dac67d085216d4326467d800a193409684430016011221bca8d086e19f2364c3310a5a1b222bec8cf0fee200a053c515014e2c5a1dac4af07690fbe1b682b907de109616582b908490ed600286c50afa139c5b041b5885a003405681b486ef1c6c3c4414d83e60532171c377003e146417183b48afb152400286cd047a16742be80028d9b001410c804a819f09442a080ce89871e343d1418f969630f43aa40058a920014054823d11f9058e20c8c88800b02a42a480f3000a04d40c786fe800b0014251816310561fb4261400581521b34292864d000a) (q (ReplayFast.packedGroup 6 0xd2c0598a4b0c3e188c313849d05b600f45748091021607e45718abd15ae015c2f7800984ca026408d866104f6160434a400195722b7c18f8481156e023400d8add15b60a34020805301660c8c1908aad15b229940778abd020a00940448ad502d2068c0d28ae1159e2b0c0008137001100960828481156e023456d801b15ba00942eb85a704be043c02781af07e62b8c08b865b06be2b940db81bd15aa068c5674025820a120455b80b30169006e00d802181be001c04a401b8902001c556802b004a006c56c833505ea008200dc04d157a006c5718481156e023c0038aad15c202cc2f085cd069a031c0898ab8804b006c5718ae115b6120455b804d157a023c0038aad016608e401a8ad88037001c556801b00d2120455b8ae1000e2ab400d833515b20e240148adf05de0c7c0268abd011e02cc2f085d3080a0ac423c806f0902001c556801b066a239c56c8ab7009a2af4047831f15be292c526861d08c201cc0598ae10bc200a417783890ba61014157828b050e2b6c15885cd007e10c41828a49158611ec58c82fb009e00940828ab88037021c56c829d06ae120455b804d157a023c0038aad15c202cc5258a4d0bc2173401f80fd0632006c14f83ed009e04140838ab915ae08240754087800e00d4556404d800e0982012c0d1009500861488ae70a15001e56f808709022adc01080b3009a2b840508ad905de0e242f480250b82001c2c340a1907e01345708adf010e120455b802115b60bb41a38233063e0c8c56e80a106660a7416c829100620b3c34d40a195be2b6c1a38ae105da02cc571845706ce18c405b82551571013656f8481156e00840268adb014205a456c40a1868e09da026c08709022adc01080b305f20e8c1d38ae31572043404685d70b7e02142f4804d01422b6418f837d0062179a13bc32d05d208ca086c481156e02cc1d3810c806b0a142408abf090209dc01a8335052212bc16a4285866a299411f82fd141a11741e883930c1909de55f8a0c84c303bc556425581a20c0211cc6f1169a1782086c10d157104461b683e506021692059cadf0166044456c80c5060108ce0438365009907c6173804a82232ab4062804b06060bec570836315b500961968024812b05445564073822207c404a807503061ad40ee8073095a08ca039c11103f201cc05485b48467044404a807514c2181c2d0855b06aa11a4119847e822308e413082550dfe09dc0888073012a237c2e282850d6e105c3458cbb125d0a16039809511be171415e893c822301cc04a8111104a0dfc46d411180e6025408882850a561adc5f7868b1976226a142c073048e138a088c095050a060c088428580e6025429586b717de1a2c537889a822301cc04a855b09c611440a9811084ef01cc26785b511aa152a12ac4a9095a08cc12a83f10f7e133c039854b048e0a84142425580e609542618095197223141aa8bf916b509861308277095a13ba13bc355012a064429d80750e52195432f840904ed09861308075051e1a0434580a304ed0a3e45c855084ef16140f88671012a060c2ad827684c302542ad81f103ba0984340868b01461614134824100ea060c13bc0d518e20a3c46242618a920aec5c6855104ee23120f8c25500e71db416f8549057608f404a819103e201cc223859d042201bc1198a3b095608641e183eb148108ce04a81910a760b5c1de40738b3a0b7c0e5807303e20aec04a85490ab208f411988cb11b60dd433685e3095619fc2b1869c8467149458e407383e20aec04a819105be103c2ad82f10b26138413082c300e6072c46583750a5e060c466859304c2138455380a30466112c04142c3847a0b0c0958013010507c622382bb047a103c2ce84971642103423281f1098609441a141f1881e0aec20682df012a072c46588a711b607c42a683430d020dd41208aa7138511962ce8b2105760b7c35b86810cfe028c584807503c62312223c2bb0ab2103c38942df89de1db415d855905bd0fc63e387bc86eb279420b89cc868716742e783430c8219ea142c7cb082e1f020c3c18705090d5645682d7882e225a04ac0950ed909de1db85c3174e1dd204ac27709de0d541f88069029208fc20783e9153a02541ba814f05ae111c15d4095857608fc0a48a9d00d2103c04a814f05ae111e19e8311088e1a1204ac55b17c602541e143758ab61c7a04ac375017a02521f8c3f1029222b21f8c41707e111464e7841713cd10de12b80828803129c00143f18292225a1edc19b02610d16234855b068a13d42e443b585ae184c19c42778a4616541da8277081e100c2ac82ba84ef084413b43b5847e0d520f1c40f0ab6078c2bc42bd8c0a32e212ac861082e21920e7c2551405052625682bc827b01a414c41218b3a29c412b8149079a12ec0e78669042e048409e865b05310d461238110863b12b4078431387960f0c2f88230860f1ec442387e4831f15240c742f1847a14942ab85931639063e0c78b868543134c2628396852f053c03142158a3e21e20dfc4ad0dfd06d62a686b70a5a260a0bdc24710b905be2ce8172821f0104029834b0b9503a6482886681370fa42a28b4b003900ce01d80350115007600e847902f600cc031803b08ea12ac168403381d2026c019823f0a4e0fd41f88511036a10040244033813603a40b7817b05461c5400e81bf0ab2) (ReplayFast.packedGroup 6 0x4ea099c56703e6005c052836d026504de2b381f3002e029411f836d0279007e0fa81f3047e0a041648137003d04f604580f7026705f409941378502159c0f98017014a04dc637822a826f07cc00b8567012207d42898547026e0ad42128395018504de2b3828103e6005c05289e1045504ce4e48cab0261011e082800b095e011a094c46707fd04860e5868c823712c4025411382a217740d6410f89621c3c10f804a821b00b4023410b86da0a52055c0ab0535041e2a984290c3504161ae8721086d013e264804e82071044219898a81fb10b40e040ef878e316a075c42103ad03462a182e2819f0b041f740cd8a3e1fba063ca0309d902de0208878813313141a9408d811a028404c88b3019a03143d4809510a6072c11388ad094622bc0b380b6812b026445980a1019e031c04a88ac818f12bc06380cc819f128c04c88b30142185445a86b70d0e02340f5823b115a0e9403a40cd8eaa04ac05040998142026425880c7818a012a05bca1f02d60002053c21b019d028603a80a710ee02dc45980c7110e131c05081031129028605088af019a128c45640cd816e22cc050809b115d031e05b88b3014e01d405088af10ee02340a4818f115a026c0398719112902de05084a9115d029e05084ab115d028624780a7014222cc621868b0b0a22d465f8864814f028445a84b110ee12b4456807509a6029c3c58a590d46195c4e0854f110e0a8c58740a790ee01cc25b8894814302340538649014e12b403a8887014e22b40508895107222842be808c814f22cc28e852d014201cc2a68681014e221c03a80b5898e0e72053c8b30a5a153434086570b1e02342ab8149047e2c8c03488ad017606b40a7843481431c540464099839a1d52046c08d115e026425488b2811b026445984ad00ea22b43ee818308f211ac04c88b30f520ef45ad81290d5e195443284d109a617ec20388b5011a2d8442940998fba02642648074813302844578099016a103c0538557014222bc29687dd00ea11ac2a686810d16060c0518585097e13443898865015231c41208c410f5102d605085ff115d02ce05080950395029e3ee8549014e028445786ff0133026445640a7899a1bfc45640a1894622b405088530a5e1f742668331013601ca050c4a3115a1f743d483bd0142185443281dd023201d2050c4a30f521f744568377116902564578095013f131403a409597c6053c2a48095027a11e41de4095910e027c30a88af012a0ab41fe8894813f221c03a8469099622cc45a8297172102661de8be2812b22cc296802a81230db4159408f8dde11c41a0408d948e315c0fe402789ca2702010c02103e21d32010c4b10eba0024257875680131524004401b8c0201d2004c0210ebe006c3ac84d709060fa42a280750a3a1d5400486810a9a154427983b7078a0f0c3a683ab0be22e9c218874f16361d4a004c009044a01d2004c00909061d52010c75d00361d64295802b09561d341558026803701d43ae808d0e96006c3af84d31619006e296802b003600843a782ad0e2a1d42046c75d0a5a01d423484c507d22c4c5c6814f0d02028c046875f16c2134425f81810fd204d439b408d8eba2e3434080a300ea11a4262852d1626053c04684d306f612fa046c75d0a56006a043c7e900e902160ea86c080af134c286848d0a65014e03a84d31191013e0c183508083010425780cc808312b4020404d88de070a014c88f119200a44544041895e0104241800280831bfc26e84db0082001436a867680831bfc26d84dd0dc219da01fc52508d900f6422879c806b1b2c45e402b949e01d2014c2e100e9009e04d87508043009c35580210e421dea013c021004e1d741f48757094600a43ac87490e66089c0b38001105a126a014c02701521d72013c74909521d6429a802109621d34256873303521d5c0b384670002088424d84d1092a01d43318657061e16ac21587508043139c0108749004e12a45a387590e6606a40b3800104ea0882013c0210e921d741f4875709461ccc5ab82270eb200960b380008043139c0ec858f004200945b086eb0eaa1d743a5824104da0f141e185f10e990096010875503b2150435584e7095a2d845a380090eae1d2c120825904d2183c2d8873706ba1a12010c2570a821aac220843f0105002622980730e2a10443a9845300e6008403a875d08721d2c00487370e6614240b24021804200941788b6107d21d5a012c4110ea6114c03985270aae0dbc0c68697081e02a40128757075a006c2968759029a0f52012c4110ea61aac2298073058a029c2fa88ec80431d3c1fd84190a7a1d5200dc54d0d02028c03a8469098a1cdc3bc8075149e153434087370b62103c1518305064a0cdc3a74009895a1d5a003c1eb047609441e684bb0a82095c08b812109bd0006000883f00020bec2408ab715b2006c56e8adf06420084570838905de001c19d894e800f00843504001800e2ab40898adb00362b7455c8001004a00242eb82eb05ce03345618481156e02342408ab7004e0214059809e8013006c56e8adb1572000401282eb05ce0a341a58481156e023402080530166292c526803d15d2024408581f915c62af456b80cd1586009c00482db0c520d3c0998137159e046c0c4827904e609ec30e81ac8013015c2f7801b14960022012c481156e023400d8add051a)))) (q (q (ReplayFast.packedGroup 6 0xc5c1e9806b08e2008a01bc36d0a7e155c292813f0cb200dc0b08b16804b128c2ab858f0be60b14023835d155223ec2f8802519a203fc19f4037806e155c0ac409180ca1a0428e839c80fb17c420f4071878a2252032c0650aa20edc03e80710bda0c240fd4071812202cc03886b700fa01940208551076e032c04d89a3017e256c4c380cd11c502fe1df899713ae074431940b380e2019402085510d6e21e41e5812d0f210246255807d988601c603280410aa20edc2a6852d0a5213c421f83e31922182421d857b07b203c40bb87830796176c14986b3057d01962a4807100fa0244038807d0a9a14b435b80b300e2019403e40b3895e260a03ec07d002a15442a6852d0d6e02cc1e280bf0956210402289f2817f21e4022880e816727a4022883680fb15442a6852d0d6e15244bc84ab111901c6038808d008e15442a6852d0d6e0eec1e2807d11c501c62a8808d07922d2c010402b8772116200ec0bf003a11e407880c1110201d435b852b0d0200ac15180710186026c05940c3814611a4262864a818310a4060847901e206d4340888110e601d443d83f709a60c3c43840c188f203c40da86810cae047205fc0c30182026c05f40c3818a11e40788881071e14ac5888074818300543ea401d803a0de205fc4cd0cb900760a78545018a11e4078845f0d021adc2a8801d070102ce57f82a906e102b61f3810e814312a4452407f814201fc23c84a910c61f6c28c8a570f4e197c0ee855d02fd02ae2c685370aae148c05540a595da1af2050c6f3021d01fe03f8107014101fe2b9871500fd02862d685730dea0f5c03fc89300fe0aac039801a812f043c193407f915601fc04b80f1096222a204bc4af063a25ba03fc07f0db2175203fc09710ea01fc25788a280ff2214265847901420e342a683310d0201fc32b87150136295a050c88509960e4419884ab0ccd025e04b80f110c6228c25588a50a5a2e34340868b0b0a01d42628331081e0c3c26884f90d61025e257887481230b9c001408186d61a3a036c1eb076a2e5a032c5490801018611f81ab146e0402022c081012e024403284cd03220184059806d0546011420888ab0b2e0edc365871e80db0fa43738527099a30740d888c3082222ac2ac836f03a608bc07e406181022d2c04b8065063e024404084cd032211e4046802110de1b8c372831317061544340868b0cae028c2c2826f03be076c04d88c3183a0a8c022841100ea1a7c036824509aa0a240304097812202040328097014202944d9841906b62d2c63b8792814b026c04040a1812e02040488065013627aa04bc0910102019423c8891183a0aa415185a50461024629584cd0662025c0488191010202cc35b8681014601d420886170136229204bc09108720202048c08101221adc340867f01462c241b480a10822218c1b7807503c6026c43440918a56153433f8b09099a0cc4046808b91a61154329408180e60194266808d1912206c44f4065811a133404085510d021a2c32b8aa701461614045840f00e61064032809b0122222c513832f16962134010826f1706090463884d100d902461f48075086a153c1518337060a199425e819309a21b1c1344065811a1044032886300ea060c2278664811702041ad855081030204340808d079200845a580730b61020604683c9004211e41e280f1171a2d2c03ec4ab10f901b603a88d7086901960e5808d00ca154434085b107fa01ca032c3b70792008410c83a8808b305c1db872e807f049c041403b8a4e0fac3ba8a80806703bc32789c0805f00bc1b68c8b02d22c5a017cb4b003e18e2014c01113f500961e9809702c5007e00f801510ad007e012801f0f5d00962d282c109622ef42f88025005e1c54014402f879e281c2d285f101da03e2012c0150151008e11188c106521ee401288f0803f2d2c1e780150aae17c42ac856116fa308401180810a0e0db4289850f0cea0614305810a802b00545a5801f0b4a00ec021401f802a2d2c01740159696019400a81430c55005600a8033003e151c109804500a20f3c55f40158a4e01b42a38045003e0db4032803f0ca20054048814b026901b602283cf0be2007c2a3823f06da157c2ab850f0ab2158437c867503763084011824f049a189402883ae80cb01141e7801f0a8e0db454980650a1e014433a4065808a0db429381d3012200fc3884045808a0db403285610c5a06e2032c06d003e0db42938a2d047e011401f80650416069c03e824b162d01f611f84e90be5019611f86f900da007c328849906da149c0e9807d0e4a01940e28c4d0a8e085c10780c10b79019611f8065035901f62a380bf189a085a036c03f006612ca022c0ad008900fe3e4842d047e1834019c01f06da149c1e88bf500660b1415c82c1007e157c2878559028e129461080230b3608145b4403f80662fd41e8801f047e0db4328803f09121be40674033885a0f441b68bf5003e151c019855f0a1e15640a3807d056a01a403682b680fb151c1b6852701863084179859a806708fc2168a16805300a4460401f83e6007c03e83d107a60f3c1ac823f006601940458037164d01f61b68492803f007c2898a20803f144c11f843d047e007c5d68a9905060b2200fc59d0ace07cc00b80a5003e07d428b8513047e149c09b813301ee04c403e80c1022e045429c820d01a2) (ReplayFast.packedGroup 6 0x2ec40b86d7073902ee02a86d506820114151854f0da102e608283e8816710b404c879701fe0d02058c68100ca0fa204dc0b90a3a02c404d80bb11aa1f4c42f80b310d102ee28e88910fce230c059cb8d183a1a0c05940b1817202ec42f8891048e02c43d140bb8176235443089ff055a000c50584ab10d102ee44f82ad083606c205cc4cd016f1f4c46a87e681670a8c154858b00062d9400440b18d6e1a2c2c28c410fad02be0958ccf076501ee2ce807a80f30dac20b8078815b280405889c281430f5c08385ac805300a40b9409980521afa049c0290421023e014859e811300a41fa40858052298a03fc029164501ee014857080db00a428d40578bee0232008c00f002211da01bc3e90069009601280a8806b00944338855006a00dc1218b4b17822e7a01bc0370af600d201bc8bd10aa00dc02b8bc11771015e5a58034806f215412480250a9200d4001812d0452097401083cb024500d6012800300ae219c01a812d006d00d600985b70cf200d202bc013117a2154012886700061e0c5dc403b805205ba01ac69d0e8900960e58855000a22f435b8681154e00943ef866d00e900962ce8005039622f442a81eb059613aa004c03500120734012804a806b218c004803b0069013e04a807307720e2a01dc03b0012214402781b30235013e3d3800900fe22ac03a80570fb61464027405780ea0024258802f0006224c03984b680771e9c004807f115600ec02b80748077028400440258962002600488a91156004c38a80250af600ea004c00910c623544544009915201ec042806d00f6002423388a9000a22ac2958063133e2fb2004c089115201ec0e580650d02028c32b8005115614ac452809b112604ac00483f7110a026403a4089915201ec042c1cb00ca1a0432b8519086901ee45480050dfe228a02cc0e5000501461558002807b10c4195403b8fb601144514035895a228a018c15319a900a60288029027200ec1818031045a00f401480350a4a15b42918a41060e056c0d64031807a00a403d805901c200c203dc03b007a00a427e8503076e0bec0ae8059806a14942b6852302a212040d6808e807b00a406e80350ad614942b6852302260544180822b0682107a01dcb01005100c606d8a12805300a427e85270a060bec181803d076218dc04980ae805300a4291803b14fe00c453c808901be2a02018ca7f000600c41748a76806315ac292852700620b34169829116fe0cf2014c059060601ec53c802901cd01ee02c8303000629fc174816914ed016653f856b0aca057c540846306be016452d808914f20bb403d8003000212ac04240898f020bec53b82ef000501ee01a8a6d14fe0224229834705da0d9c0018635007a13fc2ee80b91475014601a856509d500f618180d90c6d00d601e80350a0a014427e807a80a300d401e8505015a00d410380b3018a00f42918051025e00ea028c4ab00a102ce01a80b3017a0082059c505007a00d4056c27f04f223fa01ac03d04fe0144255800309ce00f41fc8525017601bc28084fd0a46149c51d8a89060e072c44b83bf150200d450284a0806b00f429280bb00de28ec2ea803507462a142bb827914e500f605680bb0bbe148c11185250a4e01bc51d830701d200f40098263006a092453940ad89fa141429180ad0392071c66640ad817607b2028c52509fa148c28184b306060bec1d880510c6e035c5b9408f860e283a03dc07b04f2083a03dc0bb03d2297a00ac2470b5d000e00a887b0952000a00ac07b003a023c056807b0a62005400184ad042a21e411f859500ea131405b80b303d604ac3778186816f000c2568215043602ce0bd8b6c815b212c03a80ad00f61e8402b885c815b023c03d80030a4616640b9807510ea04343808b230bca0b84438408f800612b400a88790f4204a43ea4015802a01ee001831d1101005600a840f00061f5403d8bbf0ab20c343f580ad011d01ee3d0800310ba12b443c817b003a14c42ad8a59072e1c2435281790b52164200ec4d300e9005600184ad10f21e845ad86550812000c25688790c2e01d2001c87f000602dc23c801d07d1000e00a887900f621fc43c80070005005643f851d07d201943418015013e0e6200ac07310fe011423c80150fe610e4059401580e621fc00a83e8816703c443f880f11aa1fd200ec879003a04b401040818af6004a03dc047000501c61f4807305fd004e0038047002500de1df80708027004c11f8a9d0209004e28e801300e60194340839d008e12d2009c00700ca1a0400982570a7e10fc020823f153a19da009c3e30a3a110c36a831b0ad20e72003c0a9000b001401b8006800b001c1788007000a1bdc2ea40078b26073c00980070889004e09780070b26004c09580810a7e0b74218802f00e6116c0464013800e294c0958253047a01ec1c184c10cb6252c017801280f701ec2434081805e0482003c00707fa04ac5b08251047a164c20f842f0026031a035c1bf006e01ac02380a880d706fc2c78149095a12bc020802502aa21fc03a888f170e227445484c70101013642c81670f6100de0df816d0ba9009638a802383ca011c05484ad0dc200dc01182b90099008e29f836d008e128c2578037095a0d741728023004a2d2c14a4025872a0bda011c36d1916011c0f280a9004a14fc2ab836d0a4a128c0a284af06ba)) (q (ReplayFast.packedGroup 6 0x91c1ce869116da191435185e309ea15fc1f986468027004400480af00ae06fc5de8037001e091c081401180ea15640578057037e2ef40028037001e091c005839d0d2219145b686a30bc60c14008400b832202240058072802315fc27a8431012a08d2003c413000d003e03a84c9098e131401a806302920012006c001037d002e0178034800f00bc0214001801e000425684b5000d000600784ad047e2a740828000800f000403e808d000e003c25884ad0016163c2ab800d00fe1c5444b8a6b0006008444180331131003600784ad00221eac007858f000e12b40088897054a10b400684b100061f7c0108b530c22168c4f180c8802300440068007001e099c03e858f00261f6415283da802700340ee84f700e9004628f800d000e003c25880030016163c3d287950f5a0a9401083c7146a1e8c0088009082216cc01e85ae8023155c0078c2306de02cc07a82a300ea0c143918a190899001e00784b1000600441dc858f00fa12b42ab800700fe08fc39e800906d60df4039802b0d1e2222008c07d0119001e00784b1000601f400684ad06fa01cc046802b0a42001c5ee87de801f002c03e808b0002003c023800508ce00441be807301320004007801e80230044000800f008e00140058017099a004c01d4017801e000402380830016022c000804700fa0014008846707c2004c03940118002003c023807700c6000400780470016022c03e800508ce020c02a400f8e2a010c2c7855700fe01ac002800b01160b1c031400d801a015c0008257079a019c01f400d895a003411f8a9d001e029c000400f801a1c542ab858f00fe12c4001800f089208fc049800910c20dac005807d000221a442f8027009d003e2568866801b002c25684b10002095c100800d001e0904074806f03161ffc4338a270caa197c20485750f3e1f4c03a8183015a1fa408c8ac5033a07bc0ec820300ba06640558491002d003e0008201095a219c0008201095a1ffc2c786eb09a200340748a270caa102404387d2801b002c4344007805a12b43d5400182e2000429b858f0022025c00383a103361762003c0010a6e004400584b1095a155c024800f001a001a008c0010b1e03741ef40078022001a000c00b0b1e0004416816b0c5d0006011800b0116013400080290445008e031800b0b1e243c02d802500d612bc001858f004614fc334800b0116010c153804d01022b442458ac080b7002c045802500d6008c0a780f302ea12bc001858f0a7e19a403e808d009a02041b08ad2804b002c0458005177a132c02d8083015e009401680450bfa015a02dc0050996002c045846700fa0156046841907c1009603e858f0aae28840394017958e2aac0ca8aca8017163c00584d709d5002e25584d70b1e17441ae800b094612a45de8005004a01f403680d50006076412080a50d0a2d0c03b808316720aa4030400b8006009403e800b002e016c08480090952128c032807500d200141688361148900962c7855700fe035404d805509ae163c0128271101a17442b7409b89ae1ac204cc08307c1015626b858f09d6015406a86bd03920dca03ec0a1008200143048075000611e41f184830af60024268827d00fa1c2c031409581c61ab2030cb2500c10246255808a800b001445d404d800a0132029c00500a5022e00288c0810700141834081800a20ba03ec005083901de002869880e3001465a406d800a26a2034c0050e19019e00286e080cb00143954063800a223a030c0051249015e002886c808b001442c4043800a227201dc005104d00de00288c8806b00143f2402d800a1ec2014c23d004b10bc04c401f800a011c30140138be212ca003c1f700d9001600281bf002604bc0034013804a001401680650d16161445e8cbf005a219a003c007006e004c0028029007600b446a8866800f004c002802d003e023400385f100d2006421782990682027405482a300ca1a0431d8ba50089001e046801f000a018c05480650cfe2c240038681005a147401a8943016a247a01ac0650d0200b428e839d11aa18f2003c02d000d007e0098035012a0014009803500520194340823f0a3a010c004842300ee2d4400f8073073a015c034806716ee2a8c0f381a1062204940304057805a0f72021c0650d1215540168043077600bc022c92d11aa2742021ca09007700b445e402980ca19fc584802d0b3a07ac014809500120e1445e4035815e02a2009c01300e600d425a8090806b12d40384013805a004c01a807d0151004e28e80650d0602340098439001212d42fb401380ca1a04046867f1612001400985f100060f14016800510ce00b446988bc802700b428e8817073a001e20c8c0b0116247a002c00501020232002c0130e2a001401d80450ffe010c00380130be2019434585850a9209ac120883a808b004c021800704ae01943408683005a14742fb839d00121c141b7864101d6020a021c00700ca1a04016851d102e0e7420c88888077008c009402d805a00bc01d402d80760114044812d005a010a022c073008a027c6448013062901161f480650d02028c32b803b00ea10d4262846903c100ee03a803b001201140e58065098a1a0c28e8057025e011201dc03b008b02dc02280b10172028c32b809b00ea153c1518619060a113205bc0b7017302c432b84790a3a004c21680b90e36) (q (ReplayFast.packedGroup 5 0x1c005889f11860144233801b002a004c0108003000a18fc205811f061622440a78018800b00a40008005113d0056005800110b6003c4618009002e17e401281d909a2005200dc029000e0004005889f00a2002401187e6801700a400780090016006c3ec8899003e2d6a00dc00f0016002400380510046006c3f0402384b6007e2f58030801700a4003800f0036226400588bf047e007a005c0290016226200dc531003a00462dc80088017014400d400980020034014802700ea00ac003802f00a2153c32a840708d2003c0168009148e002c0114005962a0044002400b8026002a012c467070d005601984ea802700d400a40058026001200cc0191272171c1488038802f005c6538024806f00043d9400588060012004c009179100d610e800480671654002402f80122182016c00910d100ae004879e804f00244334025801221ba011c0091091005e0048247180d005600284b1000a1b4c025400f89520012004c009018a002e003804a801300840e68004800f12c4002c029000200540038073000a2e6c0078037008602341cf84fb0016011410c802300120dac219815700f20a8c0a080628013001c11e8008801700540468043000e02bc01a8001006e034c03a40098022004c03d40058002001c05780050dfe01ba002c007015e00b400b8073006a00940058005025202440044025800e02bc0174017800e00040208017147a023a00ac12f000d0026021800f170e0162003c057001200040038035006e2e6c0078073073a183c01540098086015c0128b9b0002003c01b8007006a091c0048063002a009c00f402b997200b2013c4270082001407d8cbf067a183c18280750146113200ac001002a00da004c001006e010420d8009086200aa012c057008600041518b9b001e00dc0038247006a009420d89bd005900960138063004a0d0402e8001000e00d401b8247005a31042c4819e805f0034041401f8826007c0394029969604440254009800e00d401b841b001e1a442f1804100520014214807500e2065c5f28237060a0022015c005001e0e6c20585bb09e211f2014c247025e015a012c00b0049009e0058004804b003c217801300c61e642148001000a147c20786910c8610b4021803706920232011c08d170a010a00fc011010900260718008802f001c04140038782000a004c1ff0011004e211800880231564004400b80021bfa003c01100ea014c0458007001e06fc5de839b081606fc002802f008612ac2d58002800f002c2ac8007001100460578057037e2ef40028037001e00440048013011a091c044805f00ea005c20a834500c606042738338802f) (ReplayFast.packedGroup 1 0x240018001001e1eb4298801d0b71000e01b80018002000c006800f116d00060068003000222f4298801d0006000400888bc800700a423c8001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19563 : (runProg 6 (evenMask 217) (s19563,get4 s19563 0) p19563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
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
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h64 h68 h78 h80 h84 h90 h93 h104 h107 h116 h117 h118 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u80 (R u71 (R u68 Z365 68) 71) 80)
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s19563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5242,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1370,Z6052,Z1370,Z1370⟩,Z2334,Z3579⟩,⟨⟨(R u71 Z332 71),(R (R Z5362 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u80 Z1651 80),(R Z6554 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2584 u52 52),Z3859⟩,⟨⟨(R u78 Z703 78),Z5488,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7814,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u121 Z2951 121),Z4488⟩,⟨⟨Z1023,(R Z5698 u117 117),Z1023,Z1023⟩,Z2141,Z3256,Z4861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5270,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6208,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R Z462 u14 14),(R (R Z5390 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1706,(R Z6656 u104 104),Z1706,Z1706⟩,Z2665,Z3881⟩,⟨⟨(R u71 Z749 71),Z5603,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1925,(R u62 (R u57 Z2971 57) 62),Z4632⟩,⟨⟨Z1103,Z5730,Z1103,Z1103⟩,(R u107 Z2216 107),Z3317,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5306,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,Z6386,Z1553,Z1553⟩,Z2437,Z3713⟩,⟨⟨(R u107 Z538 107),(R (R Z5410 u26 26) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1752,Z7489,Z1752,Z1752⟩,(R Z2743 u61 61),(R Z4168 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5637,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1976 u104 104) u118 118),(R u121 Z3057 121),Z4778⟩,⟨⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2257,Z3375,(R (R Z5153 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z5342 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1603 u93 93),Z6468,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u80 Z2490 80),Z3784⟩,⟨⟨(R u68 Z592 68),Z5452,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u107 Z1799 107),(R Z7593 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2869,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z5666,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2041,(R u126 Z3198 126),Z4800⟩,⟨⟨Z1203,Z5821,Z1203,Z1203⟩,Z2279,Z3441,(R (R Z5203 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5251,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1379,Z6076,Z1379,Z1379⟩,Z2345,Z3594⟩,⟨⟨(R u7 Z344 7),(R (R Z5367 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R Z6566 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2596,Z3863⟩,⟨⟨(R u7 Z720 7),Z5498,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1885,(R u121 Z2955 121),Z4536⟩,⟨⟨(R Z1070 u93 93),Z5707,(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2151,Z3260,Z4867⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5276,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1445 u84 84),Z6232,(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u126 (R u78 Z2390 78) 126),Z3665⟩,⟨⟨(R u78 Z479 78),(R (R Z5395 u26 26) u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1724,Z6708,Z1724,Z1724⟩,(R u120 (R u116 Z2697 116) 120),Z3886⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5609,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,Z1931,Z3018,(R Z4660 u117 117)⟩,⟨⟨(R Z1126 u118 118),Z5736,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u107 Z2233 107),Z3321,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z5314 u26 26) u90 90),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨Z1560,(R Z6409 u28 28),Z1560,Z1560⟩,Z2441,Z3739⟩,⟨⟨(R (R (R Z572 u4 4) u16 16) u28 28),(R (R Z5417 u26 26) u90 90),(R (R (R Z572 u4 4) u16 16) u28 28),(R (R (R Z572 u4 4) u16 16) u28 28)⟩,⟨Z1757,Z7506,Z1757,Z1757⟩,(R u62 Z2781 62),Z4212⟩,⟨⟨(R u65 Z854 65),Z5646,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1987 7),Z3071,(R (R Z4784 u26 26) u90 90)⟩,⟨⟨(R u71 Z1163 71),Z5772,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2261,Z3385,(R Z5173 u84 84)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z5347 u26 26) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6484,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2512 57),Z3792⟩,⟨⟨(R u78 Z632 78),Z5457,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1819,(R Z7646 u28 28),Z1819,Z1819⟩,(R u120 (R u116 Z2922 116) 120),Z4324⟩,⟨⟨Z938,Z5671,Z938,Z938⟩,Z2083,(R u126 Z3203 126),Z4831⟩,⟨⟨(R u120 Z1217 120),Z5842,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2287,Z3505,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5258,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1390,(R Z6130 u28 28),Z1390,Z1390⟩,(R u62 Z2351 62),Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5372 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1692 65),(R Z6584 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3873⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5590,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1899,(R u121 Z2959 121),Z4560⟩,⟨⟨Z1076,Z5712,Z1076,Z1076⟩,Z2171,(R u126 Z3293 126),Z4893⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5292,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u29 Z1464 29),Z6268,(R u29 Z1464 29),(R u29 Z1464 29)⟩,Z2401,Z3689⟩,⟨⟨Z493,(R (R (R Z5399 u26 26) u90 90) u117 117),Z493,Z493⟩,⟨Z1738,(R Z6993 u28 28),Z1738,Z1738⟩,(R u120 (R u116 Z2709 116) 120),Z4012⟩,⟨⟨(R u80 (R Z809 u72 72) 80),Z5615,(R u80 (R Z809 u72 72) 80),(R u80 (R Z809 u72 72) 80)⟩,Z1949,(R u57 Z3029 57),(R Z4720 u117 117)⟩,⟨⟨(R u7 Z1132 7),(R Z5743 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2239 107),Z3326,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5319 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1586,Z6424,Z1586,Z1586⟩,Z2451,Z3762⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z5437,(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1761,Z7570,Z1761,Z1761⟩,Z2825,(R Z4240 u117 117)⟩,⟨⟨Z868,Z5655,Z868,Z868⟩,(R u7 Z1995 7),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4789 u26 26) u90 90)⟩,⟨⟨(R u71 Z1171 71),Z5778,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2271 107),Z3415,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R (R Z5352 u26 26) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1634,Z6532,Z1634,Z1634⟩,(R u121 Z2542 121),Z3806⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5462,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z7735 u28 28),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u57 Z2939 57),Z4344⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5687,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2117 121),(R u126 (R Z3210 u118 118) 126),Z4838⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z5852,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2304,Z3528,Z5215⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5264 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1426,Z6184,Z1426,Z1426⟩,(R u62 Z2362 62),Z3633⟩,⟨⟨(R u65 Z431 65),(R (R Z5377 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1700 65),Z6628,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2643 116),Z3877⟩,⟨⟨(R u71 Z742 71),Z5598,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1921 u117 117),(R u121 Z2963 121),(R Z4576 u117 117)⟩,⟨⟨Z1088,Z5725,Z1088,Z1088⟩,Z2185,(R u126 Z3303 126),(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5299 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6356,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R u107 Z2432 107),Z3707⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1746,(R Z7217 u28 28),Z1746,Z1746⟩,Z2731,(R Z4124 u84 84)⟩,⟨⟨(R u1 Z823 1),Z5631,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1972 u104 104),(R u121 (R u107 Z3047 107) 121),Z4771⟩,⟨⟨(R u7 Z1141 7),Z5761,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2253,Z3339,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5325 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1598,Z6452,Z1598,Z1598⟩,(R Z2475 u64 64),Z3778⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z5444,(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1765,(R Z7589 u28 28),Z1765,Z1765⟩,(R u120 Z2857 120),(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5661,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),(R u126 (R u121 Z3156 121) 126),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨Z1182,Z5788,Z1182,Z1182⟩,(R u107 Z2275 107),Z3425,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5357 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u80 Z1640 80),(R Z6542 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2560,Z3837⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z5468,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u68 Z1853 68),(R (R Z7754 u28 28) u104 104),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2946 57),Z4444⟩,⟨⟨Z971,Z5692,Z971,Z971⟩,(R u121 (R u107 Z2125 107) 121),(R (R Z3232 u61 61) u64 64),(R Z4845 u117 117)⟩,⟨⟨Z1341,Z5906,Z1341,Z1341⟩,(R Z2318 u61 61),Z3550,Z5237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5243 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1372,Z6056,Z1372,Z1372⟩,Z2336,Z3589⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R Z5363 u26 26) u90 90),(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,⟨(R u80 Z1652 80),(R Z6556 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2585,Z3860⟩,⟨⟨Z705,Z5489,Z705,Z705⟩,(R u116 (R u68 Z1864 68) 116),(R u121 Z2952 121),Z4516⟩,⟨⟨(R u29 Z1032 29),Z5701,(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z2145,Z3257,Z4862⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5271,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6212,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u126 (R u78 Z2384 78) 126),Z3647⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z5391 u26 26) u90 90),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1712,Z6672,Z1712,Z1712⟩,(R u120 (R u116 Z2693 116) 120),Z3882⟩,⟨⟨(R u71 Z751 71),(R Z5604 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,(R u126 (R u121 Z2992 121) 126),(R Z4636 u117 117)⟩,⟨⟨Z1105,Z5731,Z1105,Z1105⟩,(R u107 Z2220 107),Z3318,(R (R (R Z5077 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R Z5308 u117 117),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u72 72) u84 84)⟩,⟨(R u29 Z1554 29),Z6400,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u107 Z2438 107),Z3733⟩,⟨⟨(R Z540 u67 67),(R (R Z5411 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1753,(R Z7491 u28 28),Z1753,Z1753⟩,(R Z2744 u61 61),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5639 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,(R u121 (R u107 Z3058 107) 121),Z4779⟩,⟨⟨(R u7 Z1149 7),Z5767,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2258,Z3380,(R Z5155 u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5344 u26 26) u90 90),Z270,Z270⟩,⟨Z1604,Z6472,Z1604,Z1604⟩,(R Z2501 u104 104),Z3786⟩,⟨⟨Z599,Z5453,Z599,Z599⟩,⟨(R u107 Z1805 107),(R Z7594 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R Z2877 u117 117),(R (R Z4309 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5667,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2052,(R u126 Z3199 126),Z4812⟩,⟨⟨(R Z1205 u56 56),Z5822,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2280,Z3443,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5254 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1386,Z6080,Z1386,Z1386⟩,Z2346,Z3613⟩,⟨⟨Z387,(R (R Z5368 u26 26) u90 90),Z387,Z387⟩,⟨(R u1 Z1668 1),(R Z6568 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u116 Z2602 116),Z3864⟩,⟨⟨(R u7 Z722 7),(R Z5499 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1893,(R u121 Z2956 121),(R Z4540 u117 117)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5709,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2157,Z3263,Z4883⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5285,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6244,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u126 Z2391 126),Z3672⟩,⟨⟨Z481,(R (R Z5396 u26 26) u90 90),Z481,Z481⟩,⟨Z1726,Z6952,Z1726,Z1726⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z3988 u26 26) u90 90)⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z5610,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,Z1934,(R u57 Z3019 57),Z4668⟩,⟨⟨(R Z1127 u118 118),(R Z5739 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u107 Z2236 107),Z3322,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R Z5315 u26 26) u90 90),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u72 72) u84 84)⟩,⟨(R u29 Z1566 29),(R Z6410 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2443,Z3756⟩,⟨⟨(R u80 Z573 80),Z5431,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1758,Z7515,Z1758,Z1758⟩,(R u62 Z2789 62),Z4216⟩,⟨⟨(R u65 Z856 65),(R Z5649 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1990 7),(R (R Z3092 u52 52) u64 64),(R (R Z4786 u26 26) u90 90)⟩,⟨⟨(R u71 Z1165 71),Z5773,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2262,Z3388,(R (R Z5174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6492,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u57 Z2518 57),Z3801⟩,⟨⟨(R Z651 u93 93),Z5458,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1820,(R Z7648 u28 28),Z1820,Z1820⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),Z4328⟩,⟨⟨Z940,Z5681,Z940,Z940⟩,(R u57 Z2089 57),(R u126 Z3205 126),Z4832⟩,⟨⟨(R u120 Z1223 120),Z5846,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2294,Z3509,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5260,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1391,Z6154,Z1391,Z1391⟩,(R u62 Z2354 62),Z3618⟩,⟨⟨(R u65 Z415 65),(R (R Z5374 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1694 65),Z6588,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2634 u52 52),Z3874⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5591,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1902,(R u121 Z2960 121),Z4564⟩,⟨⟨Z1077,(R Z5713 u117 117),Z1077,Z1077⟩,Z2173,(R u126 Z3294 126),Z4897⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5294 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z6272,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,Z2404,Z3691⟩,⟨⟨Z514,(R (R Z5401 u26 26) u90 90),Z514,Z514⟩,⟨Z1740,(R Z6995 u28 28),Z1740,Z1740⟩,(R u116 (R Z2716 u84 84) 116),Z4024⟩,⟨⟨Z811,Z5616,Z811,Z811⟩,Z1955,(R u57 Z3031 57),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z5746,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2240 107),Z3331,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5320 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1588,Z6428,Z1588,Z1588⟩,Z2454,Z3763⟩,⟨⟨(R u80 Z578 80),Z5438,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1762,(R Z7573 u104 104),Z1762,Z1762⟩,Z2836,Z4248⟩,⟨⟨Z877,Z5656,Z877,Z877⟩,(R u7 Z1996 7),(R u116 Z3117 116),(R (R Z4791 u26 26) u90 90)⟩,⟨⟨(R u71 Z1172 71),Z5782,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2272 107),Z3420,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5353 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u80 Z1635 80),(R Z6534 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨(R u78 Z684 78),Z5463,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u116 Z1847 116),(R Z7737 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2940 57),(R Z4356 u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5688,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2119 121),Z3211,Z4839⟩,⟨⟨(R u121 Z1276 121),Z5856,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3534,(R Z5218 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1427,Z6188,Z1427,Z1427⟩,(R u62 Z2365 62),Z3641⟩,⟨⟨Z436,(R (R (R Z5378 u26 26) u90 90) u117 117),Z436,Z436⟩,⟨(R u65 Z1701 65),Z6632,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2645 116),Z3878⟩,⟨⟨(R u71 Z745 71),Z5600,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1922 u117 117),(R u121 Z2964 121),Z4584⟩,⟨⟨(R Z1098 u30 30),Z5726,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2186,(R u126 (R u120 Z3304 120) 126),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5301,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),(R Z6362 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u107 Z2433 107),Z3708⟩,⟨⟨(R u107 Z523 107),(R (R Z5406 u26 26) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1749,(R Z7251 u28 28),Z1749,Z1749⟩,Z2735,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),Z5632,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1973 u104 104) u118 118),(R u121 Z3048 121),Z4772⟩,⟨⟨(R u7 Z1143 7),Z5762,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2254,Z3341,(R Z5147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5326 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1600 u93 93),(R Z6454 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R (R Z2477 u16 16) u64 64),Z3780⟩,⟨⟨(R u68 Z586 68),Z5446,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1787 u43 43),(R Z7590 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 Z2859 120),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5662,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2021 71),(R u62 Z3191 62),(R (R (R Z4795 u26 26) u90 90) u117 117)⟩,⟨⟨Z1184,Z5817,Z1184,Z1184⟩,(R u107 Z2276 107),Z3427,(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5358 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u80 Z1642 80),(R Z6548 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2579,Z3839⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z5471,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7772,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R (R u57 Z2948 57) u61 61),Z4464⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5693,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,(R u121 Z2128 121),(R (R Z3233 u61 61) u64 64),Z4847⟩,⟨⟨Z1358,Z5950,Z1358,Z1358⟩,(R Z2320 u61 61),Z3572,Z5239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5248,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1373,(R Z6062 u28 28),Z1373,Z1373⟩,Z2342,Z3591⟩,⟨⟨(R u7 Z337 7),(R (R Z5365 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1654,(R Z6558 u28 28),Z1654,Z1654⟩,(R Z2586 u52 52),Z3861⟩,⟨⟨(R u7 Z716 7),Z5492,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1871,(R u121 Z2953 121),Z4524⟩,⟨⟨(R u29 Z1038 29),(R Z5703 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,Z2147,Z3258,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5273 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1443 u90 90),(R Z6216 u104 104),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u126 Z2386 126),Z3656⟩,⟨⟨Z470,(R (R Z5392 u26 26) u90 90),Z470,Z470⟩,⟨Z1720,(R Z6688 u104 104),Z1720,Z1720⟩,(R u116 Z2694 116),Z3883⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5606,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,Z1929,(R u126 (R u121 Z2996 121) 126),Z4648⟩,⟨⟨Z1114,Z5732,Z1114,Z1114⟩,(R u107 Z2222 107),Z3319,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u72 72),(R Z5309 u117 117),(R (R u68 (R Z189 u67 67) 68) u72 72),(R (R u68 (R Z189 u67 67) 68) u72 72)⟩,⟨(R u29 Z1556 29),Z6404,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u107 Z2439 107),Z3735⟩,⟨⟨Z546,(R (R (R Z5413 u26 26) u90 90) u117 117),Z546,Z546⟩,⟨Z1755,(R Z7502 u28 28),Z1755,Z1755⟩,(R u62 Z2777 62),Z4196⟩,⟨⟨(R u65 Z851 65),Z5642,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),(R u121 Z3059 121),Z4782⟩,⟨⟨(R u71 Z1158 71),Z5768,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2259,Z3382,(R Z5156 u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5345 u26 26) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1605 u93 93),(R Z6476 u104 104),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2507,Z3787⟩,⟨⟨(R Z621 u14 14),Z5454,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1814 u67 67),(R Z7596 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4311 u26 26) u90 90)⟩,⟨⟨Z917,(R Z5668 u117 117),Z917,Z917⟩,(R Z2053 u56 56),(R u126 Z3200 126),Z4826⟩,⟨⟨Z1210,(R Z5839 u117 117),Z1210,Z1210⟩,Z2283,Z3501,(R (R Z5206 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5256,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,Z6100,Z1388,Z1388⟩,Z2347,Z3614⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1672 1),Z6576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2611 u118 118),Z3866⟩,⟨⟨(R u7 Z723 7),Z5502,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1894,(R u121 Z2957 121),Z4548⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5710,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2159,(R u126 Z3291 126),Z4887⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5287,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u29 Z1459 29),(R Z6256 u28 28),(R u29 Z1459 29),(R u29 Z1459 29)⟩,(R u126 (R u78 Z2393 78) 126),Z3675⟩,⟨⟨(R u78 Z484 78),(R (R Z5397 u26 26) u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1729,(R Z6961 u28 28),Z1729,Z1729⟩,(R u120 (R u116 Z2703 116) 120),Z3992⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5611,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,Z1937,(R u57 Z3020 57),Z4676⟩,⟨⟨(R Z1128 u118 118),Z5741,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u107 Z2237 107),Z3323,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5316 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1584,(R Z6412 u28 28),Z1584,Z1584⟩,(R u107 Z2444 107),Z3759⟩,⟨⟨(R u68 Z574 68),Z5432,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1759,(R Z7522 u28 28),Z1759,Z1759⟩,(R u62 Z2790 62),Z4224⟩,⟨⟨Z859,Z5652,Z859,Z859⟩,(R u7 Z1992 7),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4787 u26 26) u90 90)⟩,⟨⟨(R u71 Z1167 71),(R Z5775 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2269 107),Z3412,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5350 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6494 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u121 Z2535 121),Z3803⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z5459,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1823,Z7661,Z1823,Z1823⟩,(R u57 Z2933 57),Z4332⟩,⟨⟨Z943,(R Z5683 u117 117),Z943,Z943⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3206 126),(R Z4834 u117 117)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z5848 u117 117),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,Z2295,Z3512,Z5211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5261,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1392,Z6168,Z1392,Z1392⟩,(R u62 Z2356 62),Z3619⟩,⟨⟨(R u65 Z418 65),(R (R Z5375 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1695 65),Z6592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5596,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1919,(R u121 Z2961 121),Z4568⟩,⟨⟨Z1079,Z5715,Z1079,Z1079⟩,Z2177,(R u126 (R u120 Z3301 120) 126),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z6284,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R u107 Z2428 107),Z3694⟩,⟨⟨(R Z515 u43 43),(R (R Z5402 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1743,(R (R Z6996 u28 28) u104 104),Z1743,Z1743⟩,Z2722,(R Z4121 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5625,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1957,(R u57 Z3033 57),(R Z4755 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5748 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2241 107),Z3333,(R Z5117 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5321 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1589,(R Z6432 u104 104),Z1589,Z1589⟩,Z2455,Z3775⟩,⟨⟨(R u80 Z579 80),(R Z5439 u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1763,(R Z7578 u28 28),Z1763,Z1763⟩,Z2837,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨Z897,Z5657,Z897,Z897⟩,(R u71 Z2016 71),Z3120,(R (R Z4792 u26 26) u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z5784 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2273 107),Z3422,(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5355 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1637,(R Z6536 u28 28),Z1637,Z1637⟩,(R u121 Z2548 121),Z3830⟩,⟨⟨(R u78 Z686 78),Z5466,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1848 68),(R Z7742 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2941 57),Z4364⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5689 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 (R u107 Z2121 107) 121),Z3229,Z4842⟩,⟨⟨(R u121 Z1277 121),(R Z5858 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2313,Z3545,Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5267,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1430,(R Z6196 u28 28),Z1430,Z1430⟩,(R u126 Z2377 126),Z3642⟩,⟨⟨Z440,(R (R Z5380 u26 26) u90 90),Z440,Z440⟩,⟨(R u65 Z1703 65),(R Z6636 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2647 116),Z3879⟩,⟨⟨(R u71 Z746 71),Z5601,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1923 u117 117),(R u62 (R u57 Z2966 57) 62),Z4624⟩,⟨⟨(R Z1101 u30 30),Z5727,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2187,(R u126 (R u120 Z3305 120) 126),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6364 u28 28),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u107 Z2434 107),Z3710⟩,⟨⟨(R u107 Z529 107),(R (R Z5407 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1750,(R Z7322 u28 28),Z1750,Z1750⟩,(R Z2740 u61 61),(R Z4148 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5634 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1974 u104 104) u118 118),(R u121 Z3055 121),Z4774⟩,⟨⟨(R u7 Z1145 7),Z5763,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2255,Z3372,(R Z5151 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5340 u26 26) u90 90),Z247,Z247⟩,⟨(R Z1601 u93 93),(R Z6456 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R (R Z2480 u16 16) u64 64),Z3782⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z5447,(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R Z1791 u43 43),(R Z7591 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u120 Z2860 120),(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5664,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2022 71),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z4797 u26 26) u90 90)⟩,⟨⟨Z1193,Z5818,Z1193,Z1193⟩,(R u107 Z2277 107),Z3428,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u80 Z1646 80),(R (R Z6549 u28 28) u104 104),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2581 u52 52),Z3854⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z5483,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u116 Z1858 116),(R Z7803 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2949 121),Z4472⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z5694 u117 117),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z2136,(R (R Z3234 u61 61) u64 64),Z4848⟩,⟨⟨(R Z1363 u28 28),Z6036,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2323,Z3574,Z5240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5250,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1375,Z6068,Z1375,Z1375⟩,Z2344,Z3593⟩,⟨⟨(R u7 Z338 7),(R (R Z5366 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1663 1),(R Z6560 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2589 116),Z3862⟩,⟨⟨(R u7 Z719 7),Z5494,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1879,(R u121 Z2954 121),Z4528⟩,⟨⟨(R u29 Z1041 29),(R Z5704 u117 117),(R u29 Z1041 29),(R u29 Z1041 29)⟩,Z2149,Z3259,Z4866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5275,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6224,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u126 Z2388 126),Z3663⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1723,Z6700,Z1723,Z1723⟩,(R u116 Z2695 116),Z3884⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5607,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,Z1930,(R u126 (R u121 Z2997 121) 126),Z4652⟩,⟨⟨(R Z1124 u118 118),(R Z5734 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u107 Z2224 107),Z3320,(R (R (R Z5080 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),Z5312,(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84)⟩,⟨(R u29 Z1557 29),Z6408,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u107 Z2440 107),Z3737⟩,⟨⟨Z550,(R (R (R Z5414 u26 26) u90 90) u117 117),Z550,Z550⟩,⟨Z1756,Z7505,Z1756,Z1756⟩,(R u62 Z2780 62),Z4208⟩,⟨⟨(R u65 Z853 65),(R Z5643 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),(R u121 (R u107 Z3060 107) 121),Z4783⟩,⟨⟨(R u71 Z1161 71),(R Z5770 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2260,Z3384,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R (R Z5346 u26 26) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1606,Z6480,Z1606,Z1606⟩,(R u57 Z2509 57),Z3789⟩,⟨⟨(R u78 Z629 78),Z5456,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1818,(R Z7643 u28 28),Z1818,Z1818⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4312 u26 26) u90 90)⟩,⟨⟨Z926,Z5670,Z926,Z926⟩,(R Z2055 u56 56),(R u126 Z3202 126),Z4828⟩,⟨⟨(R u120 Z1212 120),Z5841,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2284,Z3503,(R (R Z5207 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1389,Z6114,Z1389,Z1389⟩,Z2348,Z3615⟩,⟨⟨(R u1 Z392 1),(R (R Z5371 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1689 65),Z6580,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2613,Z3868⟩,⟨⟨(R u7 Z725 7),Z5588,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1898,(R u121 Z2958 121),Z4552⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5711,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2162,(R u126 (R u120 Z3292 120) 126),Z4889⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5288 u117 117),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u29 Z1461 29),Z6260,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u126 (R u78 Z2394 78) 126),Z3677⟩,⟨⟨(R Z490 u90 90),(R (R Z5398 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1734,(R Z6992 u28 28),Z1734,Z1734⟩,(R u120 (R u116 Z2704 116) 120),Z4004⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z5613 u117 117),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,Z1945,(R u57 Z3022 57),(R Z4716 u117 117)⟩,⟨⟨Z1129,Z5742,Z1129,Z1129⟩,(R u107 Z2238 107),Z3324,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5317 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1585,Z6416,Z1585,Z1585⟩,(R u107 Z2446 107),Z3760⟩,⟨⟨Z575,Z5435,Z575,Z575⟩,⟨Z1760,(R Z7568 u28 28),Z1760,Z1760⟩,(R u62 Z2792 62),Z4236⟩,⟨⟨Z864,Z5653,Z864,Z864⟩,(R u7 Z1993 7),(R (R Z3094 u28 28) u64 64),(R (R Z4788 u26 26) u90 90)⟩,⟨⟨(R u71 Z1169 71),Z5777,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2270 107),Z3413,(R Z5177 u84 84)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5351 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6500,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z2541 121),Z3805⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R Z5460 u117 117),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1829,(R Z7688 u28 28),Z1829,Z1829⟩,(R u57 Z2937 57),Z4340⟩,⟨⟨Z958,Z5685,Z958,Z958⟩,(R u121 Z2115 121),(R u126 Z3209 126),Z4837⟩,⟨⟨Z1235,(R Z5849 u117 117),Z1235,Z1235⟩,Z2297,Z3515,Z5214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5262,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1393,Z6172,Z1393,Z1393⟩,(R u62 Z2360 62),Z3620⟩,⟨⟨(R u65 Z424 65),(R (R Z5376 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z6600,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2642 116),Z3876⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5597,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R Z1920 u117 117),(R u121 Z2962 121),Z4572⟩,⟨⟨Z1082,Z5716,Z1082,Z1082⟩,Z2183,(R u126 Z3302 126),(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5297,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z6292,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,Z2430,Z3696⟩,⟨⟨(R Z517 u43 43),(R (R Z5403 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1744,(R Z7097 u28 28),Z1744,Z1744⟩,Z2723,(R Z4123 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5626,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1971 u104 104) u118 118),(R u121 Z3045 121),(R (R Z4768 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z5749 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2242,Z3337,(R Z5120 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1597,Z6448,Z1597,Z1597⟩,Z2459,Z3776⟩,⟨⟨(R u68 Z580 68),Z5443,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1764,(R Z7588 u28 28),Z1764,Z1764⟩,(R u120 Z2856 120),(R (R Z4272 u26 26) u90 90)⟩,⟨⟨Z909,(R Z5659 u117 117),Z909,Z909⟩,(R u71 Z2018 71),(R u126 (R u121 Z3151 121) 126),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨(R u71 Z1175 71),(R Z5785 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2274 107),Z3424,(R (R Z5197 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5356 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u80 Z1638 80),(R Z6538 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2556 u117 117),Z3833⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5467,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u116 Z1852 116),(R (R Z7743 u28 28) u104 104),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2945 57),Z4432⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5691,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u121 (R u107 Z2123 107) 121),Z3231,Z4843⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z5859 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2316 u61 61),Z3546,Z5236⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5269,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1439,Z6200,Z1439,Z1439⟩,(R u126 Z2380 126),Z3644⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5381 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u65 Z1704 65),Z6652,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658,Z3880⟩,⟨⟨(R u71 Z748 71),Z5602,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,(R u62 (R u57 Z2970 57) 62),Z4628⟩,⟨⟨(R Z1102 u30 30),(R Z5728 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2188,(R u126 Z3306 126),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5305,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6368,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2435,Z3712⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1751,(R Z7358 u28 28),Z1751,Z1751⟩,(R Z2741 u61 61),(R Z4160 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5636,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1975 u118 118),(R u121 (R u107 Z3056 107) 121),Z4777⟩,⟨⟨(R u7 Z1146 7),(R Z5764 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2256,Z3373,(R Z5152 u84 84)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5341 u26 26) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1602 u93 93),Z6460,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u80 Z2487 80),Z3783⟩,⟨⟨(R u80 (R u68 Z590 68) 80),Z5448,(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u107 Z1796 107),(R (R Z7592 u28 28) u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2868,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5665,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2023 71),(R u126 Z3195 126),(R (R Z4798 u26 26) u90 90)⟩,⟨⟨Z1196,(R Z5819 u117 117),Z1196,Z1196⟩,(R u107 Z2278 107),Z3434,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5361 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u80 Z1649 80),(R (R Z6550 u28 28) u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2582 u52 52),Z3858⟩,⟨⟨(R u78 Z695 78),Z5487,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1859 68),Z7812,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2950 121),Z4476⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5696,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,Z2140,(R (R Z3235 u61 61) u64 64),Z4849⟩,⟨⟨(R Z1364 u28 28),Z6048,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2332,Z3575,Z5241⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19563 ok19563)
