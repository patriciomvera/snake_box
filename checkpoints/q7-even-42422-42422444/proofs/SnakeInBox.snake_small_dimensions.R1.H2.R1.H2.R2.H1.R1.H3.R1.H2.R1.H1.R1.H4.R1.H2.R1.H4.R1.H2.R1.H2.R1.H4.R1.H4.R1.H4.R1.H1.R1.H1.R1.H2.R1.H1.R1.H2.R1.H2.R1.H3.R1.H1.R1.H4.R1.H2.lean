import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s40454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 882809992917844030) (lf 57349)) (node (lf 2885984291) (lf 1026906483658555416) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 1026943867054456890) (lf 15369674949) (lf 15369674949)) (node (lf 123710025179345) (lf 7305577262904345001996) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112710479093893) (lf 3490145) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350181) (lf 1117019159478976536) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 8412724220483030745172) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030076801099) (lf 8191264172823892541452) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46731190542357) (lf 126450682494987) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 1035913683316555804) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 1130507970007253012) (lf 1794259) (lf 1794259)) (node (lf 974903) (lf 7969903249436533407766) (lf 974903) (lf 974903))) (node (node (lf 85837127663781805736230924) (lf 136347495383051) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341791) (lf 1035927976698921014) (lf 4228341791) (lf 4228341791)) (node (lf 12765561280206010400794) (lf 1130500274902138922) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195149) (lf 127555698196516) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7969885257028256448574) (lf 1204363)) (node (lf 6778363941) (lf 864791188308672536) (lf 6778363941) (lf 6778363941)) (node (lf 1695943) (lf 9150503900445091135552) (lf 1695943) (lf 1695943)) (node (lf 7181459491) (lf 6493947545257412608012) (lf 7181459491) (lf 7181459491))) (node (node (lf 81605370723245044590002182) (lf 3441003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 7822239228152575868956) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 9150612001129799385178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 828753600833699860) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238247673875) (lf 85769020735495) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 981879282807029804) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217476) (lf 1130491477735243802) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303956185273) (lf 7674611231267590848538) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375612447) (lf 981896878281670732) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047702560) (lf 9150503894947532996662) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321749) (lf 1130517867491098672) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3375437) (lf 1071984267951456326) (lf 1613957)) (node (lf 127005875298467) (lf 7114014744) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638143173) (lf 8486529200181396406336) (lf 15638143173) (lf 15638143173)) (node (lf 130307497435301) (lf 828753600296828940) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 7822284264148849655836) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 137999447662624) (lf 14966989007) (lf 14966989007)) (node (lf 24696963120) (lf 7969930269934786052116) (lf 24696963120) (lf 24696963120))) (node (node (lf 1261056275853262868) (lf 94565113888775) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653869361651826838) (lf 8265060173910305767468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 1130496975696117792) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2105565) (lf 8191120068630932701216) (lf 2105565) (lf 2105565))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8486529194683838267446) (lf 4765294659) (lf 4765294659)) (node (lf 8265136760400524181660) (lf 1130525565012131902) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473693) (lf 7010555475006696325162) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155211) (lf 3227993) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 1026937269984591896) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 9150566957436944203852) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 7010555458514021908492) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 401453) (lf 8412670146501176623132) (lf 401453) (lf 401453)) (node (lf 6510223377) (lf 792710508083281932) (lf 6510223377) (lf 6510223377)) (node (lf 2023635) (lf 7010555464011580047382) (lf 2023635) (lf 2023635))) (node (node (lf 8043492070650799079562) (lf 1116992771199516683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11584834534455803985946) (lf 8412724198492798189612) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1843417) (lf 1130511269615927332) (lf 1843417) (lf 1843417)) (node (lf 3195139) (lf 1044943975939096608) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972919787536) (lf 125353654567012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505150531) (lf 1008918473160097850) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 138004280246352) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155655) (lf 3195197) (lf 127556101013566) (lf 155655)) (node (lf 11208532131) (lf 819749693805658136) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1035953265466703930) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 8191020978444014092300) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7526974222789667537028) (lf 3391845) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316686594672508940) (lf 7084324429206577840156) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 12249052440094493409292) (lf 8486529211176512684116) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1630363545429098538) (lf 8781623033578455236620) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10182981044251920580612) (lf 136347495104523) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416606357) (lf 7084369473998944649260) (lf 12416606357) (lf 12416606357)) (node (lf 14698569875) (lf 1130491477466808342) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 1071984264730230806) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230797) (lf 954868679756480523) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691372719) (lf 7822284278442500816950) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 1130512369530224682) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7969849213937586257956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1044949475510583358) (lf 1597587)) (node (lf 15369281699) (lf 1008906378532012056) (lf 15369281699) (lf 15369281699)) (node (lf 14564253893) (lf 8486457142587358347328) (lf 14564253893) (lf 14564253893)) (node (lf 15504007363) (lf 7674539165976971395084) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 819740901202378780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 909359) (lf 1044931880505704468) (lf 909359) (lf 909359))) (node (node (lf 10256632912558071889926) (lf 819749693805658123) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107859607) (lf 94565114003500) (lf 101717107859607) (lf 101717107859607)) (node (lf 990910679573102740) (lf 1130500273828397082) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153058410315186360) (lf 8781415875692177211418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112407) (lf 112157300195339) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 8486457137089800208438) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820701) (lf 104465953628222) (lf 6241820701) (lf 6241820701)) (node (lf 3326231) (lf 127555698212902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 8781623070961850581072) (lf 11074183301)) (node (lf 126456052375714) (lf 981890277923356696) (lf 126456052375714) (lf 126456052375714)) (node (lf 1777873) (lf 9150620994035402981440) (lf 1777873) (lf 1777873)) (node (lf 1062975421309026468) (lf 7969741114352389636108) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 138001460928574) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 1071984264596013076) (lf 958563) (lf 958563))) (node (node (lf 50029859676187) (lf 1116987274916986924) (lf 50029859676187) (lf 50029859676187)) (node (lf 136902151184567) (lf 9150503889449974857772) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 855771897982861344) (lf 1777753) (lf 1777753)) (node (lf 7986733119) (lf 7305703374689027883040) (lf 7986733119) (lf 7986733119))) (node (node (lf 53328528793625) (lf 119853881704459) (lf 53328528793625) (lf 53328528793625)) (node (lf 5570617411) (lf 9150620988537844842550) (lf 5570617411) (lf 5570617411)) (node (lf 6510338127) (lf 1130514570298343492) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 1071957877793341482) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1008926169741606936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 9150593979034708475980) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 135805189808295) (lf 909828289194442764) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 8265123215508996046876) (lf 4362477585) (lf 4362477585)) (node (lf 15101206733) (lf 1130512367516958732) (lf 15101206733) (lf 15101206733)) (node (lf 2056371) (lf 1044931880639922198) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 112155286781963) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 8486529189186280128556) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 1130496976098770982) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 1044953871543894048) (lf 3260675) (lf 3260675))) (node (node (lf 123708011454623) (lf 1117019159478976523) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021381) (lf 1117004865827602490) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332690018385) (lf 1130534363252768862) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 7305766433879904206896) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 1071965575314260038) (lf 286739)) (node (lf 11476983971) (lf 954857684640038936) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1117019159478976570) (lf 1630279) (lf 1630279)) (node (lf 9445746396616225063072) (lf 7010438364923710062604) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 139275) (lf 3539301) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 8264916049926136627228) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 9150621005030519259220) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 7010456383720266088468) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670547) (lf 85765799510027) (lf 117108525670547) (lf 117108525670547)) (node (lf 12349489300) (lf 8264961094718503436332) (lf 12349489300) (lf 12349489300)) (node (lf 48933972254741) (lf 138001058545686) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 1008911876090232843) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565935550622) (lf 8486367065097252634678) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956933029609626) (lf 1130534359763107882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 1071984265669754916) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1071984267414585406) (lf 1409392645)) (node (lf 15369281669) (lf 1116992771199516696) (lf 15369281669) (lf 15369281669)) (node (lf 15638077639) (lf 8412697187890150195264) (lf 15638077639) (lf 15638077639)) (node (lf 1603345245797105732) (lf 6493974566855176880140) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 954848888547131420) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 7674701299961603538964) (lf 16040902862) (lf 16040902862))) (node (node (lf 12282159251) (lf 864785695783780396) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 8043645201829859950636) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005383) (lf 1130514567479771162) (lf 14967005383) (lf 14967005383)) (node (lf 2056411) (lf 7969903251635556663322) (lf 2056411) (lf 2056411))) (node (node (lf 10805829783) (lf 1117004867103031372) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 8412697182392592056374) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853197) (lf 138003608961118) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 7674701309857208188966) (lf 3162395) (lf 3162395)))) (node (node (node (lf 319495) (lf 3342673) (lf 1071984269562069086) (lf 319495)) (node (lf 162730942447652) (lf 105560230330392) (lf 162730942447652) (lf 162730942447652)) (node (lf 1663051) (lf 8412670172889455689804) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219142) (lf 7010528436916257636364) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1450129) (lf 3375485) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 8043699236229295472668) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1130484879725854732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 1044919786011836438) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 864791188308672523) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 8486457131592242069548) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769369) (lf 936836691275677728) (lf 66526963769369) (lf 66526963769369)) (node (lf 210014640521278) (lf 972878685319921696) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 53328528777233) (lf 1117012563684425818) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 981890277923356730) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 1130525565549002822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559)))) (node (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94569476931722) (lf 1026943867054456856) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 1035940071595622476) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076843046387410583718) (lf 7969849200743446724620) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 94567328481304) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 9150566931048665137180) (lf 105564995961004) (lf 105564995961004)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 1126035161941164210) (lf 7674701301061115166742) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888187405) (lf 123151745236999) (lf 18143888187405) (lf 18143888187405)) (node (lf 11658630518499585654812) (lf 9150620983040286703660) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 52233044189259) (lf 1130512369261789222) (lf 52233044189259) (lf 52233044189259)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 774704900767711256) (lf 123708011454609) (lf 123708011454609)) (node (lf 13758931139) (lf 1035944469373550650) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800609) (lf 5903624713299868942348) (lf 53332555800609) (lf 53332555800609)) (node (lf 3522861) (lf 1044939578966261808) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 130857454469230) (lf 1138821)) (node (lf 15235113123) (lf 1035922479140667416) (lf 15235113123) (lf 15235113123)) (node (lf 1468229558850871302) (lf 8265060184905422045248) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 6778806339) (lf 1044917586317459468) (lf 6778806339) (lf 6778806339))) (node (node (lf 385035) (lf 3457383) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 9150359765465805717532) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1008926170412744794) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 14295474325) (lf 954848888546885643) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 1130517865746268182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 206716307144792) (lf 6494019610548032061466) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1302559) (lf 105560230330379) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8043699250522946633782) (lf 1581121) (lf 1581121)) (node (lf 6510321755) (lf 1130507971886301232) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 1044931881713664038) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 8781560015069509140550) (lf 4630814725)) (node (lf 3691372583) (lf 119852807700504) (lf 3691372583) (lf 3691372583)) (node (lf 1908935) (lf 8412724209487914467392) (lf 1908935) (lf 1908935)) (node (lf 128108474425509) (lf 1044923083875680268) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 1035913683047759900) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1117018059967381604) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 7674737328758622568468) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48929945346069) (lf 981879286095626284) (lf 48929945346069) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 864785693569187884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966907031) (lf 138004279803930) (lf 14966907031) (lf 14966907031)) (node (lf 2105595) (lf 828753601639006240) (lf 2105595) (lf 2105595))) (node (node (lf 12819095707) (lf 116555346771979) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119008) (lf 8412724203990356328502) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101304989) (lf 1130512370872401982) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 7969930279830390702118) (lf 3293467) (lf 3293467)))) (node (node (node (lf 106507) (lf 3473749) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1008918473160097816) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 8265123241897275113548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726957799) (lf 8191120057635816423436) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 918820093004709916) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 1130491476795719692) (lf 6510223439) (lf 6510223439)) (node (lf 679987) (lf 7674584207470803320854) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 981884783653765174) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576115739) (lf 8412697176895033917484) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449987481624) (lf 1130534359092019232) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17248821441) (lf 7969849211738563002400) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293657) (lf 123152416636939) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 105560230330426) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 1130525565817438282) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 1044953872214982698) (lf 3326247) (lf 3326247)))) (node (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350187) (lf 1035953265466703896) (lf 33538393350187) (lf 33538393350187)) (node (lf 42336231399437) (lf 8412697198885266473044) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 7674737324360576057356) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 9328607256) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1130493676355878932) (lf 1745107) (lf 1745107)) (node (lf 991351) (lf 7674728322658879438870) (lf 991351) (lf 991351))) (node (node (lf 85837127537679366701088780) (lf 7114014727) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4362592311) (lf 954863182198292534) (lf 4362592311) (lf 4362592311)) (node (lf 50033349713947) (lf 1130525563401519142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 918820090991050776) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182403) (lf 1026940568519524410) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517664) (lf 6493920523659648335884) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 7969930285327948841008) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 891817192172601406) (lf 90117)) (node (lf 2886000675) (lf 1035913683047514136) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1035951066443415610) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179297) (lf 7453151215494289850380) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 136347495776280) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458500) (lf 8486511196778003169364) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 61030076604459) (lf 8781559983183671934988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46730922074117) (lf 7113736199) (lf 46730922074117) (lf 46730922074117)) (node (lf 12282388643) (lf 9150620974244193681436) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 1130525562193559572) (lf 1728707) (lf 1728707)) (node (lf 7986798647) (lf 1044946174291296278) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 136348770959418) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228309039) (lf 100062672142390) (lf 4228309039) (lf 4228309039)) (node (lf 122610379350171) (lf 138001058709546) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 7231979450987862016036) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1044943977952362558) (lf 1335435)) (node (lf 6778298373) (lf 918834384642424856) (lf 6778298373) (lf 6778298373)) (node (lf 15503843527) (lf 8043735284817523802176) (lf 15503843527) (lf 15503843527)) (node (lf 15504023779) (lf 828747003226963980) (lf 15504023779) (lf 15504023779))) (node (node (lf 1187979) (lf 3457387) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 8043600157037493141532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 1035947768177016922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909415) (lf 7010510426915794632724) (lf 909415) (lf 909415))) (node (node (lf 30238650343447) (lf 85769020735499) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 1008900880973905964) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573217428) (lf 1130493676758532122) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303956054201) (lf 7969759136447480545306) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080595991) (lf 1008918476045942860) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8043735279319965663286) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321741) (lf 1130522265537675312) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 1044953874362466378) (lf 10000375941)) (node (lf 127005875364007) (lf 136347495383064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777861) (lf 1026926275271098432) (lf 1777861) (lf 1777861)) (node (lf 1062977070778040516) (lf 7010510422517748121612) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5436088337) (lf 3424633) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8043645193033766928412) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 137999716098084) (lf 16040730831) (lf 16040730831)) (node (lf 202317522141232) (lf 1044949472692011028) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1261056276323049494) (lf 94565113888779) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 9076653868811560468630) (lf 8412634126500250615852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 792721503199559712) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1941725) (lf 828759099197227040) (lf 1941725) (lf 1941725))) (node (node (lf 1318945) (lf 1008926172627337306) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1026920777712959542) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 138004280098878) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 1044931881982099498) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1269899) (lf 3277145) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 1035944469373550616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7453277316283856453644) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5570224147) (lf 3408255) (lf 5570224147) (lf 5570224147)) (node (lf 4362477613) (lf 8486457122796149047324) (lf 4362477613) (lf 4362477613)) (node (lf 12396644407632502292496) (lf 1130500272888872972) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 7231916392896497319958) (lf 2023603) (lf 2023603))) (node (node (lf 981871590655615114) (lf 105557411708939) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 11584825526706189451290) (lf 8486511174787770613804) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711950553) (lf 1130514568150859812) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 7969903254934091546656) (lf 3219847) (lf 3219847))) (node (node (lf 87046201075363972785569808) (lf 1117018059967332363) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 55531042021443) (lf 1026932871938015290) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051161) (lf 1130534362313244752) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244331) (lf 127555698294832) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 155659) (lf 3309885) (lf 1071961177267748926) (lf 155659)) (node (lf 11476967587) (lf 94561892663320) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 125351439925306) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191840) (lf 1044916486805815308) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046280383705464964) (lf 3424613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068316684945203691532) (lf 7527046286976412385308) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912724082885) (lf 1026937270387376212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545428901930) (lf 1071984264059142156) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182981046450943836164) (lf 136348770959384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 7527091331768779194412) (lf 12013838485) (lf 12013838485)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 6272613645666841002010) (lf 2023655) (lf 2023655))) (node (node (lf 88521223348365) (lf 954868683447631936) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372703) (lf 8043645207327418089526) (lf 106115691372703) (lf 106115691372703)) (node (lf 120410684874907) (lf 1130514568553513002) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 1044939578160955428) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8191327250706466537534) (lf 1597603)) (node (lf 11611185285) (lf 1026920777309929496) (lf 11611185285) (lf 11611185285)) (node (lf 15637995717) (lf 954868681233039424) (lf 15637995717) (lf 15637995717)) (node (lf 15504007331) (lf 7969687071156861091852) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3375473) (lf 1302667) (lf 1302667)) (node (lf 1062946280693858444) (lf 9150404801462079504412) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 1026943867457142880) (lf 5436465223) (lf 5436465223)) (node (lf 7449960551) (lf 855785094202769428) (lf 7449960551) (lf 7449960551))) (node (node (lf 10256632915856673923078) (lf 94561892663303) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802102669479) (lf 1116987273641410604) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967054535) (lf 138001058578458) (lf 14967054535) (lf 14967054535)) (node (lf 1153058410315055288) (lf 828759098794573850) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375596055) (lf 112159515033676) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 954863183674900534) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241755165) (lf 138001461477438) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1071957877524906022) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1071984268622544976) (lf 13221666949)) (node (lf 126456052433063) (lf 1008911876090232856) (lf 126456052433063) (lf 126456052433063)) (node (lf 1908945) (lf 1116998268758081600) (lf 1908945) (lf 1908945)) (node (lf 1062977070777794724) (lf 1044926382410612748) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 864776897476165660) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 138002266234954) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 5903651740395191353366) (lf 958547) (lf 958547))) (node (node (lf 50029725442067) (lf 100059450884103) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711688377) (lf 8043735273822407524396) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769429) (lf 1130507970812559392) (lf 66526963769429) (lf 66526963769429)) (node (lf 7449862207) (lf 7674638256163890004000) (lf 7449862207) (lf 7449862207))) (node (node (lf 35736342732825) (lf 119856096428122) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 1116992771199942710) (lf 13356277955) (lf 13356277955)) (node (lf 6510338079) (lf 1130534361507938372) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 7453340383171314171946) (lf 3244321) (lf 3244321)))) (node (node (node (lf 24740152582149) (lf 3440987) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218878664867) (lf 1026940568519524376) (lf 96218878664867) (lf 96218878664867)) (node (lf 981896882577490058) (lf 8486529206778466173004) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9076870068535266394310) (lf 972878683977744396) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 8412697168098940895260) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027432081) (lf 1130514566540247052) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 127555698081814) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 112159514787898) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575917) (lf 1026915280154820652) (lf 4362575917) (lf 4362575917)) (node (lf 16711885013) (lf 1130500274633703462) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 8781623044573571514400) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 1117019160754192486) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868503918561476612) (lf 981901273039798330) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018337) (lf 138004683096174) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 7453340386469849055280) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 1071967774337515594) (lf 548883)) (node (lf 12013854883) (lf 981879282806915096) (lf 12013854883) (lf 12013854883)) (node (lf 1468216364241534982) (lf 136347495776314) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1859683) (lf 7231799293808627335180) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 8412490002516081475612) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849485) (lf 1117009263874359380) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 7674539170375017906196) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408787) (lf 864776894657298439) (lf 14295408787) (lf 14295408787)) (node (lf 11946721428) (lf 8412535047308448284716) (lf 11946721428) (lf 11946721428)) (node (lf 51132995510293) (lf 1130507970141470742) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693419988264583256) (lf 1044923084815204378) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489084556) (lf 1026926274868150279) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105565935485086) (lf 864791191127326774) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224362949183415074970) (lf 101166881873968) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 7969903274725300846660) (lf 2483134469)) (node (lf 1026915284114751620) (lf 105557411708952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712327) (lf 8486484164185122619456) (lf 1712327) (lf 1712327)) (node (lf 1603345245797105700) (lf 7010483400919983849484) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 981870486714007580) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1117015860944126048) (lf 6375989323) (lf 6375989323)) (node (lf 16040902830) (lf 7969849205141493235732) (lf 16040902830) (lf 16040902830))) (node (node (lf 12282224791) (lf 954857684640038923) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 8265006130714777223212) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005335) (lf 1130517866014703642) (lf 14967005335) (lf 14967005335)) (node (lf 958557) (lf 1044953871141240858) (lf 958557) (lf 958557))) (node (node (lf 12819112095) (lf 1008922871206674439) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 8486484158687564480566) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853149) (lf 16846225592) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 7969849215037097885734) (lf 3195163) (lf 3195163)))) (node (node (node (lf 581639) (lf 3375445) (lf 581639) (lf 581639)) (node (lf 19864535076) (lf 1116998268757737496) (lf 19864535076) (lf 19864535076)) (node (lf 58829979623499) (lf 8486457149184428113996) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400242012121219110) (lf 7231889365801174908940) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 8265060165114212745244) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1130485979237498892) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7010483406417541988374) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 864791193341919286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064487979) (lf 954857686116761644) (lf 33539064487979) (lf 33539064487979)) (node (lf 1549291054346960920) (lf 1130517866417356832) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 210014103650366) (lf 127555698163744) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 53330676293661) (lf 1026943867054456839) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1008911876090232890) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 138004280164422) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 1044943976610185258) (lf 3227943) (lf 3227943)))) (node (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95668988559498) (lf 1035951066443415576) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132727140427) (lf 9150621000632472748108) (lf 51132727140427) (lf 51132727140427)) (node (lf 9076870068535266164902) (lf 1044939576550342668) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 100059182202891) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 8412724189696705167388) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 1130485979774369812) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 7969849206241004863510) (lf 991349) (lf 991349))) (node (node (lf 33537050976269) (lf 125351036928007) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 1116987273641803820) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 1130514568285077542) (lf 51133398212635) (lf 51133398212635)) (node (lf 3416479) (lf 7010528450110397169700) (lf 3416479) (lf 3416479))) (node (node (lf 864779649745649808) (lf 819740897712504856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14295802051) (lf 116555346772026) (lf 14295802051) (lf 14295802051)) (node (lf 53332555735073) (lf 6051198665889813790732) (lf 53332555735073) (lf 53332555735073)) (node (lf 3359031) (lf 8781505959779352690736) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 7674728344649111994430) (lf 1204357)) (node (lf 8338730055520019054755) (lf 94565113888792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 8412634137495366893632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778806307) (lf 6051225687487578062860) (lf 6778806307) (lf 6778806307))) (node (node (lf 647179) (lf 3539303) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 819740897981153308) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 9150593986731289870426) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960551) (lf 7969714097152671875092) (lf 7449960551) (lf 7449960551))) (node (node (lf 14295408773) (lf 981870486713761803) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 864785690750566444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726246480931749908) (lf 1130525562327777302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956299961) (lf 828755800259641370) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214846491) (lf 105562445267008) (lf 2214846491) (lf 2214846491)) (node (lf 35738356260913) (lf 8265060179407863906358) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241869909) (lf 1130511270421233712) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 855785095410728998) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3244363) (lf 7969930297422576746566) (lf 1155205)) (node (lf 6912663591) (lf 123151745237016) (lf 6912663591) (lf 6912663591)) (node (lf 14564335813) (lf 8486511185782886891584) (lf 14564335813) (lf 14564335813)) (node (lf 125909316706469) (lf 7010501415318493364236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731789) (lf 3473779) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 85769020981276) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1117019159479009382) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 1044943975133790228) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48930482233367) (lf 1008900880973791243) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653869361651925158) (lf 9150449846254446313516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577519767) (lf 1130534358689366042) (lf 16577519767) (lf 16577519767)) (node (lf 2056429) (lf 7674593220167616217120) (lf 2056429) (lf 2056429))) (node (node (lf 14966579355) (lf 116557561544788) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 8486511180285328752694) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832804045) (lf 1130514569895690302) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 1044949473899970598) (lf 3375389) (lf 3375389)))) (node (node (node (lf 221195) (lf 3490133) (lf 221195) (lf 221195)) (node (lf 58827026571307) (lf 1026932871938015256) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 8412697194487219961932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407277777095) (lf 1044928581433901068) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 9150503880653881835548) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223437) (lf 1130493675819008012) (lf 6510223437) (lf 6510223437)) (node (lf 13651122103079349665842) (lf 828753600967917590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120407194837147) (lf 1008906378532012043) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 8486484153190006341676) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 1130496975964553252) (lf 15101272277) (lf 15101272277)) (node (lf 141303889002688) (lf 8191210140623480274976) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 87045020344130017658339344) (lf 1117015860944044043) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235375299) (lf 1116998268757737530) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 1130534361910591562) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1071984266072408106) (lf 3408169) (lf 3408169)))) (node (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 125351439925272) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 8486484175180238897236) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712016103) (lf 7969885229540465754124) (lf 16712016103) (lf 16712016103))) (node (node (lf 7748434236364146507923) (lf 105557411430407) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 8486529180390187106332) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 1130494775867523092) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 1044942875756363798) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 7114014731) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592287) (lf 981884780365168694) (lf 4362592287) (lf 4362592287)) (node (lf 12765570287955625001034) (lf 138004279902246) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 1044931881579446308) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 954848888546885656) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14295867589) (lf 1035947767908483130) (lf 14295867589) (lf 14295867589)) (node (lf 12986944728738600452128) (lf 828743704692031500) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359035) (lf 1044949474571059248) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 936853188446388286) (lf 155653)) (node (lf 3422904355) (lf 85769020735512) (lf 3422904355) (lf 3422904355)) (node (lf 15369543813) (lf 123152416636986) (lf 15369543813) (lf 15369543813)) (node (lf 123710025113761) (lf 7674512144379207122956) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552966797) (lf 3539297) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672508964) (lf 6715389547731715719196) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249052440094493458444) (lf 1008922871877861460) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 58830516477995) (lf 1044949472155140108) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10182728842672787832836) (lf 7113736203) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 1116978477548781596) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 1130534358286712852) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 1044949472826228758) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397517) (lf 918839882200645643) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228309023) (lf 1116992771199549494) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 1130507971483648042) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 7305766427282834440228) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7969930293024530235454) (lf 1597579)) (node (lf 11611185315) (lf 954863182198259736) (lf 11611185315) (lf 11611185315)) (node (lf 1892551) (lf 8265096213702441074752) (lf 1892551) (lf 1892551)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302673) (lf 3506539) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907620) (lf 8264961085922410414108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 9150621008329054142554) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7453250299084138692628) (lf 7449927727) (lf 7449927727))) (node (node (lf 84022336846697872777953286) (lf 1116978477548142603) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1026915279751823404) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 1130494776270176282) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136904835801273) (lf 8191120065332397817882) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112411) (lf 1026932871938015239) (lf 4228112411) (lf 4228112411)) (node (lf 1441187618913386528) (lf 8265096208204882935862) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321693) (lf 1130525564072607792) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 972878685722574886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 1071984268219891786) (lf 11074117765)) (node (lf 100067236438178) (lf 918839882200645656) (lf 100067236438178) (lf 100067236438178)) (node (lf 1908933) (lf 9150611986836148224064) (lf 1908933) (lf 1908933)) (node (lf 1062977070778040484) (lf 7231871351402665394188) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 8265006121918684200988) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 138000118751274) (lf 13893198023) (lf 13893198023)) (node (lf 24696717360) (lf 1044953870738587668) (lf 24696717360) (lf 24696717360))) (node (node (lf 1261056276323049492) (lf 94567328989228) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12953526455) (lf 8486421102795223040044) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568620961942) (lf 1130500274231050272) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140754267504860) (lf 7010555469509138186272) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 35736342749213) (lf 1035947767908483083) (lf 35736342749213) (lf 35736342749213)) (node (lf 5570601027) (lf 9150611981338590085174) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034767) (lf 1071961172771455038) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 891813892698193962) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1400971) (lf 3342681) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 116555346771992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 8486511192379956658252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941351) (lf 1044931879968833548) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (node (lf 532529) (lf 954848890023739420) (lf 532529) (lf 532529)) (node (lf 14027448525) (lf 138001058463756) (lf 14027448525) (lf 14027448525)) (node (lf 2056419) (lf 7305703369191469744150) (lf 2056419) (lf 2056419))) (node (node (lf 981870491076804746) (lf 105562444922938) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362575931) (lf 1008900881645305900) (lf 4362575931) (lf 4362575931)) (node (lf 2040025) (lf 1130517866685792292) (lf 2040025) (lf 2040025)) (node (lf 3227907) (lf 1044946174962384928) (lf 3227907) (lf 3227907))) (node (node (lf 106113677910173) (lf 1117018061242564708) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 1035940071326974010) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051153) (lf 138004280311896) (lf 53332690051153) (lf 53332690051153)) (node (lf 3260715) (lf 1071957878195994672) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 972886383511928902) (lf 286731)) (node (lf 12013838499) (lf 864785690750451736) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1117018059967332410) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005126304) (lf 8781316788803793485836) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046286980976582794) (lf 3457381) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068316686594672459788) (lf 7822194192156302082076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912724082829) (lf 9150611997831264501844) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 7010438369321756573716) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10182981046451145187332) (lf 774704900767711243) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12416491669) (lf 7822239236948668891180) (lf 12416491669) (lf 12416491669)) (node (lf 51132995625029) (lf 1130496975025029142) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 7010483408616565243930) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 981890277923356679) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956933029675210) (lf 1130517867088445482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7969930278730879074340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950750852) (lf 3211591) (lf 1044953873557159998) (lf 873787397950750852)) (node (lf 15369347237) (lf 1035927976698888216) (lf 15369347237) (lf 15369347237)) (node (lf 1630405) (lf 9150539929242110165056) (lf 1630405) (lf 1630405)) (node (lf 1035953273856082082) (lf 8191048000041778364428) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1433739) (lf 3408241) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 864776894657544220) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 7449960527) (lf 7231979442191768993812) (lf 7449960527) (lf 7449960527))) (node (node (lf 10256632915856606773254) (lf 94561892663307) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669463) (lf 7527136367765052981292) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054487) (lf 1130507970409906202) (lf 14967054487) (lf 14967054487)) (node (lf 1121531562716496056) (lf 909828290133966874) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375858207) (lf 1117004865827602439) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 9150539923744552026166) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305051) (lf 138002266783818) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 7231979452087373643814) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 1044957173836922968) (lf 13221798021)) (node (lf 1035927981531652258) (lf 1026926274868150296) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1908953) (lf 8043735291414593568844) (lf 1908953) (lf 1908953)) (node (lf 1892455) (lf 6494019602851450667020) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9150449837458353291292) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 138003608412254) (lf 16040714439) (lf 16040714439)) (node (lf 958515) (lf 6272586621870053474326) (lf 958515) (lf 958515))) (node (node (lf 50031738724379) (lf 100059450884107) (lf 50031738724379) (lf 50031738724379)) (node (lf 136352328261814) (lf 8265096202707324796972) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332377) (lf 1130512368859136032) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640652382) (lf 1044931881311010848) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 53328528777241) (lf 1117012562409111559) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 918839882200645690) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 1130514570432561222) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 8191210146121038413866) (lf 3277089) (lf 3277089)))) (node (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 119853881704472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 1026932872340865100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870068535266394278) (lf 7453340366678639755276) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 94560952975367) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 8486484144393913319452) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206673) (lf 1130517865075179532) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 7231979443291280621590) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 119852807700491) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362575901) (lf 9150611975841031946284) (lf 4362575901) (lf 4362575901)) (node (lf 16711950553) (lf 138001058676774) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 1071984265401319456) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 136347495776267) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953940561512599404548) (lf 1008922871206674490) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 7674701315354766327856) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 127557308973136) (lf 548899)) (node (lf 15235080355) (lf 1008900880973791256) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 7822338327135587500096) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040483) (lf 7453160222693544607756) (lf 6913040483) (lf 6913040483))) (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8486276978811053899804) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 8412724223781565628506) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 7969687075554907602964) (lf 15906480301) (lf 15906480301))) (node (node (lf 10537312389) (lf 864776894657298443) (lf 10537312389) (lf 10537312389)) (node (lf 12349374612) (lf 8486322023603420708908) (lf 12349374612) (lf 12349374612)) (node (lf 102762974726248130400632900) (lf 1130512368188047382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206716307161204) (lf 6272640667264605274138) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 990878240020267148) (lf 1026926274868150283) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 9150449851752004452406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 138001058758704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 1071984267817238596) (lf 4630618117)) (node (lf 1368103) (lf 112155286781976) (lf 1368103) (lf 1368103)) (node (lf 15638143175) (lf 981890278997311552) (lf 15638143175) (lf 15638143175)) (node (lf 13134604253569890156580) (lf 7674566187574735667212) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 1008892084880883740) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 1035953265735155812) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 1044939577087213588) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100066162565266) (lf 981879282806915079) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802505322647) (lf 8412580083304722071596) (lf 135802505322647) (lf 135802505322647)) (node (lf 14161600663) (lf 1130522264061280282) (lf 14161600663) (lf 14161600663)) (node (lf 761917) (lf 8781623041275036631066) (lf 761917) (lf 761917))) (node (node (lf 14966595743) (lf 1008922871206674443) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 981884781439172662) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101305045) (lf 130854232694894) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 1044939578295173158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1179780) (lf 3391829) (lf 1179780) (lf 1179780)) (node (lf 19864616998) (lf 954875276826345496) (lf 19864616998) (lf 19864616998)) (node (lf 58829979639883) (lf 954875278302806092) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407277777123) (lf 7453250294686092181516) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 8412634117704157593628) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 1130488178260787212) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 1044923084546768918) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 918834388870463542) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 33539064422427) (lf 9150539918246993887276) (lf 33539064422427) (lf 33539064422427)) (node (lf 1549304248486494232) (lf 1130525562998865952) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 17249018081) (lf 1071957877122252832) (lf 17249018081) (lf 17249018081))) (node (node (lf 35736342700049) (lf 1035951066443415563) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161600707) (lf 1026926274868150330) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 1130534361642156102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7969903260431649685546) (lf 3260711) (lf 3260711)))) (node (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 123152416636952) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1117004865827848268) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870067985174806694) (lf 7453367388276404027404) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14161207443) (lf 3892510727) (lf 14161207443) (lf 14161207443)) (node (lf 105564995960976) (lf 8486511165991677591580) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933395) (lf 1130488178797658132) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 1044939577221431318) (lf 958565) (lf 958565))) (node (node (lf 51129237020685) (lf 125351036928011) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738356244535) (lf 864791188308705334) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905995) (lf 1130517866820010022) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 1044928583044513828) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821505680) (lf 85765799510040) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15369543875) (lf 1117009263874179130) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 6124985642184786214924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 1044942877501194288) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 7969876249829001691198) (lf 1335429)) (node (lf 1351717) (lf 1116987273641295896) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 8486421113790339317824) (lf 1630403) (lf 1630403)) (node (lf 7181492323) (lf 6125012663782550487052) (lf 7181492323) (lf 7181492323))) (node (node (lf 253959) (lf 3359083) (lf 253959) (lf 253959)) (node (lf 130304007577765) (lf 7084369465202851627036) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 8486529214475047567450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909419) (lf 1044923084412551188) (lf 909419) (lf 909419))) (node (node (lf 954848892909928580) (lf 1026906483658555403) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 918828887084318764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726248130400518164) (lf 138004279771158) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775456441) (lf 7010528444612839030810) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8412634131997808754742) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869901) (lf 1130512369932877872) (lf 6241869901) (lf 6241869901)) (node (lf 3326229) (lf 882806693175001126) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3260747) (lf 1044949476047454278) (lf 1220741)) (node (lf 88859811120685952352403462) (lf 125351036928024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077637) (lf 1008911876761583680) (lf 15638077637) (lf 15638077637)) (node (lf 130307766132901) (lf 7453223273088327909388) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1116978477548388380) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 137998105485324) (lf 14027448523) (lf 14027448523)) (node (lf 7449747505) (lf 7969903248337021779988) (lf 7449747505) (lf 7449747505))) (node (node (lf 48930482233365) (lf 1035922479140667399) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 7822338316140471222316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621060294) (lf 1130493677161185312) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2056413) (lf 1044926383752790048) (lf 2056413) (lf 2056413))) (node (node (lf 12819095703) (lf 1117009263874179083) (lf 12819095703) (lf 12819095703)) (node (lf 1153027619828400288) (lf 1008906379203444790) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832803997) (lf 936853183950094398) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 1071984265803972646) (lf 3391773) (lf 3391773)))) (node (node (node (lf 352267) (lf 3178841) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 112157300195352) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 8486484170782192386124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777063) (lf 8781415867995595816972) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 401455) (lf 8043735265026314502172) (lf 401455) (lf 401455)) (node (lf 53331750395921) (lf 1130494775330652172) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056439) (lf 7010510428015306260502) (lf 2056439) (lf 2056439))) (node (node (lf 120407060603027) (lf 1035927976698888203) (lf 120407060603027) (lf 120407060603027)) (node (lf 11584834534455804051498) (lf 981879283881033772) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777877) (lf 1130500274499485732) (lf 1777877) (lf 1777877)) (node (lf 3162371) (lf 1044939577892519968) (lf 3162371) (lf 3162371))) (node (node (lf 87046200935750735069642768) (lf 1035953265466703883) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8338874188302428700867) (lf 954875276826345530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070879) (lf 1130522267685158992) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 855785096081817648) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552868493) (lf 3440993) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1117018059967332376) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 981901274113589332) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 1044943974596919308) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220629) (lf 123151744958475) (lf 1220629) (lf 1220629)) (node (lf 1499315) (lf 1026906484061798428) (lf 1499315) (lf 1499315)) (node (lf 14295916739) (lf 1130500273425743892) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 1044943975268007958) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 9329000506) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 34638576148527) (lf 1008906378532044854) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955625000986) (lf 1071947978631921702) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 855785095276511268) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 981870486713761816) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 119853881704506) (lf 15369609413) (lf 15369609413)) (node (lf 12986944727638820388896) (lf 7010429357724455305228) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391803) (lf 1044953872617635888) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3178813) (lf 972881985465417790) (lf 548869)) (node (lf 6644129827) (lf 1116978477548142616) (lf 6644129827) (lf 6644129827)) (node (lf 125908377247941) (lf 1117015860944044090) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 7969660049559096819724) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 6346382602072256233604) (lf 3375461) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 774704901707366428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249052438445024641036) (lf 9150593983432754987092) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1630363545429098570) (lf 1044953870201716748) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 83418980732527781374738436) (lf 136347495104519) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416606373) (lf 819749694074175532) (lf 12416606373) (lf 12416606373)) (node (lf 14698569923) (lf 1130488178931875862) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 1044953870872805398) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 918839886428602432) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245066907) (lf 1130511270018580522) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 7674701308757696561188) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8191291221909447508030) (lf 1335443)) (node (lf 125905692565667) (lf 981884780365135896) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027382981) (lf 8412670166292385923136) (lf 14027382981) (lf 14027382981)) (node (lf 15369789603) (lf 7453178237092054122508) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433745) (lf 3539307) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 8412535038512355262492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 1117012562409242714) (lf 1695823) (lf 1695823)) (node (lf 909391) (lf 7010555462912068419604) (lf 909391) (lf 909391))) (node (node (lf 10256524826167014998022) (lf 1116978478823964700) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 1035922479140782124) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 1130496975293464602) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186392) (lf 1044928582373425178) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375596059) (lf 1035940071326973963) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 8412670160794827784246) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 1130534360165761072) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 1044953874765119568) (lf 13221601413)) (node (lf 126455515504802) (lf 954868679756480536) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143185) (lf 1035933474525855808) (lf 15638143185) (lf 15638143185)) (node (lf 1044961022799544484) (lf 7453232280287582666764) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1187981) (lf 3473785) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 8412580074508629049372) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 138000521404464) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 8781623037976501747732) (lf 974965) (lf 974965))) (node (node (lf 1269787) (lf 1116987273641295883) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 918828889097732140) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568218308758) (lf 138001058627616) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 7986864191) (lf 7231916398394055458848) (lf 7986864191) (lf 7986864191))) (node (node (lf 35736342749209) (lf 1035947770391609434) (lf 35736342749209) (lf 35736342749209)) (node (lf 5033746499) (lf 1035927976967716918) (lf 5033746499) (lf 5033746499)) (node (lf 6510338139) (lf 1130534361105285182) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 127555698245674) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1663115) (lf 3359067) (lf 1663115) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1117009263874179096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 1008918473831350348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407143297191) (lf 855785093665898508) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570256915) (lf 3473791) (lf 5570256915) (lf 5570256915)) (node (lf 401425) (lf 9150539909450900865052) (lf 401425) (lf 401425)) (node (lf 15101206735) (lf 1130507969470382092) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 7674638250666331865110) (lf 2056403) (lf 2056403))) (node (node (lf 981871590588432522) (lf 112155286781959) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4094124077) (lf 9150593961442522431532) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 1130534359360454692) (lf 15101272277) (lf 15101272277)) (node (lf 3252619) (lf 1044949473497317408) (lf 3252619) (lf 3252619))) (node (node (lf 123705863954589) (lf 126450951569419) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 112157300195386) (lf 55530505150469) (lf 55530505150469)) (node (lf 53332690051105) (lf 1130534362850115672) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 7231979457584931782704) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 127556637884486) (lf 548875)) (node (lf 15235063971) (lf 918828887084204056) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 126450951569466) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 6493929530858903093260) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 7527046286980775231620) (lf 3506533) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 8043555121041219354652) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 1035944469642133588) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355938164155175485482) (lf 7674521155976508391444) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10537312403) (lf 819740897712504843) (lf 10537312403) (lf 10537312403)) (node (lf 12349489316) (lf 8043600165833586163756) (lf 12349489316) (lf 12349489316)) (node (lf 51133264076869) (lf 1130500273559961622) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023607) (lf 7674566195271317061658) (lf 2023607) (lf 2023607))) (node (node (lf 720662262378037388) (lf 981890277923356683) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935550638) (lf 8412580088802280210486) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956933029675162) (lf 1130525563669954602) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 1044949473765752868) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1044957172092092478) (lf 1089541)) (node (lf 125905692565637) (lf 100062672109592) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335815) (lf 8265123235300205346880) (lf 14564335815) (lf 14564335815)) (node (lf 1876069) (lf 8781343810401557757964) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 3441009) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 918820090991296540) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1035951066711900256) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 7305766418486741418004) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671546515) (lf 864785690750451723) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 7822284272944942678060) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564253847) (lf 1130512368456482842) (lf 14564253847) (lf 14564253847)) (node (lf 1153058409375531192) (lf 7969849208440028119066) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10805829787) (lf 1117004865827602443) (lf 10805829787) (lf 10805829787)) (node (lf 141300197695665) (lf 8265123229802647207990) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853205) (lf 138002669437008) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 7305766428382346068006) (lf 3522841) (lf 3522841)))) (node (node (node (lf 188423) (lf 3260753) (lf 1071984269159415896) (lf 188423)) (node (lf 3288653861) (lf 1035933474257109016) (lf 3288653861) (lf 3288653861)) (node (lf 1044953874766020804) (lf 8265096220299510841420) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 61029808136231) (lf 828755799320117260) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1319057) (lf 3219847) (lf 1319057) (lf 1319057)) (node (lf 16040452267) (lf 7822338307344378200092) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 138004682154094) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7010456384819777716246) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 100064886734902) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399019) (lf 8412670155297269645356) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865689) (lf 1130514567882424352) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640652350) (lf 855785095008075808) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 35736342732817) (lf 1117012562409111563) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 1130517868967493702) (lf 6376087583) (lf 6376087583)) (node (lf 3326241) (lf 1044939578563608618) (lf 3326241) (lf 3326241)))) (node (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95669055742090) (lf 1117012562409111576) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 8781695141208057757862) (lf 7674701295563557027852) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 94560952975371) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 981870487788011548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 1130525561656688652) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7305766419586253045782) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 119856096297018) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 1035922479409578028) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 828753601907441700) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454621) (lf 136348770959466) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 1026937269984591930) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332555800657) (lf 5682263784414951669772) (lf 53332555800657) (lf 53332555800657)) (node (lf 3506477) (lf 7969849220534656024624) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 1071975470918910040) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1026915279751708696) (lf 12013887651) (lf 12013887651)) (node (lf 1468229558381068294) (lf 8043699256020504772672) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7181475939) (lf 7674521151578461880332) (lf 7181475939) (lf 7181475939))) (node (node (lf 253963) (lf 3424615) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 774704904928591900) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724033677) (lf 8486511200076538052698) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307430383788) (lf 7010483405318030360596) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117108525670533) (lf 918820095219302428) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 819749697295401004) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1130514567211335702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 828753601236353050) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 990879889489035404) (lf 1035933474257109003) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015575691422) (lf 7822338321638029361206) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 855780694075883568) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 7010555472807673069606) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 1044946177512521798) (lf 4630683653)) (node (lf 3691307043) (lf 116553870163992) (lf 3691307043) (lf 3691307043)) (node (lf 1777863) (lf 9150566950839874437184) (lf 1777863) (lf 1777863)) (node (lf 1603345245796859940) (lf 7969714092754625363980) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 927837191354318986) (lf 3359091) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3154468903) (lf 1026906483658801180) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 16040706222) (lf 7674728321559367811092) (lf 16040706222) (lf 16040706222))) (node (node (lf 18143619768341) (lf 981879282806915083) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 8486367059599694495788) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577716423) (lf 1130525562596212762) (lf 16577716423) (lf 16577716423)) (node (lf 208914994659388) (lf 7674584212968361459744) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10671579287) (lf 1035944469373550603) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119024) (lf 9150566945342316298294) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305037) (lf 138004682702958) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 1044946175365038118) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3424597) (lf 1138699) (lf 1138699)) (node (lf 19864616996) (lf 981896874993221656) (lf 19864616996) (lf 19864616996)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108608643239) (lf 7969759128750899150860) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027071633) (lf 3441021) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 8486421093999130017820) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 720652914045222924) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 7010501420816051503126) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251082) (lf 954863182198259723) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576115755) (lf 8265123224305089069100) (lf 34638576115755) (lf 34638576115755)) (node (lf 1549304248956297240) (lf 138004279853088) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17249018049) (lf 7674701306558673305632) (lf 17249018049) (lf 17249018049))) (node (node (lf 53328528744465) (lf 123152416636935) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235342531) (lf 1035933474257109050) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 1130517869235929162) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 1044949474168406058) (lf 3309863) (lf 3309863)))) (node (node (node (lf 81000834017453136196747268) (lf 3342687) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 1117015860944044056) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 8265123246295321624660) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835916005) (lf 7453376395475658784780) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013756563) (lf 3892510731) (lf 12013756563) (lf 12013756563)) (node (lf 105564995944592) (lf 1008892085552283676) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107586579) (lf 1130491477332590612) (lf 6107586579) (lf 6107586579)) (node (lf 958549) (lf 7453367393773962166294) (lf 958549) (lf 958549))) (node (node (lf 85835946946058649289785356) (lf 126450682773515) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362592315) (lf 918834384642457654) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 1130522264866586662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453079196) (lf 864776894657298456) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311491) (lf 1008926169741606970) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517712) (lf 6272559594774731063308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506487) (lf 1044943977012838448) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1044942878440718398) (lf 1597573)) (node (lf 6778298403) (lf 100059450884120) (lf 6778298403) (lf 6778298403)) (node (lf 15503777987) (lf 918839884214009920) (lf 15503777987) (lf 15503777987)) (node (lf 7181459523) (lf 6272586616372495335436) (lf 7181459523) (lf 7181459523))) (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 7527091322972686172188) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1026940568922259546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 7010501419716539875348) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 1035913683047514123) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 954857684640153644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 1130534358420930582) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185305) (lf 7453250302382673575962) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128799) (lf 1116998270033264704) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047702576) (lf 918834386655871030) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869853) (lf 1130514568956166192) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3342667) (lf 1044953874094030918) (lf 1351813)) (node (lf 100617059360931) (lf 126450682773528) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712325) (lf 9150593972437638709312) (lf 1712325) (lf 1712325)) (node (lf 128108474179749) (lf 1044925282898968588) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957261) (lf 3375481) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 137998776573974) (lf 14027448519) (lf 14027448519)) (node (lf 24696963152) (lf 8781559987581718446100) (lf 24696963152) (lf 24696963152))) (node (node (lf 10330573015638421454868) (lf 1035922479140667403) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9076626847213796245654) (lf 8043699245025388494892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917878626533526) (lf 1130494776672829472) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2105581) (lf 7453250305681208459296) (lf 2105581) (lf 2105581))) (node (node (lf 14966579351) (lf 1117009265149542484) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 9150593966940080570422) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1130517868430622782) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 828759099868315690) (lf 3440925) (lf 3440925)))) (node (node (node (lf 614411) (lf 3211609) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 1117004865827602456) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 981896876067078220) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 1130496974353940492) (lf 5436448785) (lf 5436448785)) (node (lf 2023651) (lf 7674593214670058078230) (lf 2023651) (lf 2023651))) (node (node (lf 711654513434574986) (lf 100064887128118) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11584834534455804051482) (lf 9150566939844758159404) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 1130507971080994852) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8781505950983259668512) (lf 3187075) (lf 3187075))) (node (node (lf 87046201075363972919820304) (lf 125351439925259) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 981896874993221690) (lf 1613893) (lf 1613893)) (node (lf 1008928926708908190) (lf 1130525566220091472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 936849889374634032) (lf 3522857) (lf 3522857)))) (node (node (node (lf 95118293049477) (lf 3473761) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124898317) (lf 126450951569432) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 9150566961834990714964) (lf 51132727140365) (lf 51132727140365)) (node (lf 136355080093924) (lf 7969903243938975268876) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 46730922074131) (lf 125353654517784) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466531) (lf 9150611967044938924060) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 138001058529300) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 7674755344256643710998) (lf 974951) (lf 974951))) (node (node (lf 85837127663780156267462668) (lf 136347495383047) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228341815) (lf 1026920777309962294) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955624935450) (lf 1130534359494672422) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178765) (lf 972878685588357156) (lf 3178765) (lf 3178765))) (node (node (lf 2617548835) (lf 1008892084880637976) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 1117012562409111610) (lf 13758931077) (lf 13758931077)) (node (lf 123710025212065) (lf 7231790286609372577804) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440955) (lf 1071984266475061296) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p40454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1404e83911b221cf41c980a5015606e40d982ef1b4e09dc13d8d6719e20c340228191010d456604e83911b22029c1639158a2b702741c88d91071e45141d391599b4e09dc13d8d6719e224e60228054926b1f243cbc8cf0f2d027604e89391b6e0d1449a83969273027449a8392813b456c04e4935814e0b441638d7f1b4e093c6b38261807e015204ec731127224d404e83911b221b9c36e80a5038206f40dc81b31bd2347c69d80e104c245628aec3a71b6d0e460328390a16b019c85a476d8eda1f5a8adc7310dce1b740e081bd037237a469d857722b3376c8abd0c70a8d455601d8054a2a7238c6f3c8d5113d372e1938134907b1cc441e4391859a09ba04ed1511ab2027469d81a31a3e36dc1a9c32702170ea41c7409da2a235640cc809d012e024c1a983910e62018c0b18167030605a40c2801b004e036c0788d0519e2347c018806f0efe1e0c3af87670eba1e641198d67043e0414085801702720f8c6f384431b9545460cc87310336067469d8d1f229f018c41ec0f102cd1dae466878884c334ec6ac914d2292016c39e87310aee2d745908261151e05540c981910f661edc021808b0ec61dac237878b107a116405083c30186372c24b8de2a29b05a40b5816d1a0a33c48a5c043010d452639884b70966451e6ea90c71bb5451605280a7072d450e16891418412091289fc2d1227b0824123435386a611346f5513b91ce22c636087778eee22c289cc0a701a244de1de83928efb1cec372803f008219223b9c6f90e9e418c38945fb86e61d3a1a9c5fb06e6333c3989135226e19f433c8b5516e62d7c5958b710b3613cc37f861d0e9e237c471877d0ee6234444f88b90e6e1a241a986daa26f1cec39c87310dca1b74321872707fa0fd45b98b5f12922d2423584531bb544d639e86e708021482899c7312263018c0b345fb86e617ea832c6f920c944be831871487230dcc1c88b6d0bf71be489743918bf6158c1b985fb072244c43a988df0efa204c59287390dba448c3958de7166a0c9c1b283a1142e04ec68f51318e721b9c36e85c30ac61cac1938540872317ec898839116d917ee3988b5916c2171c6f481c10bf602d42ef4391871e1cf439c8391072e07040f490f58ac6182a1c8cb1305a235fc87a86e50dba19ec336438f872202c41c7513196260dcc380912f8e9e237c3be88bf199e1c52896c3fb0ff316ec29045fb838217ec1cb477b8ef61fe2895c55f0e55085610982150de144a611a831aa24f15ac892c67b0e4d1de628b885b0e2e1de446451198b4a07342fc45fb8bf62db45b091190aa2285a88dc81307414466379911b223101ee03d84a4a24305340bd511b86e6170c87bc8bf0efa237c878c6f90ea1439687287fa8eeb230c3ba8817073d354617e83108bf707042e1856521e22d3c5b09123166a445427c8b2506ca445c3a0852107260fec05380b5168613bc0fc85a309b6354439b85fb21ee234a88bc709068e1caa878c56506e62d8488b911b05fa43c288dc5a10dee448c59a85c3224a145c89088df0efa21e488d51258b42448c59a88550ee621ec88d51238e121d5c1a4872aa243170c88fc6d10ea1447640d83a0a1e303f4878511ba22a17e288cc6f90e2d445e2a68a16a22b076450b5113841a00b2888c77d1025443e409910d8efa237c883510b84160114119510989f2157c88151078e021d42882c4f90b7a440e08c8522a2030e8418e90ff902643f647087f2a1f717dc87cc85521ef235443d50f584762da2879c5b10e8943c61a38310a1df1efc42bc8c510ad219e43388e10f7543b607b86f08f5b1de43d650eb809208ca874c86f1106200a873c8e110cd439647088bea1c707bc30850e18eea1fd418e50df8de2437601380290c590ba6372908a83ab0ba40ea83a4a1b70b2c13650d98b761a44203849aa1af1d3435f90d591be238445550d38e2617dc43ec8c3118a21f2868c6430e861482867c70106f20c6a866c2cd04d9432e29c853101f5432606880548a8b0f4c2a250c780ce13141e9846ca18b029405485dea187001c00280010956104c09390c1906242fe45487a4a17b06d42ef50bb815e00b285cc6f50c6e42de39b888b118a235a106c20d041e1bc285ac4c708d942ce3838726a163033c0d881f2a15f133c05b50ad8b6e1282855c6df0dd61502397c7570e5d42a6382872ca14f033c0d881f4a14b033c02a50a381d204720fdc5b7094907de0fd80a503ed428634a8744a13f03541d682f4a13b138c41588cd1091426e16486b88a8b019c26284648a7f1514370853ea1331ce439e86108bff06d40f981f50eb217fc3a24427884e14fa84bc067079a425a302c1b50c0a13042ef5097891612f423250958e6e0e7c46988d51029424e11882290059424637e85510e2d423634a908ca11f384409d8e70a11b1b9c845c5bf0e8942262ce8453210f15ec842c73710ce420e47088d0a1030b3c137507f88a61a2a83ec6f30e2a18cc83dc8c1111323544445079850a41de39b87ed1166236283ac6e720e71a54838c5b70e8941be37786e1036e06e419e506d8b3a114c2c0506b8b3215f2834c4e709da02da833c6f30df219d434c90658e2a1d3c831c8bf20c3238446f505f8de61bf438b505d89fa13fc016505b85c61b1282cc2fb06ea415e1b2835ca0ab168c241505384760942389c6f30e25) (q (ReplayFast.packedGroup 6 0x479e1b291db22230e7c88887faa3cb0de45c151e389b62f9a8f0c1ef0775477603191dca3bf06e41cb51dd84e209bc01380b1226520f60db883ca3b70bec1bf835ea29703248a551d989861ada8ebcd270d0634c289cc0a5019e44e28eac03f233d474e37386dd0a8d474626786b6a39f130c05b51c9899e177a8ddc03d233d46e60de8327072d46660639198a36b03ac8ad4cf799ee46d4668816b19a946d60b8816d19e933de67b8d2102de33628cfc0551b9702a435b4d61837a372a3bec1991ac2006c8ca919f1b961df28cfc3a9019e07ca6b0d0a50efa336e193914500a91df68db8d07033634223afc0a122e21f821a9c09d06a646e402882b5239203048e8877d00be02843c4875f0efe467c017803b007e01048bf83911ab6093c66d8d6108f201ca6adcd5b236a337a8cfc055014a029c8a2834507251df604e877d0d7a473a3bec3531272027439e873b0e621b9436e867523a61df48cf806708da11a400f83cd238a12928cfc6bd1bad1df639e873b0e6202a405780b3016a01541cb8393003e00ec01f80410efa0d248bf84a50cfe11ac8de91bb233d474e49c86dd0dca19d404e873101a6015400c801f007600fc225917f237a467c8dd84bd08d9474639886e70dba129c25784b5097612e48e78dd11b9e07042ef86018c02150a8e7c731218e473a674c4b9096a12bc2538ce92326473e2198dd6a3930d4c8e4809ca39b080c327823ca39722f43e951bba376358a6adc28304f6356a8e4d1c903660ea406781f300aa465400d9132a393472402a80d30d7a354a8e4c03f1a7b093c69e51b9837a0c9c8a28d47826a1d9e00d805486a7027415a89392372351c3b381bd064e0d4c1c78397073202b405a82cd1ad204d441e8d251a7e066c6b8873d0e6200a4074846d19f606446b9816b0d06248457780a10aee1e246bc875f0bbe1f1c2f081de8ecf24e46a391b9013a1cc46858767033a06ac69f8d790c0a470e35e8d749a8f015c02d805d1a4a35a40dc8d46a37302e48e147679272342c8dc804f013a35c415a80a10f1a1d9c3d191c91a7e0ea41c78317230147268e4813b1aee11346bd51c9a372471e0278126a38b031c02a4d718e6212d425c8d73218e35c28c0c04f2301470e05e915519b946e606d80e12371470606280a0a37f23843fd51bd8c9e374a8ddc27504ee0e446c551b9a2b63492674c73100ce431c2348ce9091a373a8dbc19d034634828dac27719b546ce6b9864f1b991e064678780a1071b6c39b9083116d46c63a891af8e6e420c46f51ada0c2221a8d5cdcf0a72377a8d4cce90a7233ba8d3c045010d46963e891a3919e1f828d0c1ef0779467e34e8b6ea33b066c0b680a100e2466e3c488cd0efd4666030803b010d465e34e8c0ea32b1cf401d803d0329464e25a84b91b991dc641a80a10ee21e4a8c8c78d0141463e45e882ea31b1f5c43a8832a2eb01440298d709b6336746d7c64f1b070f1c20d4d47a2660b3467fc02704e5339639884b50972367c8638d9c907b018c41e4945a18e374249cc93922fe0e448ba8d83013a45d4168873900ba46344a283bd071e0e4c18b8333014a06640e081b91a22351c6d8813700aa00f467f4945a31a027449c917522fe0b440d98397062e0ccc6728d11231e068c070894499f3015401e803f19f1251602780bd04f60aec02e89451b5e02dc25391809b5f035c35e8dae928b019c4a286831b59463e3748d2b22ce060c188518da2ea36528c5c03d00a9462603384bd016d45d61688325228a45268ae824492730b448a4820922ea24e28c2d185014144de89b80a0a30f22f43d14db1856a34446a38d2b009e038406081251b6246163d188bd0f1944de3c790bf024924e61689137127245228c0c0a10f1a1d9c3d1812ca2a3016c02e8d26a29701840c5914a8f3f23343cf5149a2a20b443749149048936c66888db1009e12ec050517d85a245d61928244a2a300748a8915f814a457600e80548f6f22a43db515185a20e5c192913700a94526192830ea26f1ce405280c9226d027604e917d22a91d8e0d18124813b0274055915c813b33c404e917f22de356405d82c700b21cec8c08d91055245d48ae81c1037a06e46f48d1f1a7605b43b1813723091d8e070804f229245448af80a1056e35fc1228317024a1e7c3d0875f0ec61f1c3d981dd0b8e05528aec09d22fe0b1c8ae51859a0a01248645175813a45fc163917522bb45741c9517599e202748bf916f1ab2009c8ad8d3b02da46046c8873b055208246bf82b700a200ac05d915100b21cc405981c1037a11b46f48d1f1bb64524070857722e9460e46787b2a30333c404e917f22de356405d9151058e016413a8731051e09cc6b38027005600cc8ad8d3b02da01bc3bf875f0f6246041c980b3038206f42368de91a3e376c070857702a9460604e915d22ff1cec15382ab00ca0b348bc517d813a1cec05180a5014e0e4c17680c7054e45ee1559179841609ca415c8cd105545de4178412a2eb05548b9c0a10f6645c6467878aa2df06cc16383ab0725027604e8db6a2db1f1c0ee515f81c2013c8af516b818245aa89cc739227145ae0ed916981421dae3b587c6a2cf1cc48b2c06302c545368a6816d00c233c28b1c0a505dd4586050915f8f1a1d9c3d18126a2b706e4899515981d204d23eac7a511521f5204ed15922b6) (ReplayFast.packedGroup 6 0x36041ad8d988e2f019438b520d81960bba8bec20922f9481e1ad8262a40b06e4901c2c70725480602e8262a3ff1fec8fac2510fba231a67dccfb01411fee37987faa3e70dac16f83a4a3e30d941bb839ea3cf1cec15582a923770b0c139515b91c61ff646a87fc99eb0c341544353a2b634a41a98cf5007a015405380d3237634cc35e8d3aa34f00f4852515b86a647a467a509181aa0bd268ec85110221e1a65fc06101960a6c8d34353997e348c1a980fd10d200fc8e28055214a33dc05380a515962aec1c983771a59340e4618816997f03f437488df843a0c4a434c73d032a46548e2435381fa0d4c0b1471784220b2c13943538dd20d14188416386a61c5c1bf873906a647948f583732122070c1dd8163197e1cf40c88aa911be33da0b1c73906a647948f583732122070c1dd8cbf0e7a1cc403188690376058a46fc0cb22b521a61a98717197e424468e837f10d2340c09b8a2e90d31cc45da81c323ca47ac1b9874b0b8e2ef44348d05026e237a68ec37f0e622ed441e81c323ca47ac1b991e70376346c3a585c71a3a347a8f3c0630e7247948f5837303860eec39e873102c7058c89981970036032c02a51d1858a09128dcc715236f1cdc46088d511a51f7645987dca123424438b837f06a542468488cbf22ff033c8adc6e900aa44be01f8312a123257c65f835323ca47ac1b9873d0e621ce41dd8d2101a201546afc01b0076065c0b24d3581d61df48994d1d90d22ef2680d16903bd33ee454878e997f0d4c8f291eb06e61ce401e805501a2033c1dd48df86fe28ba3bec0a523151c5e1a991e523d60dcc3988bfd0efa1c5c68388df01d204d40d881bf1a6e1d2c2e38d3b10d2301246fc77d0e2e341c1a991e523d61cf43738cf519f634dc46f8c050a5a148c69a8bf30a9a290246fccbf11be2fca65fc73d1a02064465f4d0183de32fe65f8a4099f71c5c67a873117fa0d4c8f291eb06e6170c3a585c71a7630144348a4111be07bc5f98cbf82022aea46fc73d0dce47b2434c73d0e720eec30687f38592476238bc77d12fa0d4c398883d0e2e1fcc0b14717907a1df41a9871701d644cc3f9c0b1016606ec68d874b0d6e347a38bc77d107a32fc5c187010e622ff41a991e523d60dcc39e86e90e721b9c67d85230a92157c60988df0e2e342c46088bf062623544708cc910d21fcc1dd831f03de1b6460285c720d5237e2af8c130a9232fc38082350476303c38b88bf11c2237c2ad873117fa1b9436e8c050b8e346c3a6852b0d3219d267dc83d17062fcc67d823b181e1df48fa873117fa166c2798cbf17061c041a991e523d61b74373834b1482304c2a7871711822354434857d0b861d2c68f85470cb6347267dc83d0efa0d4c8f291eb06e61cc437486dd0e721b9c6858313199208241dd8245049206bc0f780b50bbe336e21285468efb0d4c5c183190e0225f43988bfd23ca47ac1b9873914821df41dc83bb0696304c66d80fd0ef22fcc08c811315760594690813b039a34d42ad8c048ef31bcc279854f0b361de266dc6e90626332469f813719f5332616291408efb2e0c520897d0e622ff41a991e523d61ba40e1877d035e059c0b180eb03de0c44602834b0b8e166460986f30aa2424443e85f88efb0d4c5c18319023e47948f586dd0dce34ac69283ad23e20b4c125866723a2151a3b3c24f1abd0d4e8f9835312fa48141a986e906261d9c8bf8d0123fe29023b3c6e906260d4c1c78a41240e336a1a9d1e70efa33248a291f30ece0d4a679c6e906250d4e5c983a719e60b541a94cf38e622ed436e86e723720e5c0e08d370b8e2ef42b08540999336ac8bf877d24020c3468091ff145d1fee37c87148efb479c679877d071e36ac8bf830d1a0247fc528477d8ff647ca1a9cd290efa0d4a3fdccf30e021cc439c830d0696456c8bf8cc91a5a340403191ff150629b43fd83bb035e058c0f78a750b8e44bc87847fba2fe34048ff811f05f61b7437383ad236e0d7c3fd880511c2207c45f88eb20be43c42a485c30a8146de39e836706d2286c502829b032d456e67983a9228a46dc3b3c76722b546de186873d19b606445028cf7008a4712679d1e70dd20c3c18980fd240648041d491b5074e33cc8db8d231a52093c1a98d251a720b5432e824aa4031ba418987311a5a018c9005203869a0d2c1c7899b240634b2905c8e32413235443451ff807e47fa903d15b228a1d9a66dcd2d19ea0ea469081371a0e00fc66d5205a40634b48a2918aa4071cc4900c0eb02ca44cc08a91fd814a01528f9c6e923e636aa8fdc2e5073d479e1b291fd05f60d7c402881f11d60e641c78dab22fe047c1a6910723f60d9417d835f0ffe23143fa87fb11c2204c6d5917f23ce433c1d0824f026e357c1868d00a3f7170c39886dd0dce29b42e391fb14e947f61cc838f1b5634b4031917f023e1cc4517834d23fa37040dd8167003603ac68091ff826e42946a551fd8e622ed436e86e70b86171c5de91fb8ac615028fcd1db22371fec470911aa23f447c83548c3918a230a8fbc791014145fe696883d1a2545be8b7917e99e733cc0de883d064e04d40748cf499e7341c8da8cf2a3eb344441e8d2a90ab235442a51f3862246d469551e981a2462a8f2c39923d247928f8cd3b1a521cc43a58d370c0a47be35e8d32a3db156c29151eb97b247a61bf83771725))) (q (ReplayFast.packedGroup 6 0x160728d87000a108490a85d70fa500166c380e5094e351c8a887310dca1b7425f85c30a7213048ba8675000a36ec6658d731b9a07446ed835b0c9e02845fd878b0f1a233c45e801502ad001607291511b0e12fc29c91750982170c2538d47000a35bc6dc80e71b8e0f1c32780a10f1a22f40abc82f082900168ba84a70152047c398835b1a0a00145fe86831ab2030c050878b119e1ecc3f0925102ad34168d58cc2800b0d6c36e86e50cea45d425380050d06099c60788cf0f1602840618d3f0c9e3532002c4a7015235fc6ac8203018602843c588cf0f661f84131826904ea114c8a68153000a037c8ce8d0519e2010c8e244bfa42a104425f924f0e721cf430684a71a8e37546e08d791bd235546ef923500a2484e061921304cd375639885771baa4a346a58dc70bda1a0c64c528d8e620d6c3a58bf70bda356290ac4d108964854927d24f1b75485690a8dc11bd20d6c3419266a42b15dc41c92310d06371a41cc74b1bd5039690a80e501aa1ba436e86e7099e133429e883924b30eb419d8cc18d0a04d241cc56103f11f4e8538749a32a4292342c01b214903963f98d4701ca34cc69080c30fa64852072d2150fe6361c6a39151094e133c26687d301ce07440728d5501864a320e8cdd70186353a072c35b22ea1ce439e860d0e6215dc0728bf7119e20b451c81d71a9a0f1c20940e79b7e030c6a540e590721f843d985770e620d6c920925904c62fdc134815902ae11643a4868501ce03942d5836f03a233048414d879a8e45443988d8b1ad201446c38d91096a4ab495392ab1b154a9e05092490c0a4a9c6c652ad9b16361c6c884b51ad201440688d4722a2350495580a10176455466f52ab9b2212d46b480510f1a22f441792490a7236241e392950835361e90a8d8b0fe636342548d6900a2351c8a884cf099a361c05092a7817e337c949c03b2389361e6c58d89078e349c6c78577095245443c588cf1072116423884751b0e337c02091c49a8f351c15c82b71add351e9498d848fa713348ba84cf094e1fcc8a880a10f1a1e3c45e88a90fa620349538d4701524aa616482f4a4b3004410181591ae615dc6bc4d478152496418b8d46a4b30e642669175255248bc92c8d24a55313348ba8d6f24b30b24101925904794a9e3c788a910e6129c6c58d271b1a363c6a092a58aee4a8e2f685d0a54304143cdc8a90f354a7e25384b1210e36e294ec4c924dd4a6e1ce81daa52f4a5c68f52379b3e36043418da6a45348a491b8d80a53301748c049458e96251294bc6831a194a566c8864f1ad1335639e87310e76018c030806719aa12849458d30a5270af46b44cff80c633fc0b34d1b835206b468d883d1a6d48c66b78dc70e621b9436e86751b72193c6515225a44a48c2948c39d24612516398894499cb33946d3528fa18e19d2932c6ab083548fe91f8da69bab49949478dd525221d2c91a52919b7e12fc6dc4dd5a51e378c25f8dd4a51f130c2668dcea51b133c2618ddea46b1cc46e88d8f1bd2431c1ad92351bb14a2e23a89a0a51306940d38dc0a50f1bcc83252859b8e35bc39886e50dba104433a864f0d3a328a941c8cf10714a0603282c3016d11a60338468a4ff03540fa51978c9e465a93ec73108db019c236527b8d46465a93ccbe70d562f92934c6831705499626084cb1b9d489e16280b6a357375c6f186832355099e3d987e11072099a8d5c4110dca1b749328d74a10f0b4c9134cc3a35634621e4c1a500b649a200ac7e10f66016c00980150792054c131859f06de421a65ec0a9016a0bca133c35b0572069402d85790ae64904341845b04d225f4133846f00220804103820504ea1d1c0a9816906de01b48418cbd198601140475277899e49ba44fc89f11aa49d6471874ca4e320bc93852738e7a1cc439c84cb0bbe02dc29580d901aa1842938c64f083549be16986b6a4db0acc15e8d6aa4a7133c0d2805b0a72494c6b492691a1949ae2679214a4d3038418c9180a4cf35e46f486e50dba3744932c67524c7193c60752618d02420a92fc0a905e9497618b83969b8f02746e34dad875a36b292dc74b1bb5496632686b2a47309ec91c525789921ada92ac065059e09cc0158731099211b2929c2cf0d6d493e9278ddaa4a335646e3914d06b609d40ac801104c549269248d848f271e4c050524f8e963762926cd1b0aee345a8a3cde90aee1cc48a3524b8e6236e46e090c70aee36ea924d23d1b21491e23784e2a48b029405882f2a3af475c69d445d8d061172921c37503b5490615c835b002600540ac845704d148fe3a58da4a47b1d2c6c75193a32637542588ddaa4771e240505239873a0d6c58d5237a4520acc6c24945928a376291ac68317f948ce68f87310dca1b741348c0f0fc219d446790c70f16345c25a80a0a4431cc425a84b9244122e646a88b90db548961bc9224a4631cc45c5837f17a148be1ad8386a45b02cc915c0b10d6d455e39886dd0dce017402f91571b1548a615c82af1b31489e33386baa44b1cc4911c37716f548866a790c71a99487e454880c8ed702843b581e0a43b029405882f4a4370dfc4b152198966028290bcd990632343a8b8d1e517b11d8600b80a122e21d823c8c79104c61f9e43a87e6a2f301948bc4825917a209241ac8111069485616486b6a337466c0505213919e48463c580a0a41f) (q (ReplayFast.packedGroup 6 0x33546b58d691aea1cf439d82a70942337423a827b16392fee3d28d6906b600146b5873d0e621ce41dd8d3f073a2f442bb8bfb1af11e9600287a5199633546734d0589524702676c6710d61339e26787310bbe17842e1805124da1cf439d82a7094234141ad8ce71b4233b413d8b291642114c58e4ce780a2069402d84a91a16338c06280a107921e3466988bd19ce46a2685c4a900a2069402d80bf08ea02843c488cd1a0f21242714d05a4da069402d8d8119be363405e84a90142494c3c68d89117a339e1e391769997332c66ac03b2149332e39e87310e760a9c2508ccb06b6330c66a8da11bbe09ec2bb8b2099871cec153873119c633bc2bb8cc3164133563988475163a2f7c13d85771b49332e39d82a70e62360466f8d8f1b1a15dc23a8b3f1987356c4a2c03f21491e96002926d0e7a1cc439c83bb0f4a25145fdc4cf12cb177c2b08610928b01440d2805b0fae0d6c101894f0f16233c3f0826304ea25124a7c94b1b42354c6ef80c12431252e25480a1018a030c6a249458076031c030873d0dba1cec373808b0936110c216853c8faf1ce439e860d0e6236046a08d8f1b1a0e742bb85ed185d1e9639c800507761cf439886e90dba1cec25081930f4a133c25fc5df0c2214b41a184be8f4b1cec153873d0e621ce430687d706b61e942bb8ab317be2fdc5e88b2100da074c66c47d78e721cf43068d8119be35046c78d8d08ea0e742f68c18800b1f5c00248399b7e36ec39e873b19ce12840c9847502da2b623ebc0a50dd201543be912e8fa700fc86447a380764322073c5770e96039a25fc73d0e7612840c987d306b612fc3eb83191aea34fc3d18cdc8faf342468c87a319a51f4e6c68d411ad2337c686847502da0c6454f47a599de35546ef87a382da11d455744bf8e622e0c5bd845316ed03961ad9268800b001403282c301ca09ca22bc35906a21d1c84141d181b2049e26080b681cb03448ae406ba33601ca002c6e50dba00140358015034a068c9448dbb1ade36146e38d130a721a0c33a8db92462193c0a78c0e80d701ac696926b1a3501ae9359288800b454439e87310e720014072801510721f4c0358dbb1b8e1a0c6d5812703a2115c2ef852b0f49115e208924b17f5074626584be824f03441d681d103e501ae37486dd0686351c1ad806b1ae6345c6ed80510406038418c8b830d5608f43eb88750f4e04b2035c35b0dd21b741a18d470e62034403587a3024e2ff494b8683063235fa093c35b01a201ac39884570bbe14ac4a28d7f1a1635c46bb868304ce013c07091e5119e35b45ec87a1075a049c09d8d3e928b0d6c39e873906324a5c68891e517b20eb43d2c4330c211e8e37486dd0686104426584bf08ae48d4912874b075a36da22bc577249a0c646bc406b86b61cc44a5894f16f62e0c22a92970d06115c0708d7f04060f2409687a50f4622a445e87690fca1ed400b826302a600bc035827502d2021c67847d39072039400a86dd0dca19d44a28dbb1ade36e46e380d10c9e1a0c3e99230928b1b7407286e50cea20e400a86e9000a0d0c1ad89451ae6345c6ed91b306322e024a2c83901ca005437486dd000a0d0c6a3915123a62594260894492cb1cc436e86e70bbe15842a1495995360de4556494586b61cc44ac8965128a2dea4b2c6dd0dca19d44b28d7f0d0647946b683ad17b1259618c8d151a3e4a5c931495986b61cc44b28bfd16f61a0c4ac8d7e92cb0d6c8c99175128a25646bf8d75242634fa4acd17504060c6468a8d091a32347c94b864f018648ca4a2c73d0e762e0c341845316ee21a624d84451bd520e607280150dd21b7400283431a8e36146c58d691a1a364418c84b5107248f41e484330e62132c29585df0e7a1ce439d8d8d0c2202fc66f8869085a126a434c03b00c20344044818b10d120e66c88cc50e621b9436e8d890cea4a545c08bb3178e1fce1ac83510af215cc0abc74724c1039637486dd000a0d0c39e873b05921fcc41c83531a5a34c46928d071a66034418c80e5099a02dc030815719a920e63f982c90dd21b7400283430e7a1cc439c873b1072039420884cd0d76196c4a292730bbe018429584a10c22370c398835b129e25bc4be896b06f2114c6d68964928b1fcc16486e90dba0d0c39e87310e76034405b8061094225146dd924b1b7e4a2c67349458e620d6c4a7896f12fa25ac9268453063235ca41cc7f305921ba436e83430e7a1cc439d8d851b1635a468680d10632039426680b700c2257c4ac81578942114c4aa40e58dba1b9c9358546800b1cf439c8d8701ca005400280d102ae14e44a288390a5e07e42198606928b361c0728015000a055c29c84111a8e25146dd924b1b8e1a0c5fdc4331b82352c39e87310e7218346df85ed1931251629c8411002a45445fd894506b614e4208811f0e6212d4341897917fa15dc1338d55119e1e2c05080c30866330a5fdc5390822451c21980e79bd21cf439c80e682af055c41c8749216120e637486dd24b1055e36e86e50cea03440ab8dbb1ade36e46e392850c9e1a0c3e9cc0f029a2c040e8d19500a9055e36e86e50cea0d6c0ab8d731b9a465c6ed415786b61b7437286750e7a1cc439c81570bbe14b4308844b1bd61a0c60791bd1af5055e1ad81570d061d2c93341578e7a1ce46f485771072112c073c60d251a378a00ad1d706a5) (ReplayFast.packedGroup 6 0xd4e6968d2506a61ba436e84570962115469792910a720d0a22bc0c1033e014402f80a10f1a22f441784568ae701948404457899e1ac469c864d0cb6360c6974157800a03946968739077634a4690839d02ae0b5e2258d3882af34dc6908d3106a61cf439887390e7634cc30685ed185e114c60c92930941039600280e502ae35bc6cc89450ecd055e07280051b76055c1318dc71b321af46df41579b5635bc0ab845705ad12fe16786ba88af133c66142d7899e1ce41dd922b0e7a1cc437486dd0e72177c30885630a5a0d0c1a6415782ae098e2258dc282af352c0cd805b1b32030402882b11b8212cc050878f115221cc2bb92a31b7d0396002874901ca055c13184570e62181416b91c30e6218144a2886885af0b5c0da86e50dba48dc90780cf12fa02dc93d84cb0ce9115e22b8da682af039400281571ae6367c4a28cf882af0394131815688af25142b9426380ca033c4a28055003a00ec8f3827082af039466a800501ca055c3a487912491055e6c0896f199503963a480050dd21b7439c83bb02ae03946cf8ddb1a9e0e7492d8dd9037e0d0c2bc40e582ae02c40558739000a0eec3a484bf037e03941378263052a115c69f8d3d1a89115e37486dd0686115c1ce91eb0d3a15ca2bcc69d23d515ce3e88d7e88af1ba436e83431ad6331c6d3921708ae1a748f24457a44a15cc2bc845723d5039637486dd06861ce41dd926d0d021d7c69f8d411ab2342418c80e48ebf48940d2805b073a03048f58455252e013c050878f115220343af8683079235a23afc1a51afe364418c922e8d0348dc9079170897f00143a484bf247d099e3988bd117b215dc3418de882af1ce400283bb0e9249b40d2805b0e7a1cc40ab8d731b3e376c6a78051073a0304133806524b6376434080691226177c2b086110fe61f34454878f19d20282340cd9f1a9e030402d873d0e6233ac0c9826302da02d456585df0d5a178468042679b3e353c1ce8ddb0e720eec6c5835b0d3a2f620abc739000a0eec3a4815704ce12fc949875e88af1a0422b8b749227019405a84c104de0a54434c6bd049e35923f9c5e1018e00ec0ef816909d202223e8c24f1acd1d7e2e1926d034a016c39e87310326098c05a85df0bc21d7c69f8d592442336402880bd01420f243c68d09117a14e44178daf1a991d7e0d2805b073a03043e88cdd02da244c3af47d1834a016c028875f02da33c425a83c90142334c3c691a9117a0f1c938475f8e6233ea25fc0050e924a4c39c83bb0e7a064c25f8d590e96355225fc731073a12fc3a58ccd19de05b45618aad0fe62b2a25fc7311bd233c42bb816d1585099e9368d6b1a8a33946d3874b1b4a4a4c02881a500b6338c05d80a10f1a22f441783c91a1e14e46d8426380ca1cec8bd826e82af1ce400283bb0e9249b40d2805b05ae1f445fd815700c2031c05b84a70982132c8ba835906b625e4682878b119e1ecc3f082630022080c0ac82671afd098e063803b00c21cf439d826304d209d4341886901150d666c886bd1b19055e00287490e720eec3e8873d0e760a9c0c9815719da2fec39c8005077649b439883590982177c2f0875e86b300143a4873907761f4439e819302ae0d6c39d82a71a162fec39886e90dba12fc101805106b649b40d2805b094e132c1ac88cf0f16252c4bcd1ab1b9d0d661ad805b0fc2099c131827b19e1055e39d82a724da1cc46c88cc51ad2350466f8051073a05b46888ac315122ab456585990af20d9c1ac81568fa349b439886e90dba48dc6b58d81241e33946d3897917fa2f643a5837904ce47946d288cf06861f4429c91cd1b391d2639d80050e920194167826f04e6082c155801d238933e61278d628e9348b43a44ced9a7e48e466e4749800a49b40d2805b0e9235cc6c5805104060d6c6768cd51b16367c39e87310e760a9c675827b017a2c8413187e1119e1e2c05085cd1bb218146eb84a109562c746e6847d085a3722676cd8b06b6367c39e87310e720eec6a7839d0f4a133c2ef85610c22330e37286dd0866112c67647a58e622f4439e87391bb2171c5e985610c151d2600287310f4a33e4302874912de33543c8c35b000a49b40d2805b0e621cec1538cc304f602f4590892b165215dc22a8d790142080c3c8496f86b6035c39886050e761b9c6d2857712de25141528d5d164209f4671803b0116452c21f8449225a33f46cd8da30a222faa3a4c7310c0a49b40d28d811ad2363c02884b30aee335439886051b1e035c02d8cdf017a02843c788a910e61d240fa85e10ba133e63d284c3000a1cc439c83bb19f235a46b58d3f06b60e745ec8bd108a615dc5e68d7909d2177a67cc0050f4a2fec93687390776130c39885df0bc24a4c3afc051034a016c39e873b054e064c688835b040633e46858d1319b209ec05e8b2904c611543af4d1386b6342c39e873b073a2f642298bcd087e128a67cc35b00a2016c3988d4519c6034c05d816d150e2aec559827d08a611548ce803119f134460d2805b0e62360466f8d4102da02f41ce8cfb83be2b2c56187cd08aa33ea673c78f01412fee39c800507764a4c39e873b054e064c5fd835b19ce342c2bb8d55247233ba685c73117a22c841ce827b19b1339e3988d4519c636940b6857715652fee3988d8119be35046c7816d073a15dc56147a5800a1e946b4835b17f6)))) (q (q (ReplayFast.packedGroup 6 0x346e28085ad0ba6163268cc0eb035e060c0af4d1784660bfc1884d15817e00d423e80729a27057c8b280f90b1906ce0d981f89a2318b437843d7a526063a1eac3d707aa1bc2687c2c7074e33ea685c3b30e89342627c85209a0b0ebc3a24d0189e615ea67ec2fd061d33ee06c82f499f312b441b4cf181960bd2677c1bf026933b687f839e99d31e7c8b64ce580320152671c1bd058e0e9c193838c99bb0b241774cd985920bca669c0b103e533361639090999716ec3a24cc7858e0bd20e8c2c7038207424b7c1c112dd331608e80ed061d330e2ae84f9225933062fa84e297f70f04209497983ba01c43e4c7810f9125c62d3873691ab133c46a4335866a0cbc378496f85aa42ba4b2d187238d253e23e8070929717d40ee4913860e1bc23b4d1c7217e1da2470c0a7014a0e4a150c2a10e8923768df880a91b7083411948d9906e45b246bc511020d235616a86b8917b22f409a48d3864e0e3a468c3c10835233e40e8736919b0b541c948c5a16e18d245ec0f306210ba61fe869105d2190a45dd0e70af522de03787830f32041224bc0cd092e022a1e8c737103a0e821e7c3d1079e1bc224cc0450542126404548b3901e21dc2fb48a981c204b23c4c04303161e221a0c70f06750ce619c86e30681228e8c6841a913b1f9490f838680d70164035489980ba481a44bc5c322ad117602f845c87930af41e4489380a64732446c4b31b0504960ce81248c6b1bd431a415380b6054a039c05900e501de02c807684cb0174132415580b605520acc05b02b1105e029841680df0164037445b80be116a209c0530825106e029841a8833014c20c423d80a208f2096c04f025904a602781288257013c095445980be1162038c05900e101d602c80749117136c82a45198dee146228ec6f70a39146e37b851a8a2f1bdc28b426980ba09a238ac6f30e291c6637987188a2b1bdc28a46378dea18da318c6f50c6118ce37a86329107231444b47f5918a1fd23d5c8c50f552206462888a901b2354406484391aa210a3f5c8d50fd51ef646a87bc8ecb22f43b24861917a21823ccc8bd0f3120de466923a8ebb23343ae481f919a20da40ec81f1039201640f88048fe3207c3f847df903e1f7a3e2c81f0f891ebe40f87ae90ef220c440486f910621ba42dc88310b5211e44188468f87220c3e148759166228a439c8b311312116459884490d322cc44647f391c21fca432c8e11139218e47088929023204443b48519022219241fc81110a120a640888288fdb21d43f64839915221ca417c8a910c51f3645487cc8edf233c3b74823919e208a39bc8dd0e6d203e46d8736901b234c39b480b91a21cda404c8d90e6d201e46b87368db722ec36d47f3916e1b6a1b8c80706e11fb640583708edf20241b840178ede005a3b4c769002d1d963b280168ebb1d7400b47e186b6069415c83868ec7038402787628f1b066c3c647d78e0a449a3e8c5bd22111ece383912a8f63019486d47a580ca4332232c06708c9023e030808e81170184045446780ce119a235c06708d509ce032827284db0194136426f80ca09ba138c06504e1163e398858e8b231cc42c845938e62164a2c6c7310b1902260308088810f0184043408d80c202320b0c06302c1057e031815e82cb018c0b245958e6216523c8c06523751e3e0d891588f1b016c06f816b02a51e2e45987ec8f1303240308089010e07d430281f28ecf1d64838475f836204d23a4c69505491a162b290b28d0306c466046058eb241ca22bc69509350b5e2ef85010b25099e43a880e82cf204441f40a1919a1ec200ac059017a0a0c019806e800b00140318731002a06bc3428166802b001469a80a10e7a01548e280a50029049606e81370249098e00e802723fa44ca0abc06303760742050c03d00c61cf43988d5e802b065c8b34005800a1c5c050801505a61acc32e8d388143028406786e9128a015401e831281cf10dc33540e58a46103a050c0e704c6039c6dd80050e2e36148a880e50142371c3418d4b252620e2050c2d323b24a7c6a5819b1b32030438b922902ae36e402980a10f1e22a44398dbf24de133c9528dc081cf1ce407283bb000a1c5c0738d9f1a9e362c1ce835b17b21e9493b869d1bb5039e00280e505ae039c133835b08ae10521acc2090465099e39c83bb0e2e48a46c884330e2e36046a0839d0e96363c26080c1096a06948a887310dba1b9c6c4805301421e2446687c704ce01843f985df037e11242a14267896a45440d28d811a82030402980a10f1a22f441783c7073a1cf40c98cdf02da499456540e7800a039439c83bb0e2e0b5c133835b08ae039c02a873d0e621ce405280a912c9099e1ac8d8081cf1f5c073835b1b4a35541ce826685af001416991d905ad115e39e87310e7600f401d9195008233dc2518ab31576114c557441581a6015216bc00502ae0b4c07287390776069438b922922a249bc26787d705ae253c3c5878d119e22f43d987e1105e4904359871702ae0b5c326865d08ae10546e94579884a150a22bc4b10952373a1a9c04100a90396072800485af1ce439e860d00a636246e88dcf1a9a0d6c2f6897082af133484340e58fa6034416287170e760bcc8aa82a8800b055c07280051a4a34a44a2824f1a45055e0728d31000a34b49368d290e720eec690815706a60b5c69d91ef1a51) (q (ReplayFast.packedGroup 6 0x27a43aa8d6b8cfa1a126b3c28b138a016c02f805d0b3237246ed886c932f1484375864292ef017c02c852907be0fec24389a6927f05e42b289e8851724fc2d9873105161d144bb817913d21d5c4cb805b00be01741bb83611bb620024aec4fb225924fe0bc89e90b661cc414587450eae265c1b289768517016402e828b13ba1a4c8aa893f114e1fc4170914d05110a2e2d9805f00ba0a2c34a89e7134e376445388a5100a211c6b587351ace25744ea4d6b82f227a402f80591ad6121c4ea83df07ca26dc2b687a589f61482145c93f229a24fc37a8dc1223635bc4d3828b0fe2378c39b428b927e1cfc6e0817913d2016c02c805d05160a2410e82d905c6265c1a5830f077a0edc17f818b03061e9470f511b8dea1cfc0bc89e900b2017445388750fe2202414491571ace0b644cb89d503de0d2c1de4de38b4e378a6e0c17913d2370488d89d50b4226dc2af9176a23737042d9873102f227a43aa90710e8a26dc2d389a70ada13a434a8d6f0c2224fc45381ef0fe2455c4cb4dc18b661cc40bc89e900b6017489387450eae37044cb8197038625dc1b2837722360d82893d1b3238627548938d6b13ba269c37a9192a38746cc0bc89e900be016402e89e71bb221d483889b70dee464c40489a7229a121c49f83e50d262772838c56922ed37060bc89e900be01743aa89d51b8224fc0429070a2cf0d948b34dc182f227a43ab89970eaa275402c805d229a0b8c14487e90fe2439c39b86f50dee27746e089b689df03342774d099a1226da8e0c34b237b1c1c39551bb8c6246de44088a09bb721d46ed51b3908221948aa51ab901246a63bb86c4a33b0334045519b8d3a44ba8cbc6ed0c91465642d880ea3271a546b7893f10ea4534404518d8eaa1d12480c101120145ee2e385990bf145de2d784fb0a4505e60bc8de991821fea0bcc17913ba379c6f4517590aa222431886d50a2945c627c91ec82f3017c02e81791182379c6ed516d89f6149a8b3c37706c1455e39a805900ba35ea8aac05f00ba376a8a8c22d062545361b38976a28f016c02c8dcd02f9370602d805f228e37046e489c50b5e100429351478b2e16642d189c5134e13ec2038526a25f202c432868aa2571c3c2a34d818e1e0cf20bcc6f91b0205e2893c05f00ba1a44838c9a713ce35ac6e8cdd11bb105e683889d502f21be4389854b136e442620090db89f21492838c17921b6442483884010a51442637c8d80a1ff1d6430350db8b6a41c64db90710e3143461bc831ca19b202443a868ca16713e4291508390ca1fa26dcc8c10e3105e60bc8db9136e16a448f85a113aa1cd484188c10ffa2572857c5c321e1420e38c8db920e226da6dcc6f902321c540bc891f0b56269c6dc89c50e62165c4608de71ade420c3a25087880e1922841c1790e6a016407e805b0f7a05dc2d289d50eb2265c0e589009bd335a44f34db982f2167c2cd8de882f305e46dc891f21030da44bb50718a9e24020bcc179138a03f4379805b00be0164405880f21ce1f0c6a9817f1bd139de4038dd791861fea6dcc179138a03f408c89b71202153c6dc41799cee05e44ea80fd20e225dc2d6873106ca375a838c6f3101e1f0c379805b00b2202c0bf91bf123e25764ae8976a0ab170c2c74e778e7e05e44ea85ad0df2017c02e89e70d3a376445088751bce230c47388ad0e9a170c35f871309a615243034de9923e378e08c89b69bbf36ec28b4ddb93ce376634e868a9baf35644cb4dad90ae1ffa4aec05b00ba476c1b0895d06e60ddc4cb83451aab1d640f783b882f303f40bc89b70a96017c02e8dad1aaa23026d6c1791b5a26da6eac7c3101d374643288409b9f21ec2fb417982f2046448f8dcd839a24020bcc1790df224042a885fd1b7f21f4389417982f215444804daf880243420bccdaf136e1be438988c1119221dc0bc8dbf1b9905e66d789b70f7a03f402d80590bda05e46e6c119123d37262e3857e9b83016c02f84f109f616044e24dbfa23224026ddc85b11921c4a6dcc05b00be354c279886b1b63215c28b4daf81fa152c37c8da300be01746aac8551bce145c36a8d549b5b152c38c4dab87fa12926d2c2cd0725368e46087129b43230c28b86d10e25367e17286c49b3b07642fe4d9b8c4e18940164d5d8b4a35726c8c8651015363626985f69b13152c28b851501fa0f7c0cb84a50386134c2fe4d8789f616326c2c05f00ba1a2a6a9c59b1aa5360e68183a09b0315243894d7f82320c4a6bdc2e3051135e602d805f0b2e16b42da89c51aa626da6bbd1bf0f7535d68db87129ae71b2c39b4d71841609b26b7c69113ce35a44ee4d6b80be01646af4d6980be01746ad4d6780be016402e87350b46269c34a8691127e279c4ee86170d1a229c3f88d6584420a2a6b1c8c31141357e26d84849abb016c02c836d03a605f26adc6170d1935663ac87449aab1a344f34d5389e616026a7c2cd23bd353602f84b5106d351e03080c9016d35162d885928db7194c43986da9a83011c0444d3f88d211b41e681fa9a7b1e044164d39836a035c093488d809e2234860812c824b00c402780bb00de04943cf877e80df05c40374d378b72065a69ace830c9e39da699c03b011134b626186b48bb7176c280858c9a5306dc078815e9a471a54251460f8152029c35b46098c1e1d043044d2181ee057a68fc1b70269) (ReplayFast.packedGroup 6 0x463c411884d07d61534271536980b6014c0d3877117f54d9e1e084ab1a2a1e0c8c78412a5cf1bec30a92e70e294d962dd8526a6c7061404453618b3613cc28a4979806225e29afc0fd22e11dd63ba8718a36746cc2fe535d8b1205829add2010fce48829acc3a7072938ae0b8816b1c554d5e1d285fd26ab21dc40d53538d22422a9a8c373266d4d3e0d591c6a69b16c4250534b82e202ec038497982e225e29a4c6eb0a4d4d1e38c91c50d7d4d16385854680e70a0c03953438c46190a9a0c25f20b14cfe3518650a67b1be46dd533b8dde1b8c2a35339a38a1fea99bd0f70ff54cd609d819d03c149962cd92649a131c4c68488bea66720c48c790bf2322002c8e353318c461912997c6eb0dbe150a339c6150c6119be33986df0cdd244e31d8912a65b1be43a6532b8b12177a994c695010a1292993c37721e14c961e384588bf316842fc53238b3246c2090c12302421d8269ecd3d00e14c863848349257d4c7e3498744a3831d5c8e0531d85ca0e9298dc23d0faa04b298cc379220e4c5e1cf9315903a23aa989c5b30e894c46349822d232e0c3a987c6930c954c363118670a203068c0d29100a6171bac377821aa61316cc0cb483b895211c422c83eb104a20ea983c0b3015207e235dc0a9014e1aea982c49126070f34232530181be05bc0aa45878b0e44c297fc21504894bf62bb81589153068c45452fb8a060f6c37852f9856e08f297bc1a90259176e2d884610bb54bd66c18718a5e715848348606a5e313241ed8466a5df202443a8686a5db21d443652eb88a21a1a974ca0900da27ca973c8c1111218c2433c86702f94b9627c92e38e1e1bc2970c6170c6118362dc860ca5bf171c96f86d50da2227e44f8686813b027416a86b2a5bf171c6f192d289130dbc24452dd8e864b6e0c981910086022a95dc623257512260368809108a122296cc70f0a794b5e34e91bb8c2e46ec34352d58602044c18952d38b32171c2bd52d18d36187434352cf8d2a021415352cd87ea101401651e786f2479a965c047011d4b261db82d90d814b1e3558652a58b3e4c7d086831f554b0e44088aea5831c1495fc7570e514af6309907ca57719e432152a78b421bdc95352b9844218da8dec56523794ade03380630b66164270bd2b71c2e11c470952b788ea11e477c52b589b622ca959c6ef06214ac68d985f8a55f158c8de52a785f64a9a956c4e90c214aae830874ea54f0dfc10c52a58daa0c5407e851aa547216c28a529f8b7e128294bc737100a476a94ac6f92371492e03080650d26492a948c5670a414a364608714a5171d0c153528980c2018c2de8119032949b6030806324d94a1637e87148af31c2c2bc51718b6a45c293dcfc105063942832c6f306fe419293bc27d04ee3982939c5ab23713de671d827b1ef149c637e91b98de646e2937c397077549b62dc81ef032536862d08da0a4d7201c46187189b431bcc2a5880f100e216c6d0526988a615ea933c54d24cb13cc28b526180ce018c2d79260a4c7114c346526189f6164a672c0a319c9195632a86f0a4b720243bb86bea4b321d440048b191622022929c80910d218c2928c8750d11493615380ad2499493e30b8632a49b028c17a524b845a0aa26c8cd910d11492618e92490e2948c68d7874e84330d9c10c4e918dda0c4a719ce331d213a5e759816f1ce138ce9188e9702de38ca870d0e111c93a467488f0ca4931dec4655241a1c21ffa91fc85b0a2d48f62e3857ca477019c03192398a02164a91bc021015604d2714c17102d638a291ac0ad01460bca919c777101136c66d88806a32b465428a4d758de635d2748ce9102e23892918c16b02da37f2917c16f1c6d48ae1658211048d48a6162913ca44b011c045421984be202c8df835c842f085c10c86f0a443017415791f68ebb01440ff875ca433193c20c521788ce11b490ac5b1123d484e02f84b3106d483e1978134a40f032c148808aa3fb1bfc3a751ef836a02da8f6c63723d741ec38a51e786d60e828f2c41d0059440e2dc855b09f2440a31ac6170c69477e23a84711bfd475e1b582e32129474e6b18688a39b1b048e2c777118d470e4a28312a2e70ac48b951b390ee203a46bc03711ad464e03282cd016d46162d98194a2c303740708deea2af03dc8985155809e45828a6c04d0059451e31491278e1a1bc288dc6490d221a4c0475081833a46140954de390de23a443688750d3a1a1c6edc6cf0e991ab614f82f78196022a178c2f7014e0bc22e6c5cd0d5a1d326e6c37f20be418c3a84d798b7e02140cb4d6f858e0e5a4f4c9e90779359e35186c09a1341843a649e983a218424f3cab106da2f3a4eec6150c65275632989c590c6221a4dbc5f9134f21dc47449778eae1d1249fc5b50a41247e280858e851703ac0af41798516247c840817892031a743a74179a2aa22940bc9155114a229c3e2805b00b20a2c48f893f02fe03f4437884710ea24044ea8d7912ee202437b89b682f324fc3e180590516247c02d817d02fe05e46e689d492031f0c4d341798516247c0bc89e90ad224044db49a7927e0a2c8a3891e927f0a2c48f817913d216a42d585a50b3e26dc4d389d5138a15a44ae428b9ade27746b389d50b7224fc14589c500b6017c02e89e71bb2185c45088a5110221bc3188d5307be34226e0c6dd0e8935be6b389d502f2))) (q (ReplayFast.packedGroup 6 0x53262cc8c7ea04f187434d86889eb7532481385f51eb553262f585e91ead531e7ac90250bda40aaa62c1f90325530e0c88195019207e2a12d42509455306083893503b94ad62d192b4a97f0f3423354bd8d3a4cb2a5dc45325bd52e60f583baa96f4c5c3a754b5a39a1feaa59c4f90abe1482a58c6a30d7d500e3489402a95f051c2c054ad8d3a1a1c367874ea9572034a54c8150749529e2d0859918f952962d285a315b1528e0e692b0a9430f34235540b89f2502aa4fc1350a8d52762d1859918bd526e2d2859915dd52662d1859918b5502e2af940aa92f525c2ce859918d1525e64d85a318c15256386862b0de1515e1b59456a927318c2ce8c94a9232b0c2cc8ac4a91f0f7c8f5548da0f61c4aa45c0fd02fd4ff69fe92d0a913168c57a54878de649aa88ec7c322395216a428adb0b462be2a42c5ab0b4a31a2887d10f07415206a4085a30b4a2b52a41d483183216ac56254838b46169455f548198c616ac579547f86f2425263dcc7b0b3a314aa3ecc8127322d32a3dc6ab25a2454c8fe5479974616645d25477969616645a65475a8ea16642cf8adea8eb31dc2d28adca82b505429e51eba3d64b82a39d2d122a651aa951d2a3111d51b62d4946c80f716fc03d418983120aa2a38c59b0b4e316aa37c59b0b423262a36c59b0b422ba2a35c6ab0dfe1d328cac4f3232951a61f29174a8cf088483e54658b36169c2d08c58a8c7152c5dc514981a24522a1cd439111d51862d38808a8bf1684552545d90c622faa2dc6150df641f2a2cd317281d515e0ec91b2a8ab20748f954538a024b628cac6f7232951460a3817aa89f1c2c212853ca89b1a64a07544b910248baa24d44928962b3c2d18adea89716942d58c4ea893169c2d085a915a5511e57385ab18ad511660a85ab1581510e0e983d0a8830de41d0543f85b20a92a1ec4bd0c0d50ee83d8718a873216c28e5437a2ea36e2a1ac3db0c5950ce25e8466a8630f4c2628466a85f0de45d1542d8c2e50ae85b8632a5df185c97753a3a74614faa14c1d3039629c2a13c70b0ce9509623684bd09494ef69de8ac6a847074c5025421805211b2a0fc8a111024b8268ccd190c155076013802904e602d42365405816202cca02541b83720e4a6e7d2091b9d50662a58d890e31505e27580b6a82b1bac33554138a0600b2a08c4d31a61503e38083790e9d36262df88c11192215443b8d88a7ff1d649ff528d8c3a1bec45c928ca81b158ca05c7070a79502628d93b990b6223a866c4c9059e5012365d0cd0d921b2c34692ed0b01433640590cd21ce4ee2a03d0851aa55016139802b08d94e3e37d938f25a1375e6eb88e4a8070ff495d47738d461dcaa00c1b701e205829ffc4e90c0d4ff637c93ab11414fee97d846ca68719dc9a153f99bce4fde45686bea7eb1bfc351874ca7e72774360824f0ca54fc6029806aa7df1c1c2b2853ca7db1a8c62353eb8d46323a9f4c4f325a54f9e28286f0a7cb1414098912aa7c704043bc4dbb9b7614729f0c54b0a394f7e17682aaa7bb02c40fc487d90fa1c6287bd0f70e251a3e30e86ab0d1d4f6e1bb8c0ca7b313a49ebc56d0c0d4f5683093c6a7a70ff432453d18d3a1dca9e7c04d09494f366ec869d10ea239c3a753cb88164f261178648a72b1c041bc9394a78f1a8c8fe53c5835e02da840c04f21014f0e8db8632a7831be483e53bf85860bd29dec1cd14994da66b18dd88cdf1bd49b4442f888e10bc33753b3886219d433f539584764db29c9c69d20c94dce4328dd8a6d3185c86644898b5612226e6c7011b994d2e01b9394a67f12dc9b44979817625e293bc6ff267d1e2639d878890770f0c41d4f79a4ee3de2446c1ab111944861b4912080e700cc0395149858a4522933c59b24cd4b7e34e92dea5fb069c97e5219897248624a7c0bf129d01be018806e9b9316646e448998572226244bc11f112d117625a845c91270aec44952918b6a4a42995c21327254ca62549372a4ab06ec995509f83764d7269dc031269534c62df93289a5f0b2484f4d2786f2441a68fc0f11a3d349602d873100be34c48638d2f00ba349c38b8d2524aa34ec37286dd27654eee398816500524594059846d037200122c3c1bb0b0d4abe3aa92aea7731b542c053b78e861cfc9d653b5899e0b3c05b53b38c9e19d40bc53b189b617da9d7c05b00be13c427d858113814eb62b38606a757230c38a53a983de18329d3d07705114e962b4872aa7474b643c753a18aba14829cfc567273d4e6e9cd92d0a73f13ec49f539d8fd60a229cdcde7115a1b029ccc22113b94e5e162824aa72b14440845393864209229c8c20904914e3e6b18712a71b1b148e28718882f0f0420b538b899212fa97cc20325f1279e4f3836506d22b02788c59b1e2148be1f286349e2316a42d38ad09d2f3a5c7974e2b9c5648bc78853898b6a148a9c3c70d0c4619aa9c2c0d105e94e0e96186c08b0f03e42c34d33818e34ca9c0c03d21454dfe5458a9307ca2a329bec20b04654dee27d858ea6f306ec1455377817e12bc03551218b3e44829bac62b0059342637c8d08a6e70f0c23884588f6308443d8537181f2162c898532b898e4caa9b7c2fd25f51ace385866a8d631ac405a86b2a6db1a8c3a788e50fea220c18d86d70ca5275630a89dd0d4627529b5c2c5048d208e23e8035017e12ac1e08bfb105a) (q (ReplayFast.packedGroup 6 0x53fea7f93e8ac6b065c0c9810f2c6958fe17e9146989f1544627428584be0a12b1ec5d3123d58ee2cd859d182958e61fc84fd0a4d58deb1b8bf70b3a2f82b1bc5990b462f7a9f3c70b27cd58d6031802cac6758cc64385a318ad58ce2d085a718d1531605180ab298958c68988192ac27019cb09562b8e6258aab17c37906ee2c1ab16c37706bd58aeaf392e2ac532cbc2d08b32ac4f170c48f56258b42168c60a42ef814602b4177562381aa07e2b10c10f02ba0652ad8c15d2b61587e161826ea5c71404971561d84be0d72b0dc373250d095e16f8256a2c702c48b15619a05217b4817494f806a253ab0bc1b9226158560c9819700c6098c07591b500960014b09c3cd0059584611d8c82ac1f03748e3560d8a9628da166c2cd04e5582e3418264ac1349f4002560787b21192a93d5ff2be2549aa67c36b299d58161688246ac070d941bb83a0ac030d948ed55ff85fa4b8aafec36723b557ee231849aab7b16cc284815d2b7a53942c955bd8b6656f42c7846702ba42eaafcc15b0b1d57de84995eb2bed578638695e70de1570eae195e0abef043c18855f590ca1a22af9cc2d06ee2fd2af8c70f27cd57be32286ed0c4a189c18995ed821e00b2af5c2ff060200b2af1c3f92bc5579e18195e6892f011c24b55e98a0256f2826d04f205a1d2c82655e7860a00b2af2c2d3048d578e08c95d6abc32f6c1bf8b94abbf40142fa8f4eabbb170cade55db82ba164aaecc37706ca1d448ad8360abaf4b5418982ff005957565c986ab1721574e08c8314aba31c3c28283050de1573e2de905d005a044429155cd862a0c4c17e834cab9708b4155529f810a4a7aae4c54b16f1415e1bb9056ab8f06343a255c5979e0dfc5c455c386f20ddc5c255c18b66056c2c955bf8fea23928c6c5b9231903b607680ef0de136ae2df8daa9a4716fc69155bd8b661632addc2fb0476433aadcc2e5263156de0798542ab6b0ddc9e355b380f2064aad8c5090b1d56be2d390949baf375c99655ad8b723562ad5c6f923d556a637c86f523d6143c73b55a78df2519a22fd0ad1a7e117c85a550389e6166ca8155a58a8633bc29e55a384b211443464395814e02941ca55a18c2e1a1aacfc36b23714ab63ac81ef0b724ab2acec59b0b4e2e62acdc59b0b4e317aaccc3e5286d55ce37c9572ab2f1a748e68718a4d71bd4935559587be4b9a956c5612559563e3ac958ea7ef22249fb558d86d61c041bc958cab271a74ac8c2212aad563e34b8744aa07540c405558d8d3a0b8ca5b558b869a0c3a841d083051156261a583b8ab0f4c543a755858e0a1d542b69124ab071d542b692acab0356042cd859d18ad560663f85a718c155fe2de8522aafb166c5d7557b8b3a319aabcc70b0de24dd63149374a92b525401655778dfa519aabacdd7297955ce110907aa8cf185ca3350f78df243daa1dd43b0c6555c627c852707be18daa75c36b29d555be2a490b2aadb1574859556b809a236aab4c425089d54cea99839eaacf0b8412b55658d3a0a02ab1c1830769558628086f0aabf140c8a3542d8b8e29ba886d10d10a5347668e84e2a7734ee49b042818dea0a04406880b285a22b443286c104ee5502a0fd41f2a814d6e157935aa8971bd4a25507b8e2641ec927554b91122154927954b0a2d414e1a683108fbf22443ef9052917722ec44352aba55622aaaa6c3472a9955761bc839ea8b30de434e9458aab7339c41c85d0aab30d1c854c67b2151555e1729383249d555644089dc8503088492792c30501554e2af90b2aaa319ec34249b7936e1d42aa7d1ad249d376e6ed8688aa9b0464188554b81fa237a8f3c36b119e479aaa4c6d120d546ce26d91b2aa8f1a7436053c38aca1cb2140c6170d8209e414093c32a8155162d09476aa871c048d855418c2e1a2285bd0b725c154fe2d0859918f154a6a9486c48f5f1ebc442553daa520e7aa9dd2c30d894946404861724a154e61728f4caa6f1874381869b2a6b08ec3295533902a1fac14253fb89924feaa0bc4e5282d4bb66a992ed0d0d54c628d93b925c1512ea258806aa5f08845984f018dea50b275ecebd1e0204dc7b1552d8a82150c26585deaa570b4c97f55298eee2062a93c50321254e36172938ca8af1bdc2a69456aa4b20548f955238d46534aa90c503083a0f72a8fc5512a21373e2cc8dceaa3b0dac0ec9455a8aa1cdaa8dc707068e1cb2a8cc4c708d1545e17086c0a68f1a749a355158a061bc2a89c4bd08d1544626d950f85c24e32a86c69d2969542e22883df093554263cb882caa0f0b8c4585505868e3542a81d0e70af9540608a8231062553fe435885726c153f643b88b4a9f7536c0238194a9f34b3432154f78d3a503aa7ac2e50d8153ce2028646a9e30b7c36054ef85c253b61728b32a9d70b7c98c54e98e7e0ef2a73c69d0e021d3293ac80d24e953962638466a9c7188ca6e52d38e164b4a359c6b329c30b4c12254df8c46191aa6ec4250d65519623a86c2a5a710943384c77a8ca31da6e7cdcf25a5536e0c881950192022a836c4f320d9536634e86be98ef31dc2d18599189931de627859d18ed449e3119126a47b13cc91e51d3a3a61c52a6bd0c70a795356380874ea9a70b84a5a536d8e024db299ed33d0a31109e3c78426a9a316842cd8c9aa99f0b7c1cf54cd8b42166c61754cb88c2126a9f0c5a127c1) (ReplayFast.packedGroup 6 0x30942d28ac0a91b5234970575795ce168457c57558b4a16845705753aea6167c2cd8ab0aea72acc2d48beaaea3129425083df08a24b5a2f7c5e30bde435aa48d4910b4a167c617557b8b4616ac55a549da93a55ec64c53c98d2610349e4574f85525d360658088ae97189c11380bca937526c57b859f1931561e1bb95872c0522c637988b0ae930dbc2d2880cae8f0f9497057458fa60ef2ba1ca7709b6297a44dc0dd02511dee3bd889aae8320ac42e573f83de182a69ec0bf2d1a11d469e573d8352583ab9dc61524a5360e37e8d82ae73320c2a88a62ae6f152c2a78a72ad0b00dcb4257358e1a0d0aa13c425284d5cce380837f06d248c2aa7d54f120154d63819534a3a7187434d91d2a87f0d941ba9059073e0964a1f573186ea5cbe1b29094ae5b0b64b3c55b7ab6e5692b95c221249d5ca61ec858508d95c9e076802cae4b4de42c6428586ce0a12b91d1751b45023e021808eae430bfc187571f8d2608b4998571d8d261912b8dc0cf03e95c662dd84070a4157c6af8802caa7754ec31b567d847659f2b8bc5ed03bd4cb62e3932ca98303740ce94c0ae2b16b42dc8160ae2716f4b4e565180765942b88d609079a001245dc59b09e6185c1f2863108a622eab87c04b0a415c361bf82fb06b95c2e34e8688ae131a44325570781d603bc2c757058b7a149a9d0c4f927415c0e23183dc9e4f017402d8f26ae032f5c1bf8b90adff067c0618792adfb0b3c13951afadfa21d434394ad0d9246bab7ec8e710121b1c3a75111a0b20dd48884f819f023f8c1278fa8aa93171c83090e72a921d32b7dc5bb0a51035e30380d70c1540de37b85a910193ede7db90370c9e41128e2ce071d2a05b474d47c9a38a1b120f1c0bb02e234ec3e481e2addf0c341de448b89165bbab7cc24b048e0cac10a56f781c2471ab7ac21704e50846108865d048d5bce0cf8eceade30af441b56ef897a52fab73c7590b6a5b9ab76c06d14395bae17d835eadd306ec0af56e78ace1842b72c05d00b6387a73cc4af097239e2b71c1371bf55b7e0e187590b6a5b7ab70c43f0c215b7e21f84430c2120a64148786adbb2bd450181d91591531e3aa86109297030c4a54f5b9eb6531ab6dcaa504762bd2b6cc6230cee1912b6bc21105960912b6ac0e90efa04d28a0d1412da700fcb68c0a700a95a56b4a824b01ea02c409a54c3a98606c40c841f9819e07e2b67c3592d9b0bf41a28049062111fe23f828cad971a8c9e396c985ca44eab63c2c924be426ab62c3db0b26163c32396c3879a5392b60c4bb095e17dab5fc04f00a20c7ab5ec6bf26525682b5dc73f054950f635385c90e9917562ea943d0b19560e3aa9582a7871c1c9e156b98b52040428e56b782323542b5acd1f0a8d0f6e375858f0b260f6ca72544186da5102b59c6ef0dc61502b58c11922ed5ab6b568a150a962842b57cb5516ce153450e56ad8aa2153c5a656ab8d464192b54c69d27ee493a964c6a313ba39dc4448373115a4b22b53c6bf258618c2aa6c2fd2a995a96600837f17715a8eb3b8900ad431a748f595a108e21afab3bc3732ced5a7e17e833aad3b4174290569b87160ed2b39c373046a0cea946c87311cd480628285429cef4f1c8d689dc9b0b0d146a8489d86d22032328c6f306d216ac73b4575868a33f2102c69d0df21bcc30e87fb250e375ca5a94d31182231c0d682e505ba0b9c6f388730eee361496886890ca2194ca5884b300a60f1c11d87932ce608140b3834f251a39dc2ba847308b108161ab8205113a4802b3cc61710d221d4b3c8632ac371a74b0d83bb05b252d2879c73121e54fe69fc8686a9af42d4a6b5667809a584a277c48d09dd43a63aa96668afb43a42be52518dea4942b4cc64f201d438638090e1220d5a5e0d7815ead2b085412456938356583ab48c4b717f55a3e2558bfa824f034c0e08126ad1b12c4b45c3c708255a26078909ead0f06ac096568587825a0e28883eaa6f716bc9bd56818b462032b3fd00b0c9e400a9d8c5a32761038e07180dd0a2d59f617d831aa38b471438a567b85f60dd418d5679aa82087412c82a4acef0b641db53f38c2a238c47288e71112220c3bb93f2aceb093c36056738d461bec968861d0d1252c4a5a84b30ca6080c062935aace3199caf253d98b6e4f624eac6ff13a9588609b9670ab071c1cb3354758b665882691c0851a4551b62db9582a7531d649d453cba8da51d2843c695279502f6348908680e702f4039406f817601bab1ec5ad2c7956c62d995b0ac8f1a4cb2347a58b5e1e92999d0c7000904860278120a5631bd49585137809e44da880c19b2201127e0279332893b127c3a1849cace30674b07566f807e444a4d3c5f7134e1d42b36c6f5101959ae17682eb016d59a62ce8806accf158c393566585ca4252b31c21d0c6d360e6c18714a1df167c27981010a2e43bc890566185560aa41758272acbf171c88353df80f24f7aa62c06300c25312b2ec377296d596e03080670945596603180670b25595e098833eabe3579caf8565586ea0e7ab29c6e10dc603eab28c0c7011558eeb1d8c170b4e308a8cac59b232959062d996408ccb1994378564f83de34dab26c4f30a35592e1bb8a1eac9307041c955e3881a578ab23c627044e1912b22c0a727b9590e0d79130ac8348ecade802ca6ef00d49bb55158e1e5452afbc2312bed))))) (q (q (q (ReplayFast.packedGroup 6 0xe52266c45d1c1603d40798cd10caa1ae222ec2691bfa5ebc6fa805101e237bc02d9081094e1a0c22e8e01099a383426784c91c12380c0d38770899b5ea43db445daf5e37d4341933f1bee129c02880f11bde016c84084cb098a13347048e031c1a069c2bb879302ce5eac22e47b79bf6338c6fc468384d237f445884c31c0a3834bd48df91a1e37ea134c0f11bde036c01382690d061edc86584cf0992382470192fd06b612d2865c26901ea03cc66890cb0caa382a865c6b904d11a0e13484c301e237bc0d297af1bea014402d908119ce1a0c70490cb095614e470050cb84d203c46f781a500b64204bd78df500a2130c67380210332129c3f2c0b701a63812341c4ad096e5ee470044c38042066405c88b1016e130c7024269804206647068269017222c405b8e0509825e8a25ac2731bed09a670680f11bde0694bd78df500a2016c84080db0052009c1398df704060d6c25a82690d06380c3f28ce70f6e05642b790b52f451f9607980f1097612e470490cb1c0112d602d908101b61f948d187b72422056425c84b50ade38048638e02af5f5ebcbdd46698cc619a437857bb804e0912840d7c5055a009c12297c52f7638341609080af775f1415680272f76091a332c6610cc95f166fa82b71bee0ab499fc02704e520e625782c12321106e35185ed0342170c70083c1095622c40cc841b106220e4705844d0ba21aa42b7933f1bde453c29f57659bfe38041e084ab00a6019c4588199098e5f1470680191be20344bd9922725020b1c6fa8df71bfa193c0cf97652ed15f1626381992f870b24bd957c185aa5efe0cc9358a39f0b248e7560baf5237e290cc2bb2c15127e24f84128edb1db497c4ccd857a472a458c0c322c106660cc8e010cbf10e47054199af7e381425588b11bda06dc6f7805b0332197c6fa8051036237c406181bd1bfa0af48c8918f016602c420c92190c9a3332458c8b122bf381c2268e0a91634584bdf8e050956197c6fa80510332030c2fa813b22be1ea48c38835107e21443e584132432138c2a985571296078400785a706da464415888b0af7f112c705515f8276197c6fa812b22be5efa888c36522215efe18c8dfca63703048b0c0191be1457e0cc81bd037237b48b091c6a1030c946fe465f8cbe37b405280b100aa0074bd782448cbf197c058915f0489197e98d864d003237c4705865d0cbe3834700908102765ef62268e06a10311146ff8317003237c4bd284b90782030c840841b1bfa20c40dc81c1217e4584b438e08a6370294058915d048d42060cc82c10972127c840805d001e37dc20d864d245537ce18b82449a5f12ac426918f17f520ce1e3841a8033382c21c8e01106637d400c8e0d1be6093c6fd8d2f1bf137ce4a28df2a39706a40278319001a46448c091cb002208f2006c00b001a4c6a454c2ad058a0b1c6fa8dfd04060c6411e87d511515eee32e8e0aaf7338142188e0aaf6f019c7018e0b08963814bdac43923be3802bd9c0d1016d5e9e0b4815eaed3017415c9190a29b0f3c8a651df888a477c06184a9089a381c66097691099333635c8e0c84230ab415782b1056a37dc6fa82111c19049e25b81271c1120ce00c8e0d05a61974123801d2149006634c80191bda20ccbd38df8906711146ff84b917f620cc3b687d31be6333416297b4999b37d415f864f03fe08f46fd8319075a33346fe4019af4a383406781b12f6637e48528019112602d4bdad091075a37ea449d227250237d44498df6af671af470657b180824292bd7c3291bf55eb625c8418ae53131cb944325864a37eabd5c3c7078638042168dfeaf53382cbd3c6bd2f4b112c7024127896212ac7018e0500ce049a73cc589218d228e8c784189127382c2228dff0872112c7008e790c9e0f0445184451bfe017415f80510c9e224c25c83c1062e1a046f88dfb19c637f4225841b2ec63812bd1c74b1c11195632c865480f301e40cb49fb93f627fc2a58a06af430c3c6a8979f80920472bcec54f0aa23202bcdcbf50a9a301a9edd3db18895e66bcb8b8f06fe2f52bcbc37906ee2dfab80d70106f20ddc5c0562fac5e2c241bf8b1aaf2b2e341bf8bd2ad5f5ab4b57579382665e463878540abf316ccafc578f8b7e126abc6ccb30a9a324a095c19d025544de02e9136af170134207535786da16949ab5789a2aa127cbc3c0130825160e0dd858322c9592eb258a20a4870ddc1bc8b7c82a703843c1877f0f0a461c05087cd0ec6490c0a957858b5216ac629578386ee5cba8d9c5a323654616030806323095e0626d85fcaeff1a44bbf51c589e643960808516a0b3417c872905892fb019c030806500c601b472a8e1f08a605344be4e2b9c564712bbfc5bb080e596a4e1c4012741268e4e189a30b3226824e1c59d0b46270abbec56727115dee39b9779903a580a012d26100c200940108019004604742d99634aeef1d04a625137857244dabbac7310b5a1d12977c6f525dd5dce34a908aaee31b8c376866aabeb0a1412f95f50fd15dbe2b3912c8ee31dc4b46576d815a02ac1c9576b8b4a0da40e994aaaed3463cb4657678d220ff4b2d5765a31e106abb1c8352dfd16562808594aec31a74a69575f8dc60c3abaec6910c854d262dd8407269202f2badc5ab10195ba6b748ab50b422ac2b74c5a50b522fb26a2c0290a0e3514b74858caeb3) (q (ReplayFast.packedGroup 6 0x4c40164ded83960e8440e85ab0e6d373e0e592f49b7f10949864d61aa7a1b02687c36d06ca2aca67cc42519c7158429f4cd18b32373c2fb86d11b7d29565b384db1691234625e848d08d122c6b9b97388633019c26391ee84ef0c647328e3f04ee396a454c73f076d07ee27481fa913306bcb8d4893837644c2446ca5514b2152c52f47e78c2a5a9a3f2c4fb0df245dc293854907be52323eac4f92e31147e1fc840d0a3e575a3dcc301021e45423dbc6930c911e9e36f86e11b5d1db61ef84511a451a0e12f82fb06fe0d9c1ae465fabfa0dfc0a3905521ed19761bc94ce8cab0c4c300c3df2cc513361b5966c898708ac08d831289835d5c2d485a5190d12d6a6894c9190d129e3a0873f0936128c066808688bb1bdca81441b8d2a4a7a1e4c6ed0dbe0cea1d5c69b0c3a57d21d3c4ad035a20da049c0c101250c96b25837906fe28ca18cc3191f8609f47bd4319850609ec7ba42cf8e82065a165c48d233a007ca194269818633e2108c2092299077e34a8d588333085412340198032382a049c2b5232100660ef81991bf208442258e05116200646f880931bda5ef40e8c4ab033a04ec0e8800f2f11074609d8268833300646f897b70332074470641998896381400c8df10332197c1658e0123be380a0e8c4451bfe112c70280191be210e4700841b23be3824bb28e0281275e9400c8df1012606640e881a1033638246f785391c02477c70185892261074600c8df1033207446fc80d12f6e0c6416582cf1c1a38242638892863300646f897b51c050b3e0e88df9003237c4bdb81990596383421c84451bfe006420d8df085971324be141d183a2077e21c8e0083a307442228dfe83a312ac10880191be222c41e081df0a5a38242f681d083bf0f0400c8df1095608444588e070bea07466fd8053003237c404981991ac237f4209839d1062463c3e6919103be016c0e84269833a127a126c4ab11a10746bd38dee82b3196c35a41278342484a07bc0d9239d024e014865f1c02049c6f78093094e12dc25884ab1c12380c702858908ca13a492a4093a2c2024c1e481591c120c941348ded2102036c0ce824c812703dc6fa865f1c0209a46f6908101260b2c706864f239637f4163960a812702d407b8df502b2382432f8e0104d237b406d809311624c6c7028df903a20b24161812d1c1a37dc3d3864f0ed90b2e07b8df504d237b484080db05aa0b3c6fe8df703520c6494c40f78596049c6f780f901ee334438583aa85970e9c1658df700ba42041628df9263609a46f682d11bfa06a406d802709990e9e0938def01f200a400d8021004e33441228247074e57821d5c6f1074f195c705438d8bc2138a192c021033202e445880b7098238120acc02702b237d41c682d11be605646fa838d05a209a46f681ab2102036c192918100ba1c5c6fb4325804e0c921c6c1591bea009c1c683a7263637e41628325864a193412343a79bfa036c1348ded071a5a1c8c381591bea06ac027908123025da46fb82cb07910e360ac8df5062e09a432f85c3024e37bc07c8027268a09220acc2691bda056418c83ab1bf905660ac8df90cbe38041c68e0d0c9e0e9c1348ded0356420406d8325001a46021d5c1591bf2197c700838d1c1a193c1d38199062e19721d3c2691bda036c16182c71bee37f418c86832d0d0e360ac8df904d237b40d5908101b6066416484c3079246041d38317063237c46fe83ab07190f26013805d09690e9e0ac8df90592130c1348ded0356420406d915523025b8c18b83192f8237f20acc2691bda06ac84080db263600646f897a91c1a0564126d1550276457a0acc02700ba5bf46fb4127849a37f41d38df902b2197c7008127049a37f41d38df902b2066492e805b04d237b40d183a71bf24c6c3db424d874e09346fc43a788ba383401081990592130cbd9845d1c1a09a46f681a300b6197c700804f2102129c26487931c0620d4b45424d82b24c6c1268df504d237b41e4865f1c0200840cc84a709561f920acd31b08ba38341268df504d2051cb298ded0346197c70080db03320b541678dfd1bee0c641ad83a70f72056425b84ab0ade382470291c90a0a180222ed60b08ba197c700824d1bea193c1348ded058622a46fb445d8cbe38041268df50c9e09a46f6819908ba195498d83251bf20c646fe865da6b237ea32ad60b04d237b41268df50caa37ec18c8dfd08ba5efa32ac65f0faa380222ec65f1c0212e41268df50c9e09a46f681a300b6420406d831723020c9632f8e0104d237b406d8021033202e445880b71c0a130425e8e09111a380a126c027064a093498d936b1bf109360a38325049a009c22e87b8849b197c7008269004e12e470682d3049a0c1428280fa864b009c32a82d1064a091232ace0b0caa22c4bd246558c9a37f4705865d0caa197c7008e0d0fab12e43dcc2691bda016c0d187b781b642048c046558cbe380470684b904d237b40d1805b009e420406d8029004e0c5c32a8df926360914b6b92110f2602d46fb9183106a0d6c0ac856f08da20cc701477181ee03e433441d184d237b4010819903a203646fe9227063237d2341c7d525f1195616280271be513368c0845d862e09221d3c7b904ce1f9c101831911320b7c3f0426984d2006cb6842698042066422e80b704d237f42668e0d2f5237e46fd8327074e) (ReplayFast.packedGroup 6 0x3c4e7fd81d11ff9355e21691a71ec210fc7b384ab1aae00fc10487d3228201549498f4d062e028c05380b91c7244f402c870d3006036c18280e901d603bc76a8f130cca068c7b682b52301600e185914cafff5ffc104803f06b2090c3e99293300309cc15357ffa70e10b495d57fd8e2e0a9abfdc32922815bce38693870c460f54b934f3d9eda3d843278f3ca3a716b43aa85010e0e174c06bc0d70a813c3630881b50c0d3b4e37d91d2856f080c15b82649d973b2c0d1819d03523c32765cecb033606947694ecbade63b2abfcc67d27855fde3d8839106755fd633c9386afe7132423357f18a1203ea9dac0652769049e25480c3024e341abf7c4710d0d418e82f9063281d5c9e01e9726afdb14042a05447a88e16a42d38adaafd70dbc58f57e99fae3a1413d8ffa916f037c0b788b6afcf32fc18a57e5afca063aafdc3f12bf55f96984914ea873169c1f294391bf149f60dd84c7226600a493e57e38dc61bb433657e18dfe171c3a850ef839a153487757df8dea2272addc25906c133b61ba8ced2b7542de37a90b6a0d71ff4904835f0db241aa8fcc37523f15f7626d86c4a23b447489057db8a964992becc67926615f5e1bb97d29eff3dfc7f0824f1f495f5630e9534af271764bc957d38742340e68187faafa31a7492d40d78c1606c406b54f9ac8e53e2be7c5a9029a13cc2bec57d2dd55f362a296070a85443e1bc910e92b325641bb837f153901ae23a806a927f13e449f406b895201aa06bc0d703e6182aa21c5a528855f2e07d9374ac5b0ddc40591b1237e1b4cb1657c997c2169455742f585ea0a8abe3c1d328815f163518e02af870764b0157c183a6580abdfd75906ee5ba2bdec6ed03315d66bac85a90b422b12bddcbdd0a962f82627c54f189d5ee661486ab18555ede0ec81cb15695ed62e1811f21c10af6324842b0c890ae615e82b91f2546568ca8c3d15ee072c53a57b38dc6150abd7c52d2f5734a448f4d19ac7a174c68c5697ad2e1822bd4c37f220d361e2d78d86a38b166c8e252c78dfe4b1a0e8c0c303a104ae09d812a9a8b118c6a245d58b5a1752adec0272b7936ae3488daaa64b12c499256878eb25a1a0efc5b703bd5e9e34a90f2a2170a548854cdd807e0d6206cc0d919b913be25e84eeaf4b04e4b4951098aba44229ecc75527b1396e0c58e5aadcb0164b72514f836e453a9b7c70f26dd56f600d95bcac5b0d94b1655fb8b6257ea971c73125c5357e2d18d5eaa8b1784aa2523d8b3648f2bd1c0c91a814d8e0649362a227012488956f783465bda8c9c1b923255e462c490b4af1f16dc34884e907fa126aa4ac75729295c8e22584451a61508e168824a91bf237c31b5195a32a07340ec8acaa32b508c52848b38b460f942a5972290fb154443e91188af7203c8ca886f116615eabc0c5f70af6134c228978ea6af074c9ab57798b465e02bb4c2d909a61b12bb2c7070abe1c9ababc7f506355d06317867e8ee70dfc3b9567d8e0659f2b7ec20b2df95cfe2e389a6ae7316f49d0573782020512b92c11f0a8d5c6e33d92c0a5434a84673531583a64c522fcc1d90a9a17e2b8cc241043546a669382e52352239ab84c2f911715b8e37f86a327e64fd26d8c6f71b6127a63ac85b913d235528e6d1cd0e29438e2dc90e2a82b1c2c2129414ad9b1a8c94354698396580a86ac5a728d11b0e3a790d50d855a9e212870b09f214f2b45c1011bbd5a1e2dc973e9b0f1e942458d86acc71a8cb29c6152a69592e1b78806ac170db44034427884e24fa98acd27262a5102afcc677264157d634e86a3197557863858542abbf0d0409a52c78c3a4b1aac4c1a1033e43da2eec5dd2bf141de1b7806d0b5641dc1464e0785c2381aa9ec62b04e554c611695cca7ef1a749fb92e0a5574aac35f55278d461f9aa81d5df200d109e30384270c1553ce2a180e92b49534635193c7251a194a0ccc33d067e0b440cc4d6f858e0bcc0528d6e86b73e4c1ad8f9aa9930d1c67e549586960c3c371872aa7ab4f54443543386964abaa09c6151bf14d9617e9526a6b31694546534586fe2caa99fc2fb11714c6e45788832a694c363ab834b237920a601a83eb105201c20a1c04f02854bf61bb94870e3243dc46585e72ef10f261e4866ca5eb169c8d852d9861a0cfa94fc19d03b94a6609e88d6a4bb1d5cac4522787fa5c228f2d79125b204c48f24aad955a2a241b28a86955b0dac1b38aaca4270dbc1b68b32a3eb0dbc1b48b2a82bf057c0b281bb0b1947be70b8ef6a3bf0074013811c99a7029c66951cf822a043c9ba51cb819202328e4d4e7235b46b497048618d3a550204ac55310ba218441587cb0826027c04a81dca33b12dc2f584132e82154a086c511021922ce23888b2926b04f44a5893511ad465e02480450329458612f9026a2bf0f94a9850cb81de504a3bdd67d0ef654d2840c68924b20d7282ac2fd1f8758fca4a4f75ae4a48e2748cd9b045a1eda6eac3691baa44820b0c0eb02c1396e0648e3f8086022228fc22d0e86147c8cb83129c1b57acb0486f083bf1b740ef4e0b8a9635d2704c027003608ca703c6a327064e62702c3691ae9380e26d86be9c030dd40e58d829bff1c5417291f49bfb57ac1894dfb9d22191a6fcc3e50c61102620493649bef188c33c94f29beb5b342ba4df3845637c608a83129bdf0bf41878d810456))) (q (ReplayFast.packedGroup 6 0x1f4c94997fc80d700fc68483590cca355c104830701ce047c6e581530fa6450402a9293014620cc03588a31bc101ae01f820901ce355c4a2917d0cae0c1c09684370fa645049498055014602941ac883307ae02e405482430e1a0c5c13a877108461984a9e841700f2344c2e1866900d643da092c05d00b2017c72a406b825601ac71c839d026e0844726406b8352013c01881251e9a0acc0358f648cd33ad4754839d1d39108e41c876287af036c66441539b9600fc68483590cca04b426986571aae45f407380e50412113c335815301ba038474a415381ca195c09684d3089e00fc1048d57128a0c1c8be8423083e58243348dc30a8a19acb38827501ce0f5c08f8ecb1a6638340a98f2f1ce23d647598031026e22da0a9ce0d1c5634546f28dd31ed63b1c7448f3502a601ba68ace0d1c56047c75e8f3120663d8c73f81531a29383605f80c31c6d379602f82c1095e013c8c8918706f24bda6e1c33100ce46146e18f688cd7108c031866a9b97039432b812d09a61524ab44d09825a134c07286572ad200fc21b914100aa090c6e597f499bb159c2da85288ccb04b46ab80e50cae0c1c8be80e7007e450438687d300aa4a4c05180a901721994b04841f0665199610484d3023e342412183170cd24154332844f01b615243b8912b02563372684c6e70dd6378266ec5c321ee34240d482c10d3a26648c047a9a0ba149a20bc0e50e864a2c95d8cdc825b00fc02a80d30146450438683171aae08240728657060e251432680e7084a0ccc6f0862326ea0d647b380db033a04b43d488351bca3adc20b8eb89bcb09d401f805501a6450418b9293024a3a1232bcd57007e082433c865706b20c1c8a087d300aa4a4c05188331bc35454af84dd39ed604dc76347638ec644c26abc31105fa450269eccad19724b7c6504939a03a40847389367204920e639886f106631424283802c81cf00fc10487d32282015494980a3014e44f438680e72ff60cc441c86790cae0d6418888332abe5c9a41cd14106625fec01f8055014e44f438680a304120c44074802d084a0cccaaf40e7a28200fc02a80a7227a039c331c67b06430d1c9e140e7a52600fc02a87d32282028c05380a9227a198c8be883901ce1c34104866b06660c843b8c20907b209cc233940306b21a5415343d987b258fa335c41f2c121dc2190c0e72282198c1a28839064245f401f8055014e44f406980a325261f4c0728209043a1274002866b0ee2113c2a4955f005a03e4ae891270c2634f449c8c209a7b24e4a1d8c1a8ee3107c3b8802c9993557c01640e7807e0154053919f01cd24e61728ee881cf00fc02a80a3014e44f48a0866306420c3445188390e1a034c07280e72ad1228e37597ca907345043318321007e0154053913d0e1a034c05480a525261f4c4a28209089a10e433c865706b220cc37898010e7e1d0c308853f0a02177a419c73b2ff91d8e01480f91c1919ae70b91ef0cd63852331c66322820bf48a0803f00aa029c89e870d01460cf43b1937501d60c423b1c03f00aa44e48a080a7227a1c3405182090ec61bc2331c03f00aa029c8cf86628ec7432c1884663891e450401f8055014e44f438687d301ca5fd41ac827505fa354419e89392abe198a335c47d1dfd198e8a0803f00aa029c89e870d01a602e405480a325261f4c4a282092e4e195c77d8f051dd2386476a8ed11e123bf43318035033612bc15a93f08cc711bc70b84671dee11f470a448fa28200fc02a80a7227a1c3405187d30412198c20f95e7067a24e4b93831088331a540fd40e5888a039219bc03102e234f2199c055014e1b948cf866a83a30de41b683d0825712ac25784a9207104a601f833281cb10fc09480e51e0a10fcbfd901481cb039416991d481cb00fc10480e50fa60cdc216812b025207449c88419085a5dc41884419a72219341048245055a450c2558053128a5fec76a8f031dea017cbb18832866f082401f83cd253a1064b6b8245016a0cdc1ac84670922123c1534337879a0cda20cc209007e03960728332866f0ff423341d19dfa5fec8074129a282074421f8129128a3d9a094c209007e04a4199d6d1048d08460d491368253193410881290f5220d41994129862e07440958443128a3a747b480dd027204a2108c1d1085a25147b041d1887e10b4221821103a25b4c89e91d501c90cce255841881cb1c340958443085a00fc9c397ff0cd60d643a186950dd618a407241d18186067402782092dae3324122914327220ab4169864d066e074481f8fd9205a413c255805d114620e20e8c0c3033a013c2fa81d11fa6408c820805d073a12bc8b4933484230674095842d087e0824761903d026e037410896d7199209147eb8ffb055a0b4c02e80c122aa12e48254211887e04ac76183170fa64a4c742812504ea1ec4bf4412b888610b4108811f025603bc01f8055014e578489e412b8422450418b8d57088610b421f82092cce0ccc3988de51bc2374c0029617027612acb02864d02550cce8a0803f06660152095c419106242fc09587631e65370e03080631d0e410c799847502da245a19bcf131fed0cce10480a3014e6014c014211a282601c1088ef522fa3baa108c333231603a419883371b86028c1085807a2820dccc03918b01d20cc419b80a301525c441085807861a3baac02c70d2279) (q (ReplayFast.packedGroup 6 0x51deaa294770b362d5ac03c3f72eb9601615482a5019638fabf4d22b2fd1600e076811cb00301140248196afff00b46cd9514ac834b8c3139640a62f4c5c48055e18e7e5782bfec6931ab1514e68d943128a55bceb798c650b4e320abfdd1a70c2213b48c557f58ac2346c2ea8466ab971a4cae557f18aba442489a81132f115dc63129770a9f31a4ca7c57ef814e3502bf4c247058a0a9206ac0d505e55f3e2cf85ab18b95e4e27c855b2f255f2eb6e81cb03a629ca466c1b911995ece38784f92c855e26849862526c95dc63139568a1bb4374076576998d62d0c63686ab0c3a1a2412f8be2ae5b0dac1b68a92ae4f169c56b570f966a0d9c5ea56f38b42168c6294bd7966e0d9c5eb55d1a1ba5742b0eca710a962982ae7c3f32b9d2ab6556961d06d20dbc58d56df8056007c11956d38b5631429bdd37b098e3dd2b68c5a719014b6e0f285b302b64b6a2eec5010bb95ade386968b85fa0d142ba96cf06753dd627d85af1ee959c60f58190a0a7130c82956438de21cf4291563f86da5d6a1ffc46b07fe020ca12562d86d62c8ab13c6eb0c52148cab4c11b2ad158761b68aac97ef166c2d08bf6ac0f3bec0cb55f1aeb659a456e55edae1e148aaf0c7430c2105960758164ab670d14b5b556f826204aaa29c5d328a555a6089802caabf0b7c8f855418b52166c57543c98e1a0b1c16483c8aa570574bf854fd8b46168462854c386624152a60c901188552be1c580b6a8af0b8cbc1544baeaa16a4579541186da40da281c5032af14fc6075811ca78b11ec95c53bf83de16e43ac86f91da218441b984d3236e0b643e453adacd646da9c3c69d1c05122626d8488a6ab153cb45506b826e530249fc36906fe597c2e3814d20d6238a0bdd1710ab624fc07e817aa66b08ac016442789f216d4213532387be4bde2ad893e884f45c42ad8426a5671cc42d68d58a5470dbcb36417badbe05ea94ec5b70c214a5e1b3966ca01f04648079388a51702142df8192a3df0dfc83091bf220e170c8f796eaa4a7171c99151f9a21e47e42e191ef828e4dea8f6c14d0b3e4a5a8f0d00f0a45422e3ad908aa3ab04642de956ea377171c9d851b78eb247828d7c699284d46862d49294a33f051cb13518585ca5572448c69d1121460644888e6a2db166c94a49e983de49b44f496869da33b4499b4f618b7e3d828b4c21704e1450e37a92528fbf1f7c9cc51418b4a46e2433c8670b0144de44388652a8144ae1ef91eca24713e4abc50f78a4e383427f84fd04560894016506f815202cc0f94efd9dfa0652829c22520b9410ebb48d30a0730b646e55033854a33c415450159a3e530a807c1190dde414a806d1df06250236065808c9fef08849cc82df0fbd3f666f388949faf0b947e9c36d03960e926f6c36d1bd93dae39a95989ecb1a544bb48b38b4e0f9445986cf0da24a8c3184da3a1aa368a7b1c3df282217f26dcc54f1b713d860428d23032a1144a574dad829a47146d696ea882f105c927414f806e053a79ac695010a0aa2448c7772e5a1b0220bc41711213cce10e94c89e630d9cb0e4f13a2f20a9a782c4532375054610e9494829f053c0a887609b7343546dc47e789b60f943f34f0385ca358277fd4fd1c053bf6b2181969df70454af64ef781aa4efa775c3c107d51d9e34887669dd340347d2864f202d3b563ac91a09da3170cb434e0d9c1a0c4a765c1191afe1bbcb824ec7823235fc37785229d870da4be74ebd81fa361226ec4dd0ec13ae611d936c86fb0bec11c837d063538de71b83129d6f153c08094389d3b1bec9f14e958df646e2743c6f924e53a1637797b29c9b15b48914e398f86060271bc6ef271138d62e191189c4f16bc8b64e198956104a70bc5a128ad383637785269bcb2224970447388e646ea6e9c1190cd1372e04286950555370e9aa83a29aaf046495997049a2f5b24a074d1589a61f22689c5b5275934262cf889c999307acad94a9b8b4a35d24cbc36706d22a6245bc6ed0dc61ba437786712a565dc2419c04d1a2d1dc6583836f15351d8e1fe975c8cd719f4200856b0e4e1cfc3a089968cd316f429446658d361986bf786be8caf1b7c370856b1b5d161631382090c89127e8db95a0891f123c0b7816d1d31123e00c816b1c69108e03193c4882f1fc414243338eb2182a121cca10b8e32b2108d789001e127a0d4c19d03523d5a0a9c05900be389a096c585098e581a093c06320de20e40b040e78bda049a072c69d235d01ae035830d228200fc02a80a3025a039c08f820901ca10e409540e5807e0154069812d01ce047c0728209089e59c4247412d807e0824035914100aa029c89e844d061610dc3e9870d066604b41ac92932ffa00fc03591a722820154053913d06160c343e9870d01ce047c19e873f077a2382096c0a3089a183cb79412b8e1e150c99786e702531bbc6f0406b841204a40358d85228101ae8a08d570412039432b87d300d604b42698307128a039c08f803f043a1c34121834700aa4a4c0518425089e0ccc0a98de10ac21bac31188a32a7a44ac1ac8147082e170c095807904222be426d8ada842358cc1088acd185a2f6c6108c4518960da4a25421187ae0db4b16821087af1bd437b8c8c84232fa45fa8c0d2896304a0a9cd57041203943e98307007e41743d486f12a7a105a035c06b007e34241ac812b8d2a) (ReplayFast.packedGroup 6 0x30cb8b4499abc64a2424c54e38cf2538ac0ad28930915e4ebc998149b7f19e46df50e38eb2438a291d2890a453b1e2de8ec68caf19f432b4d458b623512adec0292b79585639e9614b00f1894c03415380b6054a1ebc6f307ad62ee15598b98f220aa2bc0c5992f0150662d094189b1316846c4477b8e061dea705c5a11c155e8617e97a0821b00dc086400d812e0032134c1a104d133062558cc0ae2f0684b8b451fa496147a748d24b1d2157deafb9838ab473cd4ad18d22b16f2b1c50081d915e562d61b78b52b167012c66257ebb1660da4bf558b395620d9c54658afb15e0dbc1b38abab1630da454258af96520da454b523f911e1b4491f58ad86d60d9450558abb1562cbc1b38bceb1570dac1b28b1eb14b62941b6836513e962a64fb836f1419484e9098ac49ec70d9439a8c05312a2904459917503b23d8c5f358a796ea0da454e58a593ee0da451958a3958a0da45e955e3a512578ac50d89f16720d9c5ec589f86d60d94594589db13a2afc1b78b2cb13b0dac1b68a8ab137626c59c836f1595626e1b5836d152d6266c358da313cd625e60f836517cd62565f98365185561aec358bcd06d22afac49d89117b20da4565589186da0d9455d586b86da0d94557549995b2368c5724d158d2a020c02582ab094a0b6468a5493839651029bdcd1b286261aa7bad49929250a2e7ba846701660a2c9bd440f8096103ac47c7fb1122231ac46c70b084a13e42ae95a4b1175df49485883874a620c1cf5829b0522cb2c41d883064918063008d56b1131bcc30b91eb0a1a1fcac43d289310b3b2cc228d7eaaf31cc491d85012af1418e64285a515c9373e1bc906320b62a5c6e78a1ab107072c4ac5881b10216a42cd8aa2b1032e8c2cf8aa0b0ff2e9c2d08bb8a94f2d842d08b4ea8df51bca534e01a4e22ee2293c2ff0b2e1024ab4852707be3802204c2ff2ad21024af5587d86ee4f42c3dd47730f651bc12f8bf6b0f7529c12f957d97d616645f65479a8f21684abe5879aa7e3202a53d4a719095a8e34e88ad11c65a8c3605063aaba1af48315877955216a45d554c1af325302c3ac5a514b161ce12c821ab047608c577859d15b1608e2cf85ab18bd5296a5298230b56319abbec40307e655a482e977c9c031c644608889290e6094a40948325c25294c118a751c023012294c7a50b2e268c27ec52109fa14a2c38c4250e1613e4a7990da89fb13f4ab44415882a113aba2c9452e8936ee39a8dbab0df062c1514f6187be3d82c36d5bf1201618ec318ab706de2c92c31c36706d22a4ac27d84f156e0db45ea584f86ca0da45634a7194e21694500570394f653dc52646298c52107c1f885072e0560762b09862b0131a7483152db814a4b6aa70cdbf29c2538ab68cd1f309d4e262e1944ea01f16f4b68449982323b2cb828231303901e62b385bd0232403c763938919ba1d640f7964f0dce60243a28079093161ae2e9949e85ef0a6c17b443ba75210ecb434daf880214946d786252ad155162da98429b0f174c68d8d872a8a119ac34c4f90aba1c2c21295b729e60c422eac5670f4a257427d85d530360fcc23356a78aba5a9ac33c13f0b8613c408f98658e16336abd7c5b12f5d37de1188df6b02722dc20f95eab01f604c2d5980eb0c714042e9944eb0b361642a58551144961862cf8c4cb02360442d085a915e9604664185a515c55e162cc8ad2ae4f6044bc29726a3b3476457285a715b147662d485ab18a90b4ea718dbf05a64762c2fcb9d0b562a9a8f6c36923d961760e685fc8d671094b2386230d6636fac2dca010b56296abf1ca2b06f22932b87c55d21b54bfe37786e325fe5f8a5ebcbd706d60d9459344298a8210a42a35471a8e231442ce8c788be317c4b87582f9872168461356d3b05e5b4ab2ad10f2eb25954b7458599452153c5d256d1823255b2934c4f324d153f6a7e96d118c5615e614854f149d5b4eb698ae0b0235e14571572dae5a60445634a95b0ae2a541b48b26b0af0dbc1b38ab8b0ab615454a836b159161561b6836f166d614e5dd854b17515876bce961cb0a3140448f858d1a52613ea18853eb09b16f4c21584b86ce2f4ac24c1191aae611e188984588060fccaf558438e1610942ae84f929e655b2c16d82d144161062d38b86b07b60f45cd85a7174960fe5de85a1175560f62d185a1172d527e2ee85012b62527ac1dc367141956de37795b6b0730c3c18a81152bd560de77d8312b06b3becaf58310b04b60942d285ab17355116a2285a90b4e2afac19ca250b5227cac18ca9d0b522e22887d10f174a1694550582f8b52169c56a582bb0562cba974d2e9144560b65288a0d0d0628cac15cbcf0d0630aac14cbcd0d06307abcfc30f2f3e0c42c13c54f15bd5e7e704979ea01b0bfc80646718e1610949978670b04b2a7c2d18aa4b047529457b5755aeaa2e5c2d58aa0aeab16a42d38a9e9b7f1c2c6df544baeaa512c64058218ace2572a44c5ab2911607e2e98426b03b08a482e45238b7a0464b1c8ec70a4613fc849581b9eea45dac0cc80b20c2349c1bc85eb07a1605e1fc82ff2ad160562ec8426973316ac2cf8b98b0272bac2ce8ad4b0230dbc59a580f8b3e316ac06c6f90e9d43ce34890f2b0170de44805809a1c6125cb27545f974616745cb510f8b52517a2f8c36506d62c922f1c5e30be2443aaa2d06f0c11)))) (q (q (ReplayFast.packedGroup 6 0x222462192b90442635c31983df187a1b5497b8c2b0b524392204c1410dfa1c4c465881d002e1024c4885270c030dd48fd45279fae2aea204c1410dfa1c4c4608855002e1c441a68acb31262f642048c2b0b52040428e83df262249ac62144098dfa1c4c45f88c115961bcc68491ef1869050637e87131196207400b84090282627c8c2414188121bf438988cb103a230442a87fd002e1c441a685270d26492c0a0822d2a624c44afb943f01fa0f7c1fb8bf317ce169c28e45278812149c37e8713119620748c24527802e102437e87130e220d341b298150a4e302c00b9895010a1a541b28735119221dc460917507be07ec7b145278e220d3400b981508120d9460580170dfa1c4c460852721aa625a293c0173129102637e80170e220d342048b390a4e30ac17898cf0e220d3417085611fc1149e0a088328813005c4cd86fd0e26230442a8711069a149c20481412a624c44afb8c2b01fa0f7c1fb851d0b4e307a204c6fd0e2623044448c43081230ac7058c3d17b20e3c1bf8561200d149e37e80170e220d342938c43028208b46dd8c2a8a4f1cd400b86fd0e26231c3bb88c111121c441a68409185643548ba8c1f07be1a54042904303f6087461e86330daa5062204c6012ba5005e34f8409002e5d8458444098d3e149c00b8711069a1bcc4a98a9d0e32230444486a1061e629c5ba94872eb634245c38b8b1a8a1024c1846a1843a08b49278b8e8a4f149c34fc2e52b2d149e00b8711069a254c38c852711822e3c42a81412a624c44afb8b8901fa0f7c1fb98410a39149e30b8711069a1c64a1d88c1043a22246f395cd2ba64b8407e8b8907be50e4c6a441f839a2cca109c5b51385071e0e383a2802f005c37e8713118e21cc3889537318a19e46df94e1042608a4ac543f99b963bdc79a43dd8cf21aca17cc711069a05066ab928907f257da00bc01705f20504c0486fd158e309c2d4984f2371050617c814130121bf438988c710e65514a9b8c4085f30be437e871311822224927821d002e0504465881d0e220d3420f852707b9107e17c86fd0e262304444924f043a005c0a08711069a08842938d750b2e511420f98db0b522cba20fc711083e5732293c711155a6264ae685b7083f345466243dd85ca620a17cc1410dfa1c4c460888926464b8200bd809002e1bf438988bf20c2530200bc6fd0e26230444492e107be493c10e86170282379c45f8711069a1bccae9830f05f21b8c1108017101a622459795a326f658ea00bc6fd0e262304444924f043a1c441a695d3061e0be446388732a6e087c17f86ed0dc61bbcae686fd0e2623043798617117222fc87e96bf01fa222492792e100720f7c6f3801713162f3c6148efb083e0f7422895a11ab61a641a783c5a25219d20a0c6fd0e26230444488c30de624c40a083c50a4e493c5008a712c15149ec52927120be27d42d28a3a878b27dcc528a9a82831c441a6893103ee05041e287110dfa1c4c465881d11921eb446387771182379c444924f25c235a410f821d0446149c172938d1fa61b04350869f157259549384ab986ca279cae697b7156a0f8c07e84e1024204fa293c711069a1bf438988c11112493c465881d118e21cc17295371fa6149c82f97b70749149e1b2986915710506388834d126207dc0a083c5a3a63d4c2268f5082831c441a689310dfa1c4c4608889249e08740a0975923722ab4c4c95cd201a1a54662804331750506388834d12621bf438988c11112493c111821f1bce35a4970861702821c44444924f043a1bcc40694832922498427d8d450a4e562a0a0c21d0dfa1c4c46488770f5a231c3bb88c10e221bccc5195cd061e03f417c88b9078a0504661986a8283380cbbc86a10d3e075c090814092636024388834d0dfa60546c48931305e630a498d8150dfa1c4c4638873118222243798617249e519c10e98d912622cbc58d98392a6e4cfc59b84f30c5254ba6c4c711069a605437e87131cd630e46138d892596306a6c4cc390e22021434a8d8909e6632c61852cb8dfa1c4c4638777270d39ae388834d302a1bf438988bf21fa23046f388890de6185c927821f291a0874111958b2b9a0be407e96bf1172005c7358c24802f1c4c460888925c20f146f38d69118e1ddc42a926509ea005c0b3869d2d7939ae4638777270e305208bc55b25ee1f54965982900da39aa088c1170222366ab09cd312c26106a419d5d3023220cc6ab505fa0be232c40e88bf21fa1bf41ba967b049e0e7ac6dc221151163661108b2f1b462cb2c6bc5a5290d410e8218dcab1ab568c5c34dcf8dfa1c4c465881d118e1ddc6e758d39602524c53f58d198aa168c64258cf987a1684c5091b8a933526457e50dda1ba0472c66cc0b1b462f9a7b1cf631815632e3ad97a6b1932cbc6149161179d631e37195b6b18b5c049e858c38be246e2c60c36506d62c72c5fcb2d06ce2f3254dca9b149562f634d8e02b16f1b8cadb841d2bd5612650b9341147957be92586932bdd36ee18a931101fa0f7c6dd55ef8c8a1bb4af74cd399a6351aa46d07b0c2e5234bc2c21d07be568aaf7d5012bdd5c5e3d28a2694b3072c52c40bd817a5dfcbb89348a8535e1456853bda5aa3a443db86ed0985474ec5b9429277a30e2204c6ef08110f2616283c89167152c45940998ac6474a006c099001933060618cc0abc7) (q (ReplayFast.packedGroup 6 0x99617c80170a9e09941ee8c2b0fc62b921eec265002e154417c83dd0a4e4bdc1ef85b50dfa1c54465881d2a8a270cc6992e729262bf2293c6fd0e2a232c40e919528822bda1eec2f9187a55142da92f7188e270c1ef83dc84cb005c2a782f9133630ac1328bf287bb4b9c62142f9802e0be41ee8a210a4e15c4515865f13e660cc3fc465f944a616438885490cbe4a542cd85a7144e288cb1e85d309d236ac0c286088cbf28841b5869f141115c61ee82f9002e149c5128a210ae227cc1b695a88ae30f7417c80170a4e289451086f90c2e47ac38a95a920fa0f7c1f288c106d608745118de72b462822293c2f907ba288400b85490a4e1f5451188b913e60db4743452785f20f7451080170a9228ac41989f306da1be48f591b907be167cb8b43dd85f2005c2a4854f07ba149c5c4985915420db494a98810ba61404a2785711751149e1ee80170aa20be42a485270cbe084c35047f986da4a52350c7d5154a60941b6840130e246e437d8bba8cbf084c5c6452787ba005c2a882f90a92197c29392f707be1bcc66186f90e2a47ac4608aa72c7e2e72293cbb9154a149c1b68597216e46e41ef86fb30e22eea32fcb8d171e4bdc661954507be0fcc5c395d51b0e3c145c543dd802e153c17c85490e220f744cd98590cbe1a843fd88c30de64a542b88ba90e16500c9bd8b972cd22e8a2b8c7fb117e41844608de70d564b44a35928708a215c468d942e8d430dac34f8b0c8cbf0be43fd88c70eee23046f388890df22e9c30b91eb249e087432f92950d42519c58646a187be568c5cb847b29b1197e1b28b788a4f2ee4c2193a12b2a2eea1eecb892e721be41ef840123d62e3a17cc52707ba1bf432f8715117e232c830881d05f21a8419294ce8d43503c34c86ab29c6286217cc01707ba149c32f86fd0e2a23043fe888905f21a841b592710a1e4b84c2446a1942e62b4ad442f987ba0be4293865f0dfa1c5446087fd14224d0451b465f8a4e0f743fd88c10ffa60b2293c65f002e153c17c83dd0dfa1c5446087fd30550be61ee85270d420be43fc89fd24e2165c4e147f985f21a8429383dd0dfa005c4fb98a90a921f549398a4485f30be4350c52707ba1bf400b85490d421c5446088bf1112418427c91d513f2254c3fc49f993fa1bf44fc927093fb0db41b589f093f31c5446188c10de6616c8f583df0f4a27e4bad859f14ad27e64fe966913f1266e00b88b98a9220ce38884088d43149c1ee8a0d2aee2932293c3dd002e154429386a1042610044e197390b2e49c41b6836b15211a8629380170aa20f7437e82131386165c2de92132371149e00b83dd0dfa152438886f30e2a230444484090a4e4bdc1ef92e12e5a4bdc66183f31b0e603c40645278e22005c2a484090a4e15441ee8cc30d425cb4a408e008d431bf438a88c123d60f7c9d08597099a49c41b68a908a4f005c2a883dd0dfa152438886f30e2a23044448de70a4e102441992f707be4b84b96975b19865514bb445279986441460c92132eb62b121eec65f07ba149c45c86fd13ee291c2d486a093170f9478249658d2a2242498ca470a96292a45cc0170a921c4445c89311172149c37e8715118222fc444906125ee254e1ef92e12e0522e629383dd12a61bf438a88c10de6330c45c836d23725d6cc3a48b9998627fc4fc85a31171254e4fb8a4b0b4a22e637e86a1b14a46e2293c5270d42005c2a783dd0dfa1c54460895304ca1bf438a88cb103a22e24a9c7110de62b044f3975b182a0ff41a693108a4f005c29382650dfa1c54465881d0d42153c1ee88b9a9262ac2293c6a1002e153c2a48527184d1a8635080170a921c4445c8931845a492c71b93bd302e562a45cc6fd11721c54465881d29261bf445c87151182222400b82650d420f7497b83df25c22ada45cc6b30dfa0f7435088330e2a230444486f311725d6c97b8cc307be4b8460d48b990661c54460888906d24bdc1ef92e117a920ce08b8ac68d43005c2a8854f07ba1a84612854f0aa22b7c3f1c36d03960de46c146a1802e15441ee86a104ca1acc37e87e3198649c42cb9481291e4e823f1c36d15691a8600b855107ba1bf435046b3845a10049de46a19986520cc5191b88cbf1bf432f469fa49608b4ae6869f2b150f7637e83dd0cbf1c5445f906130150f7600b865f07b91a7e08a98b687bb1c442a48409148e1bf43fd88c1118e379c439869f07ba293234fc61723d641f41f283df043a568c522465f8e22005c2a484090dfa153c38a88c710e6149c61383dd87ba54dcc2b45278dfa1c5446086f30c2e2f3cae2933f20ca4cdc27893892f7110262de811923c1099637e8715117e43f41b282fb06ea0c7409d8d82822f4c8c8f54017802e045c5c18719119620745c9814185ca47c208bc0170dfa1c4c465881d022e29440a08a1b299e0dd45204141802e045c52882750dfa1c4c45f90fd11821ff4520836505f60dd4b00967b20b20df418e9101046e099407089650fc5045e00b81410812626c6e78141002e102437e871311921eb446088550ffa2b2c59c8bd9022e30ac2d48101238a145c61a84f10a4e16b432f4527959604048ca8144822f149c00b84091672050456586fd0e2623043fe8711069a045c37e8713002e05042048b391596230c3798c3d0b4a592a293c01708122ce40a08acb31361bf438988c110aa) (ReplayFast.packedGroup 6 0x3bfe77f9778b013321c1f28c68af731c2c212949ea5bb3bf496e94faaf2b4b54c465785960a16946595717ae2e2b341b48bdaaed3324c2d48b04aebf2bfc2d28cac9bab167c6ea5555aaaa201a043c01d010d231637a88c4aeb7157427c98470a49535ea6b8cb8aeaf04dc7b4574f991a1534656574ba496366ab8bc36d06ca2af29abc4db26ad54861f89520959f3c4446088c3159d5c4697194351a355c261bb8904aa17044c08d802d079e542aa17ce772ce6275263dc1d9285d317663d859b0b4e3172b81c6cf25cd574ec0896e92b6a5d6232fcaad0cbe574cb1f56f5b19230aab4ed3eb29e22c7cada8b50acf71afcb33c4d31b0558feb1f85a90b3e2d2aae4d5c916f9595637d86fd30a54b7602392dcac9728f45f78bf927c62adab1fca8d0b362a3ab1cc5a1180158b65e985a1179d57762d38beca85f072c5485243a4865e529c6d38d2bba076457c53e7a7ce50bc59d55f18dea5ceaa17d3e7285d5776529938d1599575650385a514ed574e171880d23e25d4aa04c3e5281237e2671c41d19c5541e1b59506ab8b312c1b28c12ab6f1cfc1554419810a0fc420c55a9b08a1492acec6e3084a56daacac3f32ad155de75a954b9dea04dc7ae554198960db4582553f8d3a2a0a9a4d349140d5246a609490aa6313b4308552f9e1a07cc308550b82365a72a6bcc0d04be2db295bd2b70662163a96ed4d71df9224e44992dca9c31a8c54054d78116029489854c186ce0dac5ed549394a60d94521549196560d9459d46ab99261aac648548fa7d6168495fc69d257d3a1e6498e8717e94fae34e93eaa91b5bcc5388bd918ed4c4e3989312a8c739cc814847d203d517ec6098bea8a7007c0158067107211a2a1fc7010e9e5d5c472542f86da2a62735d74f05492b067358c7f0b3e2b9a32fc65f158150aeae2837706f22de2965d2cb192550664a4825f1305298637a86f714c14f9e1b7836b15994e360e681cb187d4e2682e988a9f9f3f3c7f8827b1ce54d2653b81d314a51cae3aa872aa647169462c531b8dda1bbcc0b9128a5cf1bd4a154f5f9e8a3d7c35e8f56a5970f9463a52bf8d4632ba939cc0b06ce2daa938cae306de2d428ccc7410e7e46642248443094949363a083b30325484e37186ef0869336e37186ef19b5111e1b7836713e910d62a084350a8d10c63718447086256da7fdd14507753e3e7fd8fbb049e3e3a8fad839044a08acc1a51e1ad5229928eac36711ba57f28e2c5d72cd53f5e39e87310e760014b888fd6a3430bf4bcf4997932e47d455e5063a0c62f2a13ec27d14a9461686395a50052535a8b5d151045a1bb4b8e50d98dea4362281d3e70a0600b2894c5210e861922880c575072d43963238dfb0c4e189477d50d9844241da831ccb9160a304c65386f523d9417e0fa83b49def57ac77b50598b865b8a821c34b0eae0ef27f0c34b2ebe4afa3b5c0bb0ed51cbe1a5872e9faf12942344f638052007c08e41f5814e02c40fa4f6186d2282a24fc49f249d3d4e34e92aa9ea3413c7fe86bd208d3bdeab483109d0f097c5aa4e6b8b52166c5784e0b861e0c4402490a29b5b0dfc6094d6f86d236b23d7c67f20310c56988822d31660c520a2c7af02890ee61de8d6f0771380698d8e029b9f16d42b6958309f255b438394b3085653ca6ddc56128a51ea6a2e8714819b03349a4446d8b4616742d58ae8819b5dfc20385bb0d2258e4a1280450f525d2c04380a9019a11b486c4acf8e6a57c4c308ace9b572a342d58b3c92bb2574a294d899b1216ac2ce8a8e9b132a2c2cf8b3e97bf2f7c2d5859d15652f7e5ef859f155d24164828c170b3e2afa6c3cbe30b562ada560cac10b3e308a6c1c8891bce4b84a8595a09aaf550463c859f15c135162cf859d15a5325e57a859f192d34566a295e6998b372c79a82c32de92f66968946b08a257725d1cdcb259e34c420d820b2cce56c4a0e4b9998320f946124931926215442a78c24972f2e6454f859d15452e1eace945e96eb1a7417294b4958f2c342d08b1095732a942cf8bae953b518c5d34a9ba0c616842d48af694e363442d385a118cd291e1bf93c689bb0194030924c87c30f8426e4a2f9112215431886d50a3528ae26d8e032ef24ec436296c1056a06848b54a27a4ca4d8407e8f6093fb019403082a88cbf16a432f49f98de61c4c46086172e12552a4d1c61723d65e14927499b8cf253824a9c5ad0ba66142482c5ab0b3a2b0a481d8ab0a96099613283652c5922e62d789c2906761e4a9f859b19291fe693089a28fc7029c13946a18b4e2d0234fc5a317b9197e2cd8ac28ae308b49259311061e0fd420295ea8a3f08948a644bb844a37f2206c4071c4d102628f924b045a4ef48a89639081a57aa1eeccdd2efa089471b42f986fe4f42132d84b1665073e96687b6838b0f7c7654017802e0be40e28a2f0a9e15445d58bbd0b6a4bdcaa289c307be2f1c9738bc2838b0be41328a51038a29940e78a0506da46820e7c2f904ca005c0e28a650a961bf452887151196207445f9061120624140b48379281e349c25d81cf2aba360c06082b5034223620e7c26505f229441b28a40838b1bf417c826514a21c54465881d117e41844818905002e15243888409140a0db41ee85e12882503c693955d038a073c25d82b52ab6149e2cf929487bb294450286fd0e2a232c40e91952881))) (q (ReplayFast.packedGroup 6 0x1fec46388bf0eee4184b4e493db0ae58ec74a432b817a10ec17e95010626043c9f0832b0e761466222864486570f7c05e843b05fa0c4c07e857519fa1c6446088550932574c28c84f12a02043c9f086f1065624f2ae9c719117e418446387771182379cb4e96f4a7c35b846cd493d927a4b34051918a927b086c13780a7231510ee6728017080a02f41fa95eb0626043c1fe8499127a4c2c68c843aa6171be4b5688b11b431a8cc054d198b6615243ac8d18887715241cc8169029e16e40f7843b21c6176424b9630927b02f46728017080a0fd4af5831301fa0ff437c83df09321c4c46088550cbe14749f0893d0eb21df249ec93d3079197e37c93eb3016361c58640bd8cbe188c6d0870d017a0bf4b0f97d88cbf36842ba8aad017a1bcc985870f2ce2489c37586f9252a1c542cb88c1117e232c830881d2ba6197c2e997ab08694c2e9859294a6376154102989a817b36842ba80bd08022ab43fd92951196207498d84fb0f4a4a442a4957b294a61f4a41531b920a2f7ca678d8897bf5c245ef51198d3a1a8c53f8caf22322c0275bc7592fe936866728711072202f400b94032ce2184c37286ed0ece0c4c07e8da10ee2616488794869b431be438a88c710e6361c49e8a75152a368253ac6a32a6924f653a893d2d56153c1bf93d1195d361e9f5906530d119d675b854f0d9e368a1c8c391002e1be43fd88bf21fa361c98d87712ea65f241bf906505f61c2c212933724920c6c34c85c3023e08d42a386eb0ce95d4e3fd88c111125d4cbf5981f163a43542a78a0ab03f0dbc95c83e5155d5d4e3fd88c1111213e42ae9795152a4e643398a8714160f7c94887a516462c842e3887ca637361c3fd88c111121be48dc931b2ea62e5cbaa98250eb2607aba9c6f92372165c3fd88bf21fa23043fe888906fe476c83296ab05f64cdc18d81470d32170c11a891f1b12088495c907d07be184c9d094272e4d4c6e5ef957b263614042e987590ac2607c9cc944f2e4d361e3fd88bf0df2618c6c391b8a6372c742d58a869b0f603c6c396d323de617a1c8c3912ea64c6cbe492952eaa5aacb9357c98ee25aac54a531b8df21c54463887311820e44ba986f3263620343b898af2a6e2a52ba9c70b0c465f64c09961f9bee1cecc018312a6375124ba989538ac2254a1c8c4f908024b54884855d2f2a4bdc894931b0dbe0e42ac5d6ab16151df63be90a5231647a4053926eaaf755ecbe4530bae4e08148ec43918236562c6cd84010c921cec39f86f130564174985826f2c3e0e440fa580585be3f02b70c0a300a95b061e78d10a3bf366c41c47918a9215e217ac69323be0bd43c8980485eb477cae582f50fc71f8c71f50dda526112c24e42f5854a0a8c349804321b902b60328061014602b417a56718d224f4a8d2d2930fa60a9a207c3cf081d0ade8d282b6ac1b010485296e0a8bb29bc2298a5e94eb29d4539945d1451510e1b69442aa670b94c2454db98de32842298cb8a3c70daca99428785c20a1a89bd137249d34461068d10a1ef465ca6d506da512046487b840307e63bde25d802c9bbf168c2d08b3c99a3612c49e8cd128ba2c9ca888be499a32ca4a888be6927b24f46014355a412379c406835520d9319621288b7089a56722e2cde7101a1bdc3648c931d0e1a22241c1190b7a148c2418efd0b8a029489896708b8b022c91285c494572c1cb958b8292832d44ab98c8e927b517460242f796d20d9c6044045808a0bda3f9c5512c191dbe9cc96ae8ecb320c6d18c648d4b28f46048be312e625d460091b92a22380cbbc876f2d821a940eb81c92421187e07f87648b8b011476544839c124b521aac35520fd0c7e64284db18a9053e63b86f31dee0c7c0bc987916de2d445a2893d162a2d6c5b184530dfa0bec94284f309b6152c66888c1117e377c3f987c90b8a210c904861f0c420b741738483029e41b218fcc7723c6572418f8b11162e2c2cc2d8b0e863f1bec17d92850476517446088c7117e23245ae8b65128625045a388550eee43f443b854b24ca0c7cbbc8137145557265a9945d1619478e37d98329def61a477b8c03164e61d45f24ef79dee51748f182e116513bde5bd8b772b923bdc5c151e38df651743e491e3180961a6c348bf0b0b71874c2d587986ce5952c3ac54b2a21148e2ae8522b0e360cc5a9586997e651745bc5655acaa521ac30cc9f27c629eab2ad655237161762a78a3ab04f1baca794e9d94822ff45f98c0f1d3a2aeabc5cc6918ae153452f440f881e5e2c18949fb93f61544c135839947a30042a89838a4931bf417d9248b0b71a6c22984db27f1614e26d855130b961462298fd88ee31dc41b398b0b0972e0c5be8b77317a2e02c24c2e11675611ec238af10b3a2b6ac23c5ab0b3e3182c20c6792e3d60e66008b7f156e2f8c51e9285039a232443b9778ab2b49843d2959522ed604e6fb8679302560ce1b391b891471bb4451583184424b9a928c25f24a160b65e18bab177a22cc5cf573bb19a2fca7ecd2d11fb254daa2ed28528ba54da18ac34d06295c8612493912e414e3e83486109def114c9c747f787ca5cea206c4c3061e089477b40cd881a033209fc13f0f5a1fdac15d39704960b440fa5829995a2bfc0e98c44967f2cfc6d18b4aaa63469ca988054b02f0b941708b1ab0170b848e641f583ea0eea1d5c2e10755) (q (ReplayFast.packedGroup 6 0x15d417b8ab712a61d64bc9842719ca47124a9c2d90ff6231c3bb85750df240348e889530d82543456786990d46158457a959d284e1094385982706252bd674e836916012ade3ac82f7156e16d42b38e37023654c255bc7fb11821be44a98acf0e6a2adc69982a2956f40343ac8de70aea096416688610776158455b91a706252ade180959d0ebe3a74b5997df0b865b8c58047ed8ff6231c3bb86c10d461fb4bee8af492eb1fec46387770d821a8c3f697dd18051fb63fd88c10df247343518be52fbe2b5a330c69d0cc1197e2ba87fb118e21cc17a8ab70cbe2e743f6979518d654dc63647ed85ea318c5ce87fb117e4184628854b0fda2f8cb55837f1b9a31acb2f85c30e161094a4f8c5a8fdb0bd4a7e87fb11821bcc585465f956e197cc4382f53072194455396ab2f2a2bea32fcab70ff6232443b88bf20c2231c3bb82f704ea0e6417a94fd167e05a4b0e92950fda25d426d93b1270e52c42e1865f2f7232d25a5c5c32f7125d65dc82f919551fb637c8c0112ea25cc3f697dd287a5de416e82e72b1247da32fccab1786302c32f8c9e967f1fec463877705ea2d2c3288b3f15e52d2e600938718152cfe9c38afc956f0bd455b8b9d18da4e4c5f14b0b95aa22745f14ab78ff6231c43982f50e222adc03c8b0b0ca22a9c9c98afc96172dfc60595372a8a302255bce9105ea2cfc5858aa727262ada585c65112a62c2a59fc6f919162bf44a9986096171be4b254773ae0646e217bc57505ee5e543b982f724262c2c37c822120fa184c88c4b0b8ff6232443b8ce50e225abc5858b4d161a2cfc58f8dcd0b86171cbdc8b4a967f284459e8a8d039a5de2585c7112d5e1be46d18b411616346458e8dcd0b86171cbdc8b3ea4270bdc3b98ce524260bd4b0e94fd24964a541b38be2a4971dcc17a929506ce5444600521385ea58745b08b131a322c946e685c30b8e5ee45ac512785c25f7288cc2e129a640ce8ff86991efb08d4a134e918ac24efa1c8c3e50c6d0bde17b871119ca62141c8476f87be4e823b2d76308250bde3fd88c111121dcc17a871105ee58743b788b085ef1be43b987fb118e1ddc460888905ea0bdc7488f7d0eca298c629951f16a13df6a3e93992f8a2cf274ad3992b913a463fd88c121aa222474896f3168a4a5c5f24e91a732562c58e42f78ee60bd46728d1902d20e6417b47738ee61d64b28964f022a1df23b9cce51a311a96458966330b10bde37c8715119221dc463877729fa521c17b86a506ce1dcc5894d198e220e420ccc131033108fe11f97e88257529456c889d17cd010e021812a959f1bcc38a8acf237133462b3938e82231bac0889704973f29c410296f2927b1bac37297bc8a33146432447b78f6e1104b8e428bb03645dc3d283cd05150c0e18197189127081454a47e3a6724e1a303c5a3235510f621e84410c0d199620082f28cbf0dfcb2f443b8d260aaa21ac5e50d7d10c62d5848686573df47cd824f1fb908fe915823f20650c5638786f10a860c9c00242f5817a012c92583090f6e1114af7412b8fc639aa025c0bd00961edc31386ed06261c4431186df0dca184c9de812b0aea1be417a87670e2a231c439831530b229d445843158e2202f402593bd0d26192c3db86eb0dbe188c37683130c4e1b94095966100863a4417a87670df21c54464887701d2053c88c8dd6829f170c21a412b8d265fa4189831505ea053c1a180e9023a010cc5c95ca809702f402586b3201a1a4c20283fd1cd65984bf7827280971c4405e95cd00961a4c09586e50dda1b7c311974b0c4e1acc07480172fd20bd41a1814f91c20b346638748825702f4b8e87112b9a012c92586b3088210ac18a900d023a03a409540bd829e02f4179c67929bd02f61fe843b05e6153c1ef80bd06560bf4189810f01fa54040a797d90e761d0c89384f10ff6230442a851b0b36169cabc8a5685e702f41958499029e10ec3fd88cb103a15d4c5592950b2e5f6439f865f08620bca32fc5492c1a5ab221dc3df017a0cac17e831301fa12640a7857508764cf427891270e765f6221dc719119620741798431165e61f45a94431aabe5d84615432b99ca053c00b97d91bee604c39f843a85e72c7cbb08bf2829f0cac05e8499029e0bf42ba9501062603f421882f3127a13b697186252c8110c62df86912ce2596c18442f3aba60bcc2d38719118e1ddc21884ed165a61f45a344ed8df2232c40e980b2abe5d849f64431979a2c7493c94f085e71c6446387771182379c42a851d0a2e521c36a98a128be19945eb414f865602f424c8ce5002e0c24b388649029e1cfc3a184310dc64c2c9bd82f28863152400b8313021e4c2c0f78d1921c65a1c276889286131bb43128627306d053e19580bd002e0e6467290e50df212640b486490e7e1d0c74a8301061210c49f087131aea231c45f877720c2053c96d81352426170c6688367297a373458b43098dde1c6446088bf0fd61ff46f39061291a1cd400b81ef07720c2432f964f0322169c0348147173e2c2c8ed8b1c973f1be4c0582e1051249e412f91db173d0bce18081ef07720c240c891572c2e02c405282f3236d4f862b090e29d2b0cac324873f017a005ca80843b8efa0c4a195c0bd08760bf4189810f2a0215d424c93e1065659c4971893d927a3a54c50820517ad3a5694a8c5d040a566a49ed8ab127a) (ReplayFast.packedGroup 6 0x2ff463e85a92fbd175607081211552330c3fd88c710e6175457b966316022b942a5870b084a2aec3fd88bf20c20dfc53a965f0a022bba2eac7fb117e43f437c875920e61b9455d837f20ca0becb55831b0d323df458045278dea2a6c4064167977a169494a40e18ff622fc83088c1024211bc37a80e10a4e17543b8869d02ce34249968b2282cf55d43fd88c70eee1a7435f84ad0df222fc8308901035a543415980c51182379c6b491eb0dea186cb5e85a502ce227449587928ee31fec46088890baa493c30b852701c222fc83088c70eee379c37c86f50ee234242e6869d2aea5434b8586bf0b9e0314495820126b51dc609085e108de186e37c91eb0ff6231c3bb88c11bce1a74aba950d0d7e5af406284ad0c33207c68345d58a4e03843fd88bf11821bd459498af1a1240dc30c45278df2519c07087fb11824a8c2cf836f206e1bd4ba488bf0242149c2ea949b190a47bc5de45d58b2e1d6427485d506fe4cdc2e1877c8bab61dc2ea8bb48a4f149c5f99821180918665948b5d162e47bc5a9437da0fa080e12886990c263df2070c7fb117e43f4463877711821ff43f588890df2186c3b883672b4e2aa4490892306fe419417d95fd2e1a0df495c82210d4e0b8499b92490636069c070820320fa0a343628619017e00d43b04771952e4e4c542461b9576519c54345278df2149c590946717f904ae55c85a50b322a8a090c117043a18bc09087710dea1be43fd907d1182185c0954121822e08743b886f90ff641f446088c90dae185c30c861b111221dc31b83e7294a04843288c0530a62902090c7fb117e43f483088c70eee1be45548af712462814a1e8e0309b65f742a886a921a60b9c3a5812106391dc600b8771022e1bcc3f282250456279c2b393892b2a25544d0891723da25aa4f3c771022e087437c907d0daa185c62a8ad9159e29723f2c1170fca16d410e87fb1182222431b83df25221b9cac747e58ee2045c10e945b0df241f430986d513ce295c3f2836f167a2b3c50747e5822e08743fd88c1111218dc37c87e526fd295e5a2836f15ad279e08b821d0df241f4309945b0ee62a2cb9387e5b0160b8481947718ee21bf408b821d20fa1c5430b88c1111218dc1ef83e50fca1dcc97b8ae512bf0da45f947f9b16a2b923f2d1d9273e608a3b8c117043a1f943b98771044a08ac37c87fb20fa230430b888912be18dc9c483e517551f9608b821d2eaa2e5c2b387a50df244aa33ac687040e4d6a08bc7e505ea045c07380170cea603c4ae94808fcb045c17a96d301ce19d6c279294822f19d408b80e730d519d608b80e70cea1f9427c836d06ca6294c4986f90ff647ac4648d8710ee2ad4bdb855d0aa245ec1458d0e8ceb1fe433a80e71a32045c17e8313023613e43878aad314a628cc4985510e32230444492e107be4e843a1873d1cd6085c021c043317519d63fc80e712621c6446088c70cea43543bb938718491fe608b80e70fca4bdc1ef95ab31251f9608b80e70fc919d66158acb0cea29423f2d8a51b72279a28dc3e50a35045e07387e5022e4a54a41957b0ff622fc83097d7264e179c52c8ad2822f1fe468c87e501ce4a5408b859f1b4625745ef8a5703965f4a6d1c95d1209045e37c811715b12ac637988ce8ff31f9455887f9155d2ac607387fb252a232ca2285a9103a05045ee47f98ff6232c40e80e702822afa3f2cab11a320bf46d192950ff211b437c87fb0e6213ec4608de7294a1f948f58113023611dc7e192d12911368e68c8ab1252a1fec46088c71bce1ddc4ae98231b46185c3304ab181ce4a542d585a7288a2ac43fd88cb103a05026d1d5ab3045361e1ef92909a8b16ac3b94d1981ce005a632c5c324e9318e43d8e3498a3134c2e18d12951736ac2d385a915152f9607e8a2e973f16cc95b4b7f88da50a24aec55b12b912ee00e84ba96ef0bf4c6343038c560c0a59fc5991a892c2e11695ee8caf195c33541278dde049a57ac36922390b4e33c82d287ff007c1ff4acf8b524d52433c59f10cd2ade1b292fc8fcb16bc3f245e38e6a178a4bac3992f95254e31596269167169c8af477d8ac243fa14fc743053e197e0c9819701d6585a17bc2e120ed039e2ba865f05ee039cc4388b30efa25d43fd88bf20c223046f388c70df2254c43089011122543412c83730e7e0b64c3783ba94eb0dfc6e692490b865c924bac7fb118222249708617117e4184463877710e6379c37c8b9f252a21844808661069e2ddc53a8be48efb197c07388b3310e15d417a86a512a60bdc8f48575022a1df439f8967a5260aaa4a9c57518ca0c4a352ca71305a1fec46388730df21a9455b973b2d5631c2459c2f70bb349b42b093e11da25a1c27383730bb24eb23f6d3eb2659039e17a865f0ff623046f38889118e15d417b895301ce1fb497088912a1a21841ef873f0e860b6412c88b31c191fb64a994a5252a15d417b84f92f2a1574672896702362b3c16c897506d21fb2567cd332b6e1df24b3d5a9062522ce1518e3f1cb63fea073c7fb11921eb445f9061118e1ddc4608de711121be4a2492951166185c97089012a1a55d4430869d0cc20acc1a795a10d7e5eec5ee8aaf146a259c0739736916751243fd88c10e221bcc0958acf13f65f7c60288b317e52b3e37c973b1c0a526255bc7fb118e21cc6c386a52b31108621084d092a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed411a82d923fd36862a48333062e07acb0e82f50452266c18b81eb2c3a22c438882f5045a5abc37e8da09ed7616451843338ba616b41994f618a6e14c41064f4988fa42741264ed7827604f476b96d51d3d3b96383872c896f1e7c41584b72f0e4d3a771c2e105ca283235cd3070d764f7435c4e3185ca0b845974e0f9c623b947738e0f10463b8a718c13b1c613d1e2dc95309c633d2c7188f4710463d227a6c2df23c5032ec5d82a50196331a79ac0b524bd303e0cb8c0f03293c3eb1180b121213b4eb6b939705453a763aa90729d2b4bec2324e93814a3482748c73f0e42192a395c7090e5539f63a082cf032a06bc0fc4305860a437a725cb35222a2d82177c2ef00ca267c4c189491c6e0ddcc024e37a83227ba71ac05500d644e419d4e279aa20124114819926c938366d29203054d38160c582a69bbf3d9c7b686bd1e9934f6a6d8d3c9b9b08b467e4cbd99a232f49484dab898e177a6d1ccd11b0d123e2478f0f091e38a47494d878d2662ea68cc083317533767588ead00324d9c75741998dd61b94312870f2bce06640164cd18d26189c1138648997b1bac9e4905c98cb171c87d9264989f1cc42d88f6497bf2f7c8bd4c0f835e588a5efd0f924c928ae3878a2a975709648134b7f8dfe53425a3c5b519a12d1634e8a7e8fab156c3ea4b3fabea319259ec89d11592bde30e8d9095a70f7cbc04acf8fd60a3255cc6a3081748cca8b43f787ee102caf34aa98cfe54cc1788a858d6257d47ff4a758dea5a023d9cc930b4232ca215cd3108360f7c22894fe815f1c240578755274902be93080af01561c242af87b30bbe1cb43a0940b085652ca52ed1cf044a20e23b6d3f70eda4fe252ccf351b960f7c1618cfb1a6123b64768b4d0b522a4252bc89111cd28ae1829656941f299c64381cd15cd281697d846a93f32d9c50e81cd153107c60f896e68fef1bd42d387f693cf4f5433949d7985a168461f495fa35a2402490c6a324b5245e26997508d43377c3508b4c84f757d47458fdb04f63ffa446c2171cd511b6236888c888f111c7b089f091db16849ac488d96fe2cfc991431fa99a0c7a3becc2b0b4230f2352c7312985186e0328061054d0a7e2dc8ed51aaa07bc14e829f1ab20a6c8da81928bb307a4b4d433f8e1e0bf418782251aa23d8c7058def227e0cfa241c2cd0e2e0cea1ffc5a718490f16a1796f287730964a0f43b3ab9e5c4a1bec1eb002d02062df8081279d0c7e6118599184907ae070837d0bb207aa14ec1ef0b721d6439892b305420a74b77930883d7038480781eb01ce08741d986f90ff641f446086171112087431b83b9190a0c7c2a891e08773152c1f28c66876718bc0f580e7043a1c644608889249e60b437c943b0dae184c45f90fd2e761a94832837f084a1c2c34c83c486fb07ac07380e106fa16e40f798010eb20ee4186964f011601144af437d83d603841be854907665ac424143b38e221f94b5787930df21df41b38a7123710df607081eb01ce0874a1d87190d9e185c46088890c6e0f7c1be81191c4e120a1bec719118218bc538973b2372275c94b8f6b168d07ae070837d0c3607ac1ff83b3128a372a1ffc0850d2a16fcbb997a722de00141ff80548c3702142df8d790326043c08a80631a3e186c39c892123ea00acb0984eb00a9186e34a85bf2ee65e9c6e0861b236a4cca3d6c0850d2a1d6483981ef2c2a07ea30dd773211a46d4002927d0a8d0df607092ad06f901ee275807a86fb1fec45f88c101c20df42a4861b07f6374a30dc0e120c21ff438896af30b21e4c94b96ab0d060dfc458946f1696441a1beccc3111a1fec46387dd0df2275c30d822130160b841be461b88de1fec07088c1117e231c3bb88c90f5a41846f385bf0c3623b45b28b29162e37342e185c72f722d72476d43707d20f8c37c89f92a1a245c9e8869d20f635a4a5e84f505ce0b740e181ad0d7e087c25688ed0ec1186e2d0859b0c362d924ebc6f913ae5d84a878bab190a2fcc6e685e530e1275e5868b5305f22c7a446c7fb1182222444686f9118e1ddc439846f13ae49ac4f39287239a28141708a2b162e2c541a78ed2940b4194b2989a12ae62c9a4ebc5a1291e166c6eb9287239a1afc30d84ad035a0acc06289d713b2556a4f3c6a30d3a2686607836716dd25ae34e89011ea6599c47149178d3a245a2eac7190baa1a7446088c70e7e1ddcb3d49178e32245c9e84965a84244c248bc373122d257e8a294b892ab347c2a048ed828623b24a0c461093903de91680f724ae106a490c6950b7e34141868dca922f230444492e107be231c3bb8de72b421afc360845109a60b6424d873f0775223674a894090fb02dca0b94ca8fe732f484d47e58e22313c44647938fe661745f6477d8ff6231c3bb88c11bce1be4b504771829a48f22eac719117e418437c89012cee565a293c5b10ba64ffa070c0e1002d059e725864f1cf904861fd812082c713a42db83fb1a26159c9488cdd0c225ca48a5849c82431d6483a929081c3048407081630ff625944634163824203842ea816302ce330c3fd88c115361dc43be895f0a4d1df63fd88c12fbe152c3fd88c90f5a231c43986f91482598c43e81cd159e0404c338c0e8ee35f7c602416782c6059c1b48b8282c71a543fd88c10df21d6483990752566058cbb78771029a29049f18bf28ee3) (q (ReplayFast.packedGroup 6 0x2cd2141cf6b30b22eb42a68bbe83930dfc3c9979b0071012e9a28b1880730dfc521402f80a6017c2589190802b07243968015005e012c01c844d1d1a3a7c194824f1d4500e602581c9089600e400a872d081e4a4c0e1803f00d6113402a84391d1a14ec45b8ea301460294054832300a23f5c14186eb01ea4b8c86d85331bc23d6c30481fd2262063c7198af913f63acc01b861e85074a4c0e4844b007e01540548fd7002a1cb4025844d1d1a0cb419180a3116e00e429d843902621bc4b3786392dbe09d466e813d1ee639c2025c1c9089600e43969293089a10e4025830d1ad5012e017824f039210e4226844b007200bc00a872d081e4a4c158804b07820fb423e828287db3ec4812832902763bc21e0d01d1f5a04ec1948eec850700cc0398787050620fc660901c8097012c84742b19f5e4084194813b1ddd0a0e3c18825231e0f0412683ed0c9a5d020e4c039005e1cb4949901f1ce60ac48c580d3205233bc49c8f8b03920a0c21b9367204533be396830d056300e480f92931ce6016401780150e5a070c76e95771d6a1124194817120523ed44a7805105621dfc134852d205d00e622184451dba00e42228443005e1cb47c5824f039124e61278f8a8393383c7da4039861a1cb2017c02f0082111402a80d11fe100be01c81c923d203443e98055005e22dc2258edc916f409409e8eb0805f14ec39680151d1a0ca47518e9f03fe014401792931dba10e430f80191d5e208c759461f827a39c402c847d0c3e1e0c69d453ba03a04f475641c980724a4c7308fe71fde04f4753918b01a63fb44118fe908723fc201cc44d00721f4c7f84039889a3e2c224844d205210dc22684430e5a112400a92930186070c80f90231fe239cca318039078247a402c8eb52aee05c469d832910521dfc7da80ff0eb9012e1948e42802b22dc0e496d5002a3aac2268ff0802b1cb420781c9061a0d348c580d3038622dc1dd873f25260aac3ac8741002a110c2268437094a039c025853b2dae33bc49c824f1c75012e52a9028802b1cb420781c9061a0d340259887038622dc1dd87412526064c0b4918b01a6029c39f82ab2daa1d641cc8ed7211e005412782830f0a5abc3e68fb3204a578c125902b0b0e15e2025c1c30e5a103c1a688b707761cfc94981c9061a0aacb6a87591cce3b5c8478eab050627e4070804b152607345b04eab9fde04ec7704e678e5a07240e1840f069a22dc1dd873f25260c341558759089a466408b89f91fe239cc677c2831f1524e67b88e4305063e5a29dcf7924f63baa0e4c72d081e0d340e4844d0892070c45b83bb25260b3c3ac95770386047c68f852d1c66586449c41c983861cb4207834d116e0eec94982cf0eb23a3408f8d1f1c6614ec5bb8313007e01ac02a8ea301a6072449ccaa515f2492455a41c98172070c0e48f5b218a15bc49c8eb30bea3ac249cc051027a39c48128f2f1fde408402c9301095645ca29dd29303863a3468f8e330e5a103c1a688b707760b3c3ac87390a7610cc21285391eb65a54b6d8ea2916f4a4c0e191e901a21f4c8a480550626006c45b8e8d12723a8c68f8cef1c662ddcace84330c123d6cb6d48b7a3d21f4c18991490892113421b88b71d6a04dc226929303863bd47da8e73205214b4bf281710ac240bc2f696da8e5b3bcc9499007027a3aac8c580d30e5a399c22290088e5b10e4804440fa526103c7a380d30e593d1e2078055007a3aac09e8ef3200d1cb6779872d08721114733d0071cce4014800882320051cb6396870922953bce22690089d473ecc09e8ea29c1f40b48a5813b06523bd2207c565068e103a6b5cf871f0a38ec7c188231f11103e207871d2295103e2079293127200f46b58f4723165b543938439168d35ae390914a968f150c29f8501218924e60e18e8d1a3e063a207d2930386383c3aa8ef3007e01542b6946d0146029c05280a901a62d1c7eb8609222e0c341838e8d026a1c1c6b58539081e382413a8cdd027a24e27b9d36720413bce70785631c1e560c70781c30eaa112c30885b521321c7421c8ef31d1a00f499798029de7070c3aa844b0c2216d43049381222e3bca74fcf89027a3a7a779ccef01e60c4a707c1c324ba383a775cf871ee63e1471d8f831ef24d9a76bced71f11187e412901d20423bac1e0861e9dbb40b409e8eb49c1f070c2b28e0e92eb5b744ba81cd1875383e1a3914b1de6383c1a38e8d1a3e4a4c71996dd0e3a112c76e8055003633bc7ad96cb15893b7633e91d308725b7474680a5026a141482c853c9c1f3bcc1a3830d25265b548c591e9014e034c125914b087211147078fef1f12093c7d94e0f82763b5c707824f1db93bce1a3867b22953a36746813702763aca746ce8d027a3bca8a5d02d027a04ec75a96d51de944e634e9030a2571cfc178921d25020aa2334c5bd22ee55fc33484ff25b944769fd928ea233018403384a0a22b2eb42d08bbea1fb1bdc97a50fb88a2346a87cd2c32e5533866a191cb19c1437e3bb9072a1a70f949fb509d843a5732846c5612d0d41ee1b7840aa0e71bdca3044818dea22243f5880d25721204146503386ca20227fdc38f00093f6e1b988a89efb287412f8a429b43109438594f2804b152419985010e623684c2c870f0df21fec45f90610aea37d41a28d8505fa0874106802523ca170c3a883730676) (ReplayFast.packedGroup 6 0x2976943869d0cb90c6e18b8016844f2d542d08b66822b089cb148115158e1cd4260837523f6204c83094f70cb904561138b3f0e620f242cb8709298a5324a828347022a043c18d8e270a02236a18dc2fd2af1089e59f85970792089c91d87af0e6a2d9452e831b305e5e5c3808bc90b420b9498b8c8a97931c043d7873505ca4c5c655431b94ba0f24113859724762d9439897730e6a2f2417280f71822490c8fd8815102e206444487f50eee296436086c50c261b3c36b948f09a60c6c382841b046a118c5fb866c98230b9439a85a1285647ec40c87770d8a1794adc4bc98d2a165c5b1870112d61df252ec3c9044e165c91d8b650f5e61fc52e8b99971216845c64a5d8792089c2cb923b16ca0b9452e983e96cb0214a3a87310e12532417e8347044a45348fa84631a4529761e482270c2e296444488ad2a8d29663198631043a29621ffc3750d3d08beb1283ff1831089e52e94fd0d26089cc1e822f26865bcc11d8b6326d908be113983d0e020f2439a822f2b62170c5b18b98845f2974a7e822f0b2e48ec966422794ba53f42cb83c924760bf4384822f179205741138b6523bd08be33e9646844f089c11791de97931c245e48227232e0f6c41c4bc9979219f4b2383312d892f2600e8b6580fe361a52ecb65078b1c242cb923b0792532417e834714ba08741e2469f8d3e57745f0469f8b421a7a52ec7092992541417e804914b92d9639a983d0e022d8c5b285c3173356e4b128735183243f46124b65b07a2d8c1c78b652de62e6433d902e973360f45b187011822238c47388890eee2f24538869d25c21b041728b98982324045384bf78e4247d25e4c5a10b4617946cf8c1496cb1c0435193f3278e2d8e1bf83792c592d4e0da9622967f0f2463b9477063e1ebc4198b3f06f251e4194946e967f0f2463b87af1066021434a85970e6a51bcba8889109a62064b54839f043a40e207bcb3f059203da59fcdcb2dfa4b3a581cbf72af92a6e37486dd068e38d4a6448ed96c616845a8465d96ca16845a944c1963e168459143c996060f2459f944b01c213049e587312892165c54d865d2eb23d9447690f92a2d1976a2483c9221e503c32e88ed0d2a2cfca25918115352dc616c87488cbb23ac40e83c90cba443a59fcb3f28921a442cb8b7109824f2c398897696e30f248878b7106fe5ba25b8c3c9221e1c045b8890115352dc61e4910f11ca230c9424b3faeb20f2488783790e021cd417294b716071a7454d43c9879213045b88b3f07921304581944b0aea087437c907d0c2e2a6a581c3c9098251249e585972ece188c58182e111da421c68a92e296e360441028a9a967f5d641e484c105ca2c0ea868a9a87932dc4990975905ca2cfca2587092892165c1a38b030e523f8c39f83c919f633c4ba88a9a96e32cfca25867b16074f2c39894490b2e60445b888ed1eca2c0cbac4b719c0e604259fc59727961cc4a24869112ee5d9c59f83f7068e2dc21fbc6910e121cc49a1862307ee55825b8d75905ca604435190192d8e3f8a59fc59727961cc4a24869112ee5d6433b981116075efcb654a81868e46f231fcd032abd0a563728295045a5c7214ac73d0d262a04581863f052a112c2524b038dd21b9436e86e707fa3372540c6e5210e1ebc349822d0552111488d49eb874e341a0abc5bf0836055c2c647b7a80a44ca3d7c7af00ce0ff469147af8d2608b418493d28a4f149c608453b88a60392293c08d18920ddc1b282e523f620643bb95f50d81101e6cb972e811b023460840cd839a14ea046c08d019a1edc34984071606383c1b487af0a4e2f223dbc6f70d663242203c08d019a1a4c3d78bc913d608b43db83090e020dfc32483fd18e633bcafa92aa82c71664b9f40cd8f5e32dc65d8bc90cfe57d4358870106fe2404818954f11ce508c3bb96751f7902360b18cb1019a31cc26d8b71167e2c0c03685a515020b840e6840719c24914046927f19ad101e170836f235503360b18b3f160632c42d28b7119c635bc59f8cbb2bea1ac40668d6f080e1a442dd8b7102c62cfc5818cb10b4a0dbc17086c1081622b43648ccf1bce1a1c3a284510236129a6b7cb3f1606058c65885a516e2324437b95f520f5338e65b9565197532964078101039a38e2293c70106fe57d4918416382c632dc1098c910f5e2f243808b3f16062dc460882fb06fe2a040808527194a35bc0a68d772bfa04ec92045278ac258f42e985010a4e34a46718eb69aef05348908d772bf9058e0b18b3f96e22cfc1b38c109c7754ec26993e0967f38ec9568c730f5e01e464885a70dee2f243808e43167e5a1a721c5611c7732c45b887af179232ec60892a7201e3242707c5a50b3e32c49598ca48f5f57d42ba8345041632ec60887af16e2097c3588fc88f5f08b435887ae84170bf41a2857504161c3c241416396062dc40b18dc518e5058e3ac8b0316e2058c65d8c910b5255926e2c2210dea0bda6b5c3771e9933be26984db21c632c23dbc3090f6d3376324873b0de1331e29e853f0a0a1d7a59ac6eb0dda03ea49cc6f72856371245bc1cd0b4a17f2396cd9b2eb911fe39a847e8c73601cafb461f8e020c6cadf91068a7715345ef4533845a0bd2207c21d01cd0fb61bf967c878323ac40e91fa872b22b4a7a432d8e0261b418d43298d3a3cccaab4323872a331a158c2e505c2))) (q (ReplayFast.packedGroup 6 0x5b42b783c982c23c5a18fc0cf1e72031c72080d31f4611f46978cc085d334bc27142af889a3ea20acc0b9014a34ec0389325063d01ce0698fa31f4e01cc2f6837480e73e9c0ac8f9f018e39041ba805900a6034c7d184ad017202a403982691092138c237847508fa0f247d0407385d2034c7d184ad01a23e541578f9307ee2134425918f0f0201ccb468fa080e7034c7d183ff00e65bf47b743ff88de11f4bf983cd1f390fde0698fa3017202a4271846f08ea3ea47d092f12fe64e2c32c9452879352fc7ce415982b203447ca43c5818e39020acc0d31f461af47d581591f510dd60678f38863f3a840f28fa085d30ba47d5431982e233a4b1042e981a63e8c06882858d7a3e520acc0a9014e05620f2c16902da3c5c075935c82bb16248a741158dea202a04ec617010a5d44269876c811b027408a808d03ca58b4ac6815c83cb045404e82750b2e1cd40f282e306ea44441cf987b102a1ff498c919f2c01079608a82fb013a02341748b63078904560f2809d04ea04541428377011a0e3c17882e3307e097c34e8fc10ae63fca142c1e5011a2e620f2c08d013a09d417881e5013a023418f82df04ea51bcc3d950d07fe12d20f2c319013a09d404682f103ca58b40ae82df2a1a1a745fb95910a1a19dc35883471fc9079604e8275011a0bc417081e505d2097ca8683ff13ad079618c859724761cc404e827507920ddc14296cb0e12079433b94c92a0a5b7c704850122250c6604e8275011a0bc418c815d013a023405e962d05be165c91d950d0d3a2fdcac8850d07ee1ac47ff4319813a09d404682f106320f2404e82df050a0d1c7f143c9813a0b7c1e480bd04ea1cc404682f104be0ffc3ad9353013a055ca868c1887ff1c2417e83472fee3efa18cc597247602f4046809d07920b84174950d02ae275cc1783470c710ba6046877c850b023404e815d0f660ba43fd85a111960a1461542e9811a02740ae87b30c7e30f2142c81d2abd08be15986c0817b023411780bd2c66027416f87fb119620748f8869e842f55749d58816817b0274046822f05be1cd410b821d299260f41ff839f102a1ff405e4217813a023411782df14e21a7c142878b103247c205ec08d045e027453893410d3d023605e808d013a0b84a868a70817b0ba410b8597017a48ec1e4834505fa35448e792e2842f02340f58217082e0c64c3f4417a8060ba210bc08d03d60ba4a01869d042d0f1612f822686330274286837f011a603447182170ffa1a0a174d48f011a534c04e408da61a58cc174809d06320234a018c1902ae1eca18cc09d0d46545c4568de722c21eca175c2e104421f7a174d30d17ed089e34e873506ba420440286cf0631085e65585a11915079665785a1191d05765f985a1180904565bc85a116f902f604e82750b2e04542ba815d03ca12d40f580bd106507961a589770dd20c3a0aecc77013a1a44a3788331606055e1708221082d045663b809d07920454419940302ae12d437c948f3015055e3ab867d05d1045608a84b50eae0d2cba24115813a1be4a33946e813b0f241e2809d044e1ebc34a8115096a324441941158b2e48ec1e481e5022a1cc41e28227010a1a543d79313068a085c37586ed0dbe33141068483259e0bac9268d0b02ae0574c008fc32869085e1e285db0b2e0f2408a8227078a1a540f28731068a48ec07b87af013a085c23185010e1e1774b158cc52cd602049678717284e4ecca479018842f165c91d81e5044e0f1408a83c9042e1b8437785090aea0f1411383c91a461cc428f42179a4648ec39895c12cd61c3c9678dcb042e01341f88bc883cb079408a83c9078a089c3d7809d096a07ac41941e5813a045439a843503d6445438087b317ee0dfc0f2814723b6201418cc8eb120107962cb923b0e620f241e28227010a04549458cc9032a07942608319016a0bac16b92cf04d6118c77d4319863234e420d4435822a0f241e282270f5e02742cb8735183261fc37c961d0e2623043fe84350a1b58e45f744c18b2e247a21ac7310d2a5c348ed8259028e4b3c685928a844f027411384c1086a2b1c1bf8a5c886b04541a2809d044e0f1408a85972d5e19742ea8205294e500c47642238d3a10d4a5e409d813a245c47683c5022a1d5c1e494770e624d4ca53856f098219741118a81158d088e34d86170e660bec7ec8703047654dc36d889511062224457924f0c621afc111850d1075245e08a971b0696045204ec115013a1a861a5971a813b0f1408a8c4f0792165c7b287af1066021434a809d000a1144a3786170b2e523c48b93f8813b523c04e43c5822a1a841e2983d0b2e31dc39883c9167e1d5c98f94fd14e248ec380869d069647d4b51971b0a0e379cb7993f317b10f162cb8c770e622cfc3ab931f078a53f259fd633167e31dc1e48597247614cc2ba8df51b0a53f410e8225021e516c35296f298231be44808fdb311d2cfe0f5853329f9045608a8b3f182222fc830822f2c661a7c53886f906ee2402608c7fb2c652cfe08a8b3f0d2a0f246088115167e3124639831e9923623ca374c49822a2cfc6248b0318e71cc434a908b0791312659f873507921fecbeb83771182232c0e187fd103a4a2c1cf82d9028e56ec9674c19991a16846564c11896a1cc48454bf797ea16846034bc98662576c0164b3f822a089c260962906ee) (q (ReplayFast.packedGroup 6 0xd478b80df00623904038816907920f2c7ce401f803e00c472084911f3a12347d1846f1f4a031c75081611f3e024eb42882110565a3a03accd51e71007e03a801f29c901d603a8f9d025a131c0638ea1006a3c5c06f80311c823e9403880011ada02240b488d70f2a02840498f39031a11a4ade83db0ade05540d181a51db63e6c19a875e8127031c7508fa5006a3c5c06f807111ae1e640cd89351f46024c0df837480eb00c41e58e40806b00d47d38589037601d40b4916480eb01d47d18fa50062390401a8fa7098e16249828f9d018e3a84038809f1db6037446b879510565a3c73c8f9e813f00d40ae8fa6812b20944268cc0806b01d47d180311c823e9422880c71d4201c42f4809f020a061479c81a1012a030c0ee87cb0f8e461cbd28edb036e05d47ce8491006a119a0bac0c30bd201c40d081dd0f961e643e3806708a2031c750800125320024005803503ca09a2082c09f0062390403a8fa31f4a17a42e180c71d4234cc2488f9d2df6144456f8609020a3b6c0ba8fa908723e7a04fc0311c8201d47d18fa50bd212b40638ea102d234cc23782d509c621348c397a5013d0b5603a8fa3006239040b480c7018a5f9c7ca40758062390400084bd091a01d40b482d480eb00040188e41091a12f403a82d5811205ce00f846680eb00c472080751f4e123425e8fa5030a3ce423380958bd6031c7508071077e0f341e98f9d1f3e144404a40758b122342018cfa5018e3a84034803102e63ce405d817100ea004c7d382d51e2e162484b8f9d0a220d6c76d906b0bc249521add6891a6e495216ac1731e7201d47d380c71d4205c40098fa506ea06fc049879905a9024e3e5809282e705cc2198173085a3e7426280c71d423e8c009847d02d205bc78b81051db60d6c73c8fa686b702fc256835a82e700cc0b94175af4a4304b4841739f3e3e940638ea100e23e8c009816902de05cc0ba8f17020a3b6c21184351f4e17a420b44358b12131c85e442380e2178420b8fa70b12427c01490b4882f12dc42e92950aad04160d796892162429c078971521fd01d60638ea11f4a01c405d81a102e217ac00981dd087e1f2c7ce918f2d2210cc7cf403590563e8426284c91f3e3eac35197ac8027023c7d18f9d129e1e0c3cc918f00e2031c750803100263e9408280c71d42037403a4013929e1e0c3cc80bf0a22235c009803487ef031c75080710a5e5a4c76d43cb800212446a08067079a47d4912435b80b2031c7508071000203740d591552c1e0ab43d084230f0234ec79c42d5818e3a840b580df00e23e9446b843f1f39024e0009189097a031c75087b50f1a024c7ca9281058e0d6a049c0c71d42037c0cd87b502aa15bc000918905aa3eac04990c71f3d024e0cd805b00a612e404942d580e20b2416a8f9501823e6a1bac0c71db63a8406f8071087e3e7446b83750f290306060929a87935a44a8488d6878b4e8c30443758f3e5bda039c46f092201cc271432f833a4a7c0b687c685b710fc7d141e5855a02da0b6c82b0f3e104c00991c682c310e47d4415988823ea2063c001231501c603880b980663e8a038d29300e23e74047c00106a501d676d968f0a5e3e7a038ce411f52113421c8fa510463e7a01ac47d105100ce2258fa8800f4a4c7204001878a00d47d380cf1e72034c7d185ed095a02e402c808f09c6212c424884f0f021f3400395e300e2000401982691ede1f4c7ca82db00e9001e0638ea1019e3ce400380a502d205b41e4408f81a63e8c23e808f1f39031e0698fa3006a3e9c0678f390bda12b405c803102e20abc7ce808f1a3a01c2047c00701a63e8c054846f08ea4c0c7d040078ade031c0ac8f17000e39040b68374800f00d400386ef0ade05642c785b10e863c5c063816901923ce40b58ea1011e0c2c17f804282b3001c06381691d25031e1ba80c71c82034c7d180351f4e12b400380b9014a17b40d081611f36056476d82af1f3a174440887cf03ba04ec0f242af88fa34744a74161806a3e9c3a5860f1f550566079920e806b05640b08f9d000e034c7d180b9014a031c06780351c823ce47cf852b0a723e9476d85f5033a0c6475082af0f061e148c387cd2dee4a7c78b81691a410abe0698fa3129e05a40b693791e2d05660678f39006a3e7c29585391f4a04ec76d403582c23e740638e41006a034c7d1847d2d1e20b4941878102b105860698fa302c212ac18f416183ca05842a480070dc61bbc0518041055e150c1e595e722890abe00386e30dde0cbc07985392b4905861ba8f9b0386034402083b502c207962218fa482c303447ca839d0566067c0638e4100b2001c0698fa3014a028c2fa8161027a04ec7508edb0a7245647cf95e700a60efc3b2416180b223ec3b5409f9a523b6a039c4a91f41001e1578fa500e6034c7d180b9014a031c0678e411e7217d41fb8f9d08fa001c0b4817102da3a8478b81e502c23e842b784a90c324ca2003c0c71c82034c7d183f71f3a11f40038f9f055e3e940678f390bea01cc05c894f0f0a1e1c3e6883f09c6027c4a5813b07ff14e476d43f7800e0c7e2168f9e800f031c72082af1f4a01cc0698fa3063e3e74003846f08ea5b0c7d0400781a63e8c25580cf1e720abc7d2807319822134425918f25061e040ac8007082505660638e41019e3ce469d8ea101720294038815902d2) (ReplayFast.packedGroup 6 0x10141a980a31b3500262b286850e821c1c004802f2fda247c1908d1e805f0024342873f0aca00bc855842d0c8500be01785650d0a1cfc863841d1dca14d48a7832100621bb4183864480631a143ab85650e0e19aca15958324861d0439c8ee50de200c400d80e9064a0c4c8b590150a9a18ec253965103ee38ac4ac40318c4e48dc39c92cd2cde3a42017c5650d0a109400487571dca560c018842d005d00c61a3838f03ee00c48ca8f5c80630d1c1c786b1227100be77283470e821cfc3ab95831d22190c1869015215500465c59537186900260048231001208b4342873f0aca3b9438387570e72107429880091226190c3768f610a7210943a0866b2b060c341a380112a5a59640168b352a5649542539651071e07dc35885c3011a2ab401791950d3a3a2c49c92750e021bfc4ba92e8805f3da47ae9243003f50ac009c54d0649004605581bb166a00b2004c6850e7e10b4325400182c20002003c8270f360422000c0330002002479c8169002633547204001800e00040048f390362031c45e400180123ce40008007036207cc0638d84800f001c7d08f9f1db60044b4680c71d4203740038fa1078e12c40388001105a20c494190bf08b6226c9a796f72e7a0c5c7d38f171f36018c4b78d4f2589004676d80071f423e7c23780111f46007c7ce84791c82031c75080dd000e3e8425880091e7201c401d8d3326c611240b48f171f4a068c46b816d0f29007e76d82db002311bc0638ea101ba001c7d08f9f078e014c0048f3900be01c4000847508e239047ce80472f4648949b181691e2e068c00880c51f2a0a4414d8f931ede430c10087688023068c0638ea101ba3e7c0048f39000e3e8400887a1230e460c0178155055a15dc7d381b51a8e133c7d582b505763e541488f928023068c0638ea100e2583a004c009003e3e8c2f680c3000e3e8425980c71d4200447cf80311f3a00dc1e1847109c6213421b88252d063e92018c31f0023007c0188e4100123e8c2f680c30342001c7d0807100020f1c0278f9d02b23e9470c8831231e1f3442680111295013e0038fa1078e002400f8fa30bda030c259847109c621348c78e18803f112400f403588f225e200fcfa5000e3e8421f8f9d0012031c7508511078601c4219919d1f3d00260038fa1001212c47cf84a9010d002601980c71d423e9c0048fab000200d47cd8067009e01bc15c93b503763c5c0b580df037e3b6c0cf801f1f4a01c47d185f5126a0cbc18f8f9c809f3e9c0298f9f009e0ffa037cfa700123eac26780351f36067c00f8fa5000e3e8402f80c71d4201c40009191242220dc41287810f8e01bc7208061007601cc0b4816b01123c5c23781bb016e0b247ca839d03c217d47d18433087e3e7cb428f9c80e7067c0038fa100be20dc3e38071129602e2037c19f018e3a840388171006201bc06081db04ea3e541cc80d8801300247ce80731c8210fc018407380123e7401a8f9b0582007c7d2842d1f3e014c16d819f000e3e8402f80710002030c2fa96ff11b220fc008c16900e63502004c01f1f4a001c7d080c71d421444008804f0012014c76d8f9f00ea11c4043c4331f4501d60038fa10786031c750803700e20fac4108827103e1e6c22c81070ade05a40b594011e2d004600f8fa5006a3e6c0088067818602e2008c0071f42017c0cf82c10786031c7508511006e01c48c892111a9a1e6441291a30f8e0fac23784791c8200ec699965102d209d406088d71f2a004490392191f2500d601980311c82007c7d28fa31f4e001c7d080c71d4200d47cf808f1f3a11c404a84712d0900d6000806112de3eac0e084cb016e0b1c142401f803e3e9a018c0c71d4205c4009401f8a563e7c0038fa1018e3a84296968d01423b6a003c01f1c82001c79c80c71d4205c403a8012803f027c2468fa3000e3ce400f8fa70bda12b4061846f006a341a00fc0311f3e14ac00f4031800e3ce404f848d1f46031c75080311f3a01c40968f1700b6037c0cd816b02ba05d4082809300ce000415680b703823e6c15c82b31f2a0a44043826c82eb031c003812d013e124c0c8415d8956014c0618037254104b60828093013e12347d184ab000e3ce4061801f00ce01c400081bb016e0ab42968edb033a0842082c09f091a3e8c0188f9d0956001c79c80c308de3e9c2f682e88127027c2468fa30956001c79c80c308de031c7508071098e11847d38093034217b40ee84e302d205ac4248f17096e500476d409f80ea3e8c0038f3900623e7400f80c71d42027c295852d1f3e3b6c2558bfb01434304b10409f800e3ce403a8fa3018601c47d381a10bda024c0ee81691a65024e01a87c680eb112400f403580623e7400f882b0f3e5a3c7cf852b07ee3e9a003c00700623e7400f80c71d4200d47cf84491f46004c05f847d2d1e12ac0b4816f231e3c5c426838d113100d621b801e8063056400fc093003e10b47ce401f813e05a404983d3098a00d478b801f1f4e069c0638ea101be00c47208fa500e2235c3ca80a102aa15bc232848d1f4624d403a409f8062390401d801f1f4e00d478b8fa5018e3a840388001011212342488fa31f3a17a42888553018e3a8406f807110be1e5c46b816b00e9024e0188e4100763e940638ea100023e7c04f808908de12342488fa301263e7204fc01f1f4e3e947cf80c71d42)))) (q (q (ReplayFast.packedGroup 6 0x5563828729258204bc1c79008825f1d5c921412d8d4652d2084c0bf055d041e0c28cd2816f02dc58c41058c2e231207dc46f022d03ce37c8713117e4184a1e88c70eee23046f38889249e4d1c43094bd2b2e240411195651aea1384100834f0b964d6a078c2e52f05002633e800881bf1cdc8d5881d09a60e940e194c681b7594c4e2867281b3517454140d384be35aa063ca5f2dda281a060cb2b06ee2cea05cd46b251a4b1a05bc2211789027634e85bf0d2a0272055c369101102862da8567226a356204fc4250e16151c66d86e70dd6140a04ac6f52172203c8a1821d10b64a92049c25f044e0862047c23b000102261bb91fa810f13cc51340758df61ea4329407387aa14f2031c06500c64f0a032c67b2785018e540871f1b9a2a043a08cfd04562a6c3848711044a354417e802f0d624facae890172f4253146f090cb306a50d449e91e5077e0f5480981bf0b8640442588413106220bc2aa806303b23d540c1930705ad018e61496e3184d00be031930d184a00bc5a6806500c60d1c6e68c8105fa0c3c10e8709011a019c1b28bec80cf0b94b3687db102a0944b3991fa80cb2e94033961100ca018c1a58071ae420002037c67d1fc1019e03186a100cb2e946128063005e2d340338c810d2608b4b6c806480cf02346128ba505ca1bd4b988bec80cb320cb08837926d9018e0318c81190e013c1be4063990e00bc2998b4c809f2fb40278c25190e02341b2929480a70ddc943404f990e014c6428399062e00bc5a689b3136a1feca86869d1182231c6eb92871bce1ddc0d682b30d7e12b40628ce7243e0e1c1a78861009d014e0198c86809f14cc640403bae4201c2017c02f190e023401d9294805f00bc612803b009e0d24642808d0d3a0a0464095f90d6236d4205404f974a32140178c25011a1a74350834b0d625844b908d7d081500ee1b38bec806f0234a3f402f805e2e94ac68c84805f00bc5f64033811a4a52017c36b011a00bc94a8c86805f0b8c1cc8275011a0d1c1788d9328ad00961b582df06f252da010c4ab1e91006e004801b05ea00840328061004a1a4c154402580c2019491a82771291008600d929300420d4c068843b0886101421682f50012183ca718a852a6615d45bb835301a2029405390a506265b5499786450e7e49ba010c0210036002432382f30dd61b9437686df0c4e0094ae6834d007a462cbff8131014e5be44708342804b006c325873f004a462c6fd4025814e029406880cf22020eea010c01b05ea002401080250c8e192c179930f0c4e57949b59605115200ca012c0212526006c91382f5001210fc202844306a60344067843b0f62009439f874329d21844a998fdf1eee3efc13e8e5e804b1914998858503320922010c01b004201541a9803d1bf500860688f808037006c01f8055014600840698025089e10748494025803600fc02a80a31b360084a7c80a71ae21cb40358dbf01521ad406980a5128a1f4c94980090ac20094afa904b04f62952012c6430e7e1cecbc4926f002d008600d803f00aa028c1fa9092803701ac6df803f0012006c2168443004200940178055069a1aec01b402f807e10b42218021002e149a012c03f003610b4221802108020ff421f806b1b7e002494980550fa625140178025228a0ed2012c5270df21aec186822d004a317401d818f1a6e03c4023d0c50a7d00ee7a891b9116249c43ac854f2c3629fa017c03f00aa1aec05480a5014e25143e99293004200a40358467005e3eda010c021004e55ba017c399043a00bc186804f0df23cf401d804727d6059c23a8715118e1f74029903f1d76152c2a781e280a7193c129404fabea011e79e803b20823b2419b8e8a806f00dc000403b9f76412c327903c806f5a6480c401b80d6006c5158dbf007e002402a87d3128a029405393110d7600bc00b8033abea54cc7f2402f872e0ed200dc06b1b7e00fc004894500361524224855d0ac24a4c02a87d3011a029c054802f01d203c40799151031e1ad4019402f803615842ae806b1b7e002401f8055014e02a435a802f011a1f4c94984490a922514116830d068a45141dd82cf006700ccafa89971bbe27e450780358dee102a019d4870063224cc57402f807e0154053850500520084035834d061a1c3caf380fb28360d0a00dc50500520084013806b1b7e00fc004801b086600bc38781312bce47941a185c3061a0dcc4a280db266e00ca017c01b08662514282802700d636fc01f8009005e14e4074812f01e61f4c304929300aa14948a880a70d6209b41cb8f512d5e0a0c0e48fce805f01ac6df8505005e006c219894501b600840138009061a36bc0188033abea1ac494987d31ea23b2478490351eda412c745819d02e224d2018c0290a0a150401f80212bd60c3407d81bb0d62170c4a280170fa600c43ac9351077500c6282952d004b00947a8402f803610cc4a2806b1b7e087400486df0f4e14dc321975d0c121ac43a1869328620c34b2881970fa600bcafa86f31ea25abc4fd87e520ee0b84b57402f9d924114784903520a23db4745904f027206ac2f58034803700fc20a40098aca1a143838739001200bc00d8505240203a407986f1062618ec20a402f8012560c38385650d0a1cfc017932f168e0d4c321402f8aca3b94342873f005e00fc02a80a5068e04d2017c64b0c8a) (q (ReplayFast.packedGroup 6 0x1c3c27c956d077e5c3cbd9957f0e861cf420183b313fa448c1e343cb89f20ecc7e1401d803a010a1e4c2fd22a20bf41e492e50d2608b44fe977087931cf44e143c3878610041e482fd2aa6157c27c95ed0e1e2a6c1a394c9015e085a1e4c3c305fa1c3c27c87430e821cf42dd85bd25ca0f3caa883c78c5a344400ec01d11190f0e2af94b30e82445a1dfc3f32e1d0ece098870f088610b4900439da71a4d221c6c38d18fd0e5e30a9830871b29bc2a68c9a86eb0634189435badae4e5c1524349805216fc23192931df9076e6fc86d503b50d0e02896f0866f0dfc75c433586fe1dea197d03b2092193c7dc431f843a4f02086c511021a1564179c8510f390b1e4fb89f3058e280a174c2e105ca2ce216dcd9321290b5e1b3880e85ab0db44678fd2859313e4a7942c785ca33b215dc2bb13e228340e98a14857731ec20f8a8885732c4c0f58b1883131d0c0c442ad8d3a32ba083c107030a41ba0a8c1510aca03ca154c705224905460a8803701e60ab44fa85a5055228cc0fb98a503a60aec98e88152cda0ae451e42bbaa360c941c78f5c857319f407942a981e61d5c1a5949505521cba156c0f305720aec163875705590b1e16382b90576282c0a880f3146662b4a758a1f2a9a1c241a382fd2992023410e80670cfa28f2163c2b914160544079930d0fa228cc51b808d0dee541c3a591d68577282c0a8803701e61cbca8d8a33064a0e3c50f82df29d640b47f885eb22c6588c7ae42b982a200dc07988f9055e28f415c867b147e1bfc35193f327ea4f1c2e185c714724c34af48501064a4fbc5b29430857303cc0a880370e5e546c5198a1f064a0e3c81682e51fe24874b118f5d0bd617d48d442af8cfa2c2a156c34b292a0aa6350867d043a28fc9648a3c82a303ccac2856d147e0aa47268a1f04760ab433e8a3d02a22752156c0f3055215b439742a981e6561451f856d0eaa28cc88b83252d950a6e8c28ffa850b15741d942798b6a5df427e41c58d3a545a079c285118e1ddc0798a35038a28f413c80371c061a6435194e3147d09e60798a35050a23040e28a3d14861bcc1098a370b4e203414d8a43050a22fc83088c70eee23046f380f3146a23d468d8a391482114c13c429b94860a1445f9061118e1ddc4608de701e628d447a8451148209e637c869d297a24043438dd90d7e1b040d6862104f2137c26b935a850b1fec52140f3838a28f45218a4101e600dca01978f147e11449fe41c59486071414287fb1182379c44486f90536282c4d18a408537290c3fd88c111125cac52041c5850a28d452187fb1182222437c8a41249e5d1c8f5821d038a28da148c8890b4e0f945f288de850b290c3fd88c111120a141488116850b290c07087fb1182222414298a50aea0a4610e924f14810a164fa8a430ff623046619037146d0a0617297dc81e737a4444976105020a1434e82050ff62dd46eb88c70b86171c3bb93870d7e17a4079829106fa29e452d8a6b0e16109490a85012d690a463fd88bf20c21a7494383732a1a0b641028575068a089460888ff14f2296c53586291bdd03ce52688fb01e50a1650b837d249e08745ba857514190a06bb082810a660bd44788a09046208a410282fd0d3a28646eb870d0c46171c41c8a1285031fec4638873062e5d8429982f5045254dc4cd8a1884fb13ec896828a84f708941554277845a53220b6c7fb0df21a74a869295118e45049438dd7056616ac3bb816d0d7d09b61bf94d480c70d1c03142698ad24a2408c82110cd1089ec4398151ba6046418386548433389c3119364842f13e4106950a8423159c1ee42018b3a49a2097c755025d041e0d7810683cb1cc43db40cd820203320f1d3911da507862008cbc83b7169c28d41d1888a437203cd5b300f106e62de906c836f0dac6bd41b18b3634020d5c59b2c99069e01184ba834b06e48ab41a389aa0f820d0c2fd316d06761b291f883371f94bc54199af3a5d3a0c8c5a72811063617e959c817b14a405e41838a9a37e41f293b882eb554c3a0976482e3136c303416d818a12b44f5416b8d3a3c0a0b3c6c7296d021e42a9209010d009638186a3004905861bf809282bb0fd495d4159a5de496c238914282ab533c1b5939d102900de01b8bd302aa301c0ac8c0103d615d43fd821d118222249278c0482b30554603816b16461be4170980b025a1a64a718c0282ab00dc9868bd2811f5c840474037873205640aa8c0102ba00dc603415582b20e640aa816b16460b7c1cc826502c205640b38b7c82d71a4c299822d180e19f4585964722d6489c02141678cae00bc37b947e82c302342918cc32af505660ac8c0702bb1fec463877729ea1a746024159868e0024a64821d00ca30041a3870905fa50bc601403b8cee5c7a01bc03716fa300c51d815d04760d2c01d4037980a1a740ac8c0117a60b940b08c050c2e555c360821d115a22246f380370c620db41ef8ab52b463b2c5f09747005d05861328159006e30020acc6772e3e2c8c5e98b7d2b1a30120aac017180d00de5be8bd305ca00dc60386fd042d00de01b8159215211340aa403797a62df417286f5006d05765be8c03047618549218b7e82b328ec5e987d103ee5edc32b8c010fa22f4c1728ab506da2df498e88190eee1b1426986c10d321bd4921838f03a2352c7af8f5d0b2e55ec17887212141) (ReplayFast.packedGroup 6 0x398c12787171c8d09a6086918d052e0a4c02d805904d2388470d8717049e3872134c755021a5dcca1881e503db162c2c4940c83cb5014a0e9130821b017c02c805d0e6234940868cdf03ca33aa086cd2504c61cc4042810d059a09cc00280b508d10436692883d00be01746868d8b112e49f46c74019878a16e43aa856d04fa0064a7d810d092e0614308410d8b72065c0f683528033561413e826902f215b41e295050b7217840b4805900ba59440ca80191a3e04341e38e570f624e2ca188e491d12193c73d43c780b201741e38e531c261ec409c8e45047623ca1e3c0a100b2017428889331312255c16f834986f20552086c05f00b239d473f8e150272043213ec56d078a16e43aa84e904fa4f640f683532526065424e83492f210f163aa856d0b725fea176c9290e025762147c96329d62532050c2ed286602820f2d41d03c907169dd8d248143017c02e89ed079202844de83c5114a3762050c2ed038a278c1e480a0838b0f244f681c5124a35a44538805078e251c1478980878f35a445387f1078d0f263a1873b13da071449282ed00be016402e83c913c65ff44a3836f1bb20b8484143c993da071449282ed00be01646b488a1114e229443a88810fe2211c47383c7128e1a544d785ab086212141f2924f09a626f410e93b70aea170ca738960878f016402e836f1ac90a3e0e2892505da1d6402d805900ba0da41b0836306e60bec4b092b3068a33f46c28165076e32fc1478e1e878b0bb43ac805b00be21bc6a99775139d07160e283c505da16e40f7875900be016403c87ad137a26bc4f683c70b4e2104242848709a60f9430689e303825ff43dc91331a4907164a389ed078e22ac0e243c780be01749b943c585da35541a2896113da1c0402f805d279a0dfc4c042eda61a24241e282ed261a273c2cc805b00be01646e488710f8a0f1c4de804d201e251c492836f039a05f21e3c2ed078a4c344e7805b00be372443788e910d6215c2e3859909e6153428b80fd1b0a2584bd48980878b4c344ed42eda61a0bb21dcd2591bb10bb64ed82ed07710efe02f805900ba37446af42ed85da249402f805d201e26f404686f713da376443a8809077e278c3d7894706ce26021dfd565013a251a176c9db0b4a0bb44a389ed077e278c02f805d0cde0da44c043bf80be15c4c20834502f225847ec89ec8773017c02c805d135e357c420886505ff37644f642ed86de169402d805905da26f437b87370f8a05fc080890885db169402d80590b5e24240e6817d0f8a1cdc37a89c313c501ce1b28600806700cc17681eb2b660bfc17681eb0ff6230444480330c5e045c10e863707be0bf403942ff998600ca176c0330e220bb43fd88c1111216f408c95cd043a55c2176c6f905da0bfca338aca85ff1fec465881d0df20bb4aaf9467157500ce04682750c5e0df438782ff0aea36146fa968b043a5b3c07e823306e6083c019945b06ce1e4c38c943b11821b5442a851717e20c2e212906685ff00cc1b589312ae609d4c5042ed84420dbc3b993c1011a165c3678715118222243b7863681f703ec10e82ed06160bfc1b78d4485ff0c2c07d821d05da0bfc562836b05be1fec24088c085ff03ec10e85a305fd0c2e176830b15221be42d1830f955a46e2185c0fb043a16ac17fcaad0ee50bb623794812e5a4a5213ec4e9253909ae1c4905e84370e24a5741f58d461f9a0f8cadb1842074c63441e38e023d4a051cd1b0ba6122ca1883c4809b028c20196e10aba078c11295950146100c27c988b009a5a9c8628054809b078c11280a307e655a4bad801d0802013427c98451a221c1c1a6956d0e821d0cc45900f234a0a3c16681f504e5078e051840307e63394aeb8ce501460fccab4900f0146100c2ae8cc3003a13e4011830f03c65d3471f8e5b014a456410d81f1069a1c1c6e7952c83e300748a29795201e330c08b826b014610041ef855d23820eec0f88d3d2d7657d41dc90628437403c2ae827c83c70074bca92d5201e028c200855d198613e413e82ff07be528421681e3022e569436f87070436149c12c867f0d6257d48318fb7283e536a135c43f0147157400e92f727425c3c3d287430e82028c18582ed0c360efc135834d081a011e20e82612daa011a1dfd3a12e1e028c3a0830d2e890bb63e980a284d70c348de40a3a7421d042ae87a525ee007427c826b05da0efc8de92d5243a04d405143bf803a4e843a1970f05da27f41a6830f8aba046c0d0830e85db09acb8782ed231509ae9d087432e72330c69982aa81470d34383952c809b157400e873d27421b7427c86e90dca590c21682c8803b13e438782fd07920074661855d00e60fcc05186e50e62590c2358005077e1c3c89f92d9009a1c3c13543bf809a1c3c2bc826b864e38d2051c01d05fa0f24039870f09f208342ae96c10af204c48a680a304c101ce2ae870f09f24bdc9d0970f0f4a1cf4024820d04d6344403990c504c109ae2ae84f90af25a9c8a38131026642ec2ef401da01e0efc2ba855d19860bf427c8117003a1484af683df19fa09ac1e380ad079509ae387873b0e62010c73594a104d60014b24832708510f1e1e18cc307920bf438792e50c261ac4afa867f078e36ec0fb839d1ed90f1e5029847208a5c5c8a194da803b0efc661870f09f21d0c39e801c877f157466183c905fa))) (q (ReplayFast.packedGroup 6 0x46fc6ec800ba2ce25ea003c0a10032017c02e896313320da4072866f06fe032413b89948007017c02e80071bb2229c45288750f8a2014423800b001e000c048400f801a028402d805d1222459c48a400b8016006400681c50142261474e89908017017c02e8dd9114e201400c800d038a016c8b380371d3a25a2003c0a10032016c02e897b133227648b3880511d656d4ac281788007003c005800300b6017c02c805d06da16ac21890730cde05fc0be81cb000e0fba048c0a1001a00641df8099132100660068925003216a42d589bd198626ba00cc0a1133a0034492836d00b6016402e8091128e06dc3f787c30031024604889ec812f0b94a3f409181422674006892506da017c02e919b0142267402f805d001a24941b6866f13c6016c02c86f70d9226f434688a708121f14a45401982fa072c484400d80321fa4432800d00be017417f4019801a00644a380a10136267200cc00d130200644008875012226bc3d789e31ad227b2048c0a1001a267400c91bf06ca01344de86f70b4e202a00cc0a1133a016c02e9166801b028400c800c804f0de402d805f1b92482cb2f400d804e0d1c013800d00b6017c02c8e6902a63cb2013c00d004e017c02c805d071e025c048892d129a0de47e58e6d05c63fac161920c8123009c006809700b6016402e916710021e2c05881b7012102c62e1805b00ba459c401886f10021e2c02f809b12763724af489368137016402e81b6812f016c02f892f12c626444a8836706fe476c401880510de23ac6e49107131e022e2e195e8801b009c02d808b0b86003404b892f12c625441b391db22b65ea204bc00d0116170c013805b00b201740488097051d024602d805d05da24b2006c00d011649543848d2500ae016c02c9505021e0d1c17e94c91c464bec849910a801b022c92a805b00ba003404883471e3502464b1805b00ba0e3c4a8837f1e3900360459255004e0244006892d00b601740a881d905be3c2c5a98f18801b170c02d805d2bb20ddc37f87011e3a0e3c0e0839305a23c6c78a8327001a3b32045c0270136017405880b30116016472c81851e8204f44b181d911ed04f602e80b30162022c02c8e59030e04f4a82838f12a20dfc7e6413d804e02cc045805900ba02c472c81851e8204f41bb81ba827b24ec49781d911dd02ce013805b00ba02cc49d892f125a459c3fe88152f8623ba059c0b300be016402e813d12c606dc3f4906110ca52b44bd413d804e026c059805b00ba0d9c1b087fd102a200443a878b100a05cc09e81a48377016c02e836706c21ff440a955e834b016402e81b7133105ce02f805d0bce0e840adcdd9133104f602f805d0d1a1b2439b40b38162022c09e80b30192054e0c39504816704f405980c8827b0de490d40c992a20ddc4a640b380b201741a38e4e8163022c01391dd03ca162c38391688117009c045826f04e202d401592168123009c04d408b8116017402d8f292dca009c27782f11e421af478c408b80b6017479296e50d32022c2778f21012217a4791871f1e4d022e013808a8137016c02c805d132200dc49d8097a2ce20043c581b68117132434c96e51a4a016c02e82cb1e4202442f68f0b0192571c24a81730115024602d805f00ba264401b89d922ce4964345402781660774058815300b2017c02e8e55004e39b44709192804f017c058805903ba009c09e8e82804f02cc04b81dd0162054c8a7802700be01644668e6d0122159429f409180be01640a9914f1c2a017472a84bf0122026c02f80590c9a199c6668e46827b009c0ad40b3812e0774058805900be017472a80b502a602cc67f40b1812e02c405a80b309920e4c0dd81a48163009c04b81dd027a5b9405881e7259e48740df41e780ba0164b728cdf03cd06fe898802901d642446bc8464816302c44b241a583ba5b9402c805d19be025c0df9205071e06949678709140906fe0ee8027048d04f604b90cd027a36940ddc1e5004e077402d80591c5a09cc717413d812e5012013c09703ba1c1c01380b3037606d40df815325161594be64027812e07746d5870700be016467581532262455c2c380270de2177c02c805f00ba395405a84cf099654f409e817884e71d2c712424780b2017472e8e590e9639420adc74b1d0104f669a82471c8d025e04b81dd027a16cc02b928b032a054c1fc846304d104f602b873101ee51d434a977302b6383409e858b08c647d438d8cc5041a4cd209ec05f00b239b4741874b0e8e1a7402d805d12f657644cc40978fa204f404b808d00b6017401b802f06ca459c37b88dc827b04f44c84269861a47d209ec13d130907b64c7916712d90776042809703b9079e8a785450e0e4cec2a38e9501664dc20eec05b00be01744c889d91bb2229c4029167006d025e04b813d80b6017c02c805d1abe21048df83bf024b25ec8b38998812f016c02f805d130a26a46ec88a7100a459c4b4401982d20244005809700b6017c02e85e10eaa16e400c810d231a049414c81e71e3e061c0c28ea51e7e158c7ea8611027a07743e5843f0f324a647e841e7821a1d54bb985b904e6174c3aa810d0b720a8403f918d00ae07b40f38789030a2e7c0158dfc83db16e43aa90f4824b1d5408697730b7209a4b728125286207b409282738eaa5464a8993d684d309a402f8059021a463414b8e3d0526) (q (ReplayFast.packedGroup 6 0x561464a409185c20b94598405f86961a84038405d9be207ca02bc057261a02346118beb001231e402dc6f501e1015e3aa856d222d011e3598523008e4984bbf8949124e27444d88e3712f9011e88484f9022622e408d8d9b08024a442ae81a1226a44a497280472125014634e8b0480730b5c4238d5e801b01445338a8300720034a498a5305ca516400e8a3080a32a0c0068a5302a21bdc07880390b4e16a452f8a070f5e027453e403982a200345298377143a557c40a87fd1bce2a0c7be8f310dae5c2a013c6f712e100360068a5f004e29f437a8039143a014411082f7140d00e60068a5f004e29f40a8890b007228c46fa83450aea3614112805727120a7c5338a07288e0f941b4809480af00e45188575043a009c53e800d2e865aa45414039aa7e00e4380802714fa003452f815104da4aac471974300ae185c541405791121bd499f86311bf213c41ef929114cd009e0a8805d143a015c29394e1004d015e0068a5f00ba015c3328a67150654fc02d405780ba2874170800d14be242c10e822900be299c37b85a700ae2a0a02fc6791bee157482e8dae80bb054411698410aea017c293400d82a2003453e94030a4e017450e822d0aea017e19b8a3080bb003453e94030a4e53840a88027aa2e22b46f39161150500360a880910dea003450381510d2a009c10e857514621c0401c91ed14de16c44b58a82804f05440068a0706d2017402f802680bb1a540a8800d140e0da409092b31582009e7808a82801b003453386f702a201745378731004e1d9ca0187af00be538404c402782a229f40138091943a055c541405d801a299c2cd805c810f0dac1cb405fabaa0034046403b810e10ac43d8d8c801b2a0c2918a7d001a297c04e8a1d02ae0542006c46f1216017c533800d0075017e2d3805c801b621cc0a830700190176a9f8a830dee024452f805b00ba29f41f290d31e0a42dcba18a6f29260a7402f405d845a0172048c151012229f43d78099943a0d9c2054091aaca027450e405faa7e2a0c52f805d14fa621c53383e50b4e434c85b84d32e864f84a49405d82a2126453386f70b4e016c2b898410a4e0cdc0788a31068a294a02dc5a70dee054450e8f7d05c20d9c02cd3a720e644bc3bb946480af28740a88f7d06ce41e2028ca1d0442297c028807914ce0f941708e3a80a3287402b855d1ba60f7c028405794be299c1f2805184425d0c170953a807729f450e8a5f007601446e28a0680a32874541822100f2294c06981508077287401d836702a100ee0018a7714be168c53e8a830c2e1bd448388091016211443a90e70076299c0288a1d044223141ef83e70aba1e946e98a6f01b250b450380c72112498c6e4848509ee096c12e81490345014653e8a8314be00ec0268a66807729dc2d186f5101221a4ba34027813a2a0a00cc3b12c0d00362618d7f044a0a12005c05104a9000e0138003001a000c00c805b00ba1fec46087fd0015009e00180190732009c4ef87fb11821fac0d285331285006600180190e2a1be400140198032015c4608059000607ac4ef80030a6600ea02ccde700be01746ec403b9182379c02f805d1bb2000c0f588c10fd6277c4a1800300760bd202bc8c10fd6006402b85750077087401d40578032230444480911bce35a44a1809b00ae016c02f80591bea0d1417e85751b0a089410e89dd0c6605e4309870d0de202647968e69030e049a04dc10d0389026638680ed07b200b2048c8c10fd6000c04885330aea087401d80271285024601389de8077016402e8286804f000c02f805d26d21fea00cc05f00ba00644608de702b500663fd8002801b1fec6b18d6880070034050805f00ba000c3f4886502b5000e050800d004e000c497836f00b201741708288801b0034001802706da006402d805911de072c01d8929288220543de8d5d02fa05dc49d859f0b5203f449b9071126500ee001800d00320d1c01d92af127500ee001800d004e016c02e8d5d0f7646fc8b3892c801b009c1b6805900ba0b7c006803b051100360068027039623cc16f805900ba0d2201dc78b103247ca006c02706da000c00c800d0142016c02c805d0e120b8c0db82f10f1620641cf8373068e0bf47958d290679009e050800d122a000c48682df00b201740aa83771221001e1a391a08007001c00180190142016c02f8027007626444e0859f013200bc04887bf0f761fd4873857f0b024ebc2e186d10db21c1c2af801d0a82256c08f90d08123001c01d8003004e27042cf80a113220db402d8059012205f204cc9c1014226441b6805b00be016427988670123072c47e403b80321d54013800300b6017c02e803b114e2294402886f012202642cf8d5301360db4365409b814201344c440998006028402d805d03d900ee00c87550006017c02e803b1bb2024602d805f1392167c6a9857f1372170c00e84268077017c02e90e70076376400180a1133227244ef836d0b3e045201dc871100a028402d805d024a006402f805d0d1e00ea013c00d00be0174013886d10ea376449140278006003448d805b00be354c0268918800f000c00680a100b6017c003891512363724013886d121e21d400c800d04ee24746b48922807700ec0bc400f8dea1cda001c00d00be0174001800712460ee4007400780b6017c02e85a5000e35743e087bb10ea) (ReplayFast.packedGroup 6 0x2d646188c9d004a2ec2003c01101c20a641a382fd0e120bc40488d95000e15ac05794c9222e1d0410b956c80bf0044070829915d62b0c54782df00be2a8c1788e07037e2bb202fc011151e0b7c14c8aeb0dea038403794eb1fee51fc2e18aed2b0a5a9c0464011809a017c07080110d425614032806f012e0264046826f034a30bc1508a48812f03840089585011a017c35080650dea01bc561809715450046070930d00ca00445c58c33066e2f42008c0e100ca017c008869500de068c35182bb0b2e04ac2b687551d3a3704138412ba72a04aa15dd66d0729068e02f80650dea0044070806f15da2ecc17283792b7251fca2185c327b2325a032c0110d2a0384986834709ba019400e833e80cb198c070405f81c20a64575805f261a0d1c618806500af3274b65837717f10046070829900de00445758c5b00ae017e5d88121193a08ec02f93951861048632686a10cf6025461897c7262a204c2e190610aca5134a0a4057a61a30c417280570c9a556404a854926ad015e9868c3105ca327400e86a300ae437c360401181c201bc15d801108da048498683470e12532410e82fd0dea019caaa8c328243004423686f500de59b445682d105760044236806f022a218c070930d1716598c6194011857604842da80e10ada1d5488b91c100de068c4828010834703842b68755222e01bc1728011172e5164c11412181c215b43aa911723820aec37a806f024259b445681a305a30b94a7a947f0d3a2ed20d1cc1703461fdc61942cb85ca03c4a3f8b7a8023470437a811510c6037c0088c3281bf0b9406f42bb81c2561423686a100de0aec5688c1718b20b0e0e9826e8577038437a958500de203445682bb05862ba40698a688587038414082bbab0a1a84617938718690ade15d800c85431bd440387ab039a1534b9b40e181c20a84c238cc315810a8607082a1056e0b845af42b780de038414c8ca10dea202415b8c61194e1a740ac42bb8202076a15bc6951122329a150c0e105323284037966d115a1b0434e8ca684af088412b429985321acc14c822d01c201bc1509841244e19f45608c7f0a4e57d465386f7101a2bdc456825916e21b02150c12105320384037984100122bc44e68c7f18c2149c81b86f70dfe1a8c49088ad24ea48c470186c1095a03140d682dd02a50a66070806f00122d7c0238ac118fe09e637b82419572036429341219e2231342d58adc81c301bc94a824101c209e4090940305290486090824084f3090407086f90ff6230414b9467198609e2120c0e1048205b60b68d88848301bc94a40e180de4a5415080e104821a5403a988f1945090603a97cf15d90386037929505421fec460888901c2045c10e924f30450386070806f252a165c15087fb11820a6434a8241311e09e60378aef206e31f2120c4e90d2a446438682fd0ace09e44a9912d07f60904373911d08ad0a86299806f252a603c090ccc31aad038614c853300de03845d8831b252a603c0908d56853741945d8429980de4a540468cc308d90a5e6c48cc32c7d0a5614782e12ec204b4651406f9a1e0a641b48bd100de4c345ff406f85320da40378bf91a1e2f4414b80e10aea0a545fe42999a1e01bc5618aeb261a2bc407087fb0aea230410e8889249e2bba037cd0f053214cc116829b06d22b0c0378af085372f440378bfe85330a5c547836916410a5e1b3836f15650a563fd88c1111208749278bf90a662c82149c617063e15d2147cb5d040a2d6a07dc0fb31390a2634e8c92850f1a7460942858f5a021434a84e90836117c69f8f35174500ee2a6803a84fb0d94bbd42778b661a54042846307e2128a139d00f159a011c6228cc3184201346e28b3a84e31b9c14d403b8b8e00ea137d31d04bb2074007425b8dea475a12ac2e32cb9056630b8158848f13cc2e38ad326c107ce12c8af683db06ec2cd8b3083cf185430e8cb883cb167c40641dd8b8e00da0e2c2b725f10706a7b869d2d9106ee0dd8063185a14cc0d0cc27034230540318c2d0ff6231c3bb88c11bce1be4b508c2a8343018c61687fb118e06ec34a8533184e224461540638376068461481a52b0a018a0ddc1bb165e068461481a505e20b840dfc3470cf63f8a0ddcb2f18565d8461641a18d4606ec61381a5034230b413b864d165e30acc648de7115a545a076c0c5095a03b20d0c7fb118e1ddc0d09517165d06860d081bb83761bfc35193f323f906ee1b981a500ea30b40dd8f3313a906ee0d28709046a0d1cb4f40758d46185403a812d049e516a0d2c1a5034630b20d2c1a505ea06ec61486a329a608b459741bb834a61040d286790e220bc4718834d1fc5069661381a306fa30b20d1c565034630a433d9585005e1c145c4842528562f3c1c782fb034a170c870861f023e08d499792d2834b40b4663902f0bd63d720d1cb8928563ae20d0c533184d05fe34e8c7c82fb16dc14a97fc82f33c1c4a2975682ef1bcc406417391c23f5a0b6d7613045000e001834282b7000c0b6415580060e9a0a9c0032ab504f600196fe824f000c3b0412580061d72086c003106d03b600191f681cb31d45a4825f17d1036633c801a81a71bd417282d4819355ac18940c7857600cc8e940b389f2236a058d39106b5028657f8cad127e303204dc6f50dee2e9a04cc099039a072c61740999492074c5344095993a))))) (q (q (q (ReplayFast.packedGroup 6 0x1963fd88bf20c2231c3bb88c1062e1bcc2f0801d011a203404089730d3a1be4a6c950d1bae1d3c2e5839b05660192040c5e1003a58742f0801d011a1bcc3fd88c1101a0204c2793d1068a36146fa820b06a20d3c9f88f1a8103020416c950c8103020426993468103021434a827b055616fc04084a11a622e8cb0983cd28ea42d2095c6f52c1504a6112900c824336b45e54111856a0afc12840e185ca54a48fd40db99860232059cde71112185c33092e0812f1bd4a8e409589ca2502048c6eb0251019e38797f100c7013405940578b62001a008c0151e9d001e02b80110aca470403380072ab230ca003c01100ae15948e080971862019c4c686ff0d46381cb7193f3166247f41e181ad00c6001c60b83e52826549c44484ad09be136c456822f02a5001e003801100ae15948e080971862381c04a8b3080cf019c0038091002215948e08057012e30c404ac09d1869024600885652382015c04b8c31012230bc60b84db000e1f4403183e527ee30d2048c0110aca470402b800700ce1f440318b8b012e30c4ac280e11866305c35183e501b5019e00885652382015c04b8c31000e2cc403380911c0e30ca048d585309a0232033c0110aca470402b8b31012e0484618405780ce025c0bf8c790122193400880952b0a015c5d88379073215941728a6b071e07642a68f591e1e3fba04bc0090021024602b80911766488cb654091802202440039395012e0abc5ad4097a72a025a048c05700ce2ec49ca8c9c80af00441a397f90022019c048867b00ad0246190801080cf019c5fe80110652019c0958b7a80cf00441cc800706ee0d9403381112a9a0d1c1788091255e023416d4111825605aa033c007002204440d2834700ce02342b6872a80cf0044a64821d068e0bf4384836500cd0696003801102220694070808d06ca1bd416541a5800e0044088812b0dea2e1c078416b86ca0ddc0b58bb482570694095801106f20c5c3178399000e1a5c1c782f1012236648c68d17036e1a745ae41b78dea08848eb8f4d293a097cb1b41a5825606940e08b5c834b1bd400880070fa20de4a7591d70b864f6404641a385f60582095c12b0dea03c468b869d17f905fe00887d1000d04ae00380110fa204ac0088007011a03840e08c5e8257001c00887d11a2e04ac1f2817e82570de4b658d170d3a328c34c82e500221c1433d90e9025618c444488ad2fba3262095c0110cf6184ca6e4111823215ac0dc84ff2afd0386042869527b213a422f402581fa4272008c011022214cc0124065870e099c0764025804a00440328c3116ea327a032c0e1025600443fd88c11112493c10e8007310e2dd4032412b81c200940888011002e1fec46387771182001c61a89cb18be0bf41488c7d050204641088c9881c3004437c802502221fec465881d1182379c4448007134630d417280e08223004401287fb11962074048950d186a03868f88bfc815f0424146409986f6071a032c025002229240dd8db9182d0096012806500ea0042037c7fb11822224927809d081d0196008802503d618bc032806f1bea15d404c862b046502663868df50aea5a2c1ac8373061501be012801103d61fec460885511121be400395b31b0a0d142ba80fd053e0874927907d0daa02345368c7d1932154428b40658022009431786f9000e271c33f806503d60bf46c283450aea09a46d9821d257a5452032c011004a1be45ad946719450096012806f00221fec4618065000e1bcc04c875903de586c5ae94d306ce1a8c4038ca300f2500cacd8c7c813300443fd88c70eee019404c8b5d1932449c14a940318bd026634e80110ff6231c3bb80652a2e0364147406f804a01940088bfd2ec22c82032c533002100960088007004a1d640f7961b193d00960128bf880bf0b6426985c3174500960128c9500221be40038715118e1ddc64f93872a1a1a7462d82d90536082c967402580222d64bb08c9e802300440038025292e440cac0402580be2d7c5ff8367004a3284110801118c21bd4170800f217246ac3f8847d0519017e02f804d18fd017e5ff805f176e0dfc380801118c2009465083e512be329a02fc05f17fe001c008802519421bd417e85751afe30dcac080f080bf329c003806500220134ac08c7f043a2ffc630802519421bd4917861710d240cc61b83451b0a03f414f805e80cb0094650801118c2013463f83e5043a2ffc5db870106fe019444390611202329a032c0250c6e328202fc38d287100960088007004a08b424c8c7f2b021bdc5ff80f1186e61042ba8527066e2eda012c02516be2ffc653825f0d3a0d9c0088c6105c2011cac085c5225e4e9c4569464804b1bdc0238c7e8023004465083fd194e1a74003801119421ebc5af86910b7e274401286130dca18943118111284a149c63f806917fe458437b836704be229c6c887f1011a06dcad68c36804b2ffc0088ca10d22192410e8ca7000e1ebc5af94030756149a008c00700222d7c5ff8157194d004604e8ca6800f038498680e1000e009400887d70e82610a008c06f0022017c00380e1004a561414c8065011a02640578b310243559461a40af811a0de412d82c316ad02665878b8b175e0b7cb3681d3295101960908bb0804b0a640088007004a01945d98c3316b6025eac68ca280cb00440378e070d462cc414b82ba804b) (q (ReplayFast.packedGroup 6 0x4ae4c0e85612e22083c28786b10cfe42ac67e88d32099031e06380fb1986064a063c0c30066178405740c381f61bcc06185e10ff623044658a75103a031c0bf8176818f030c2f080fb018e036c94a40c381f6030c5999295015e330c03a81ed303a2cda061c0fb01860ddc0cc40c381f624ac58d82e50df21fec3e491cd252a232c35386a9103a47ec98e85f3018604f401b883f248e02ba063c0fb00662ccc3fd8b2d14ea2302057c0c706fa02043fd88cb103a231c3bb87dd11821fac44480c702d203ec17e810903760a445228b2d05c2545c2a786a704424ae4057950e821303ec084817705c653c482d94cf23e612bc06184e30582067c005c849001604320bbc0891639042644480fb0de60a44406810905ca47c458f4109a78a416a040d2890101031e06380fb02ee330c2b38117043a04243fd88c111121bcc31b83df0f4a079400341098de603ec3fd88c3118222240bb8cc3033a045c10e863702f604241bb8aae833b2a2455f817b257105de3fd88c1111205dc0ce8a892e562b2a0cec1770ff6232c40e80fb033a0224543419d8ff6231c3ee8256818f03ec3178033166600dc06397d6832745b40dd417781f61fec4608177111216a40c98a112e5629920c9c0fb0ff623040bb85a90376232c40e81cb1c620e920bdc3df2cd24e7c00340fb81f601d45eb40fb81f662ac38881930a9e2ab41be87fb11820bf4148945f0b7e1be442a88890e6a05ec1898df101fa043c3bc8517000e13c4398965920a9064e07998ad307505ee10e924f314103ee3178cc302f6403c07d417b8df2159c38a88c11112089c556410987be517c084817b0326066668191fa832706ec4c39291252a020427d890482f7517c0198b41165a2c7455b97d30bd64cda084d45f02f62cb408485e1006505ee17291fb0eea143c5584109965a4a1c17087fb04421be494a86a70f9223042d48109159d02062b3808081431cec05093df25264574c5d41658e7a1cecc5d8263032502863e9873d0e621ce44a283bb2526197a04fc7590b724a4cb2785612ff5019e186964e80c700e4b5492ca8073019c003819d188a3034006803915fe167c1b4814d00c61d642b0809f178a1c041bf82fb2dd61ffc40187f50f860fb418e817b0a4e047c64684250a7e170c761409f868a5d142ba4063981a019c003803915fe05340ce8c45195a02840668bc5191a1c3c6c283450aea37d403181651a5500e6033819d188a00e410b82428073019c003819d188a403c646859b07ae303401c8345178a1c041bf809f04222db41b391b0813f303417d837f0e02019c0038c8d0b3632b40cc809e8073019c003819d188a403c646859b027e32b401c803b0401027e87089b7026e027a09fc56113d1027e886926680cf078c57f8731033a311460689e50a0204fc5e2870f2bfe0bf46c283450aea37d4107806711b600349f88c8d07ae382c19f963d0b52027c44e8cad0332318a09fcc0d027e0cdc293413f981a0bec1bf87010a02078c57f870b084a60740068cad2ebe07340db85c3289e5a9c2a38549191a047c080813f063906de38090e1136e047c3c8408f862e023c293419d833a06fc1cc8b6d033a096c656419d833a001c0dc8c0c834f00ac0d3419d87324f6c606819d16da06dc0e08cac836f0e640db419d87324f6c60681e315fe070465698292f822054a08819d191907060e0814083c7078c622827105ca311460693db038247c2138c1e3188a06fc65681e316da096e0db8c0c83c7078c807825b195a00e453e425b83de158419941e3842232b412d8c6f09b6403c646800d1972066460682711b0a2f141bf81e284e3168c34e80fd1c0622b445a88551bce21dc28b93b10daa4bac0454269866e269c5a5852684b716cc39889e5010a5dcc34a822f04ee096c1d7827b2c0d096e398977313ca0ec4117c27723e90846108829d0aea2f146068337303a149a108c211042f170c846421180f21eb4100cc8d000e32e463794db1bc608020dfccad037e013404683d704fa303208cc81510264824830911e810304646e98ec72afe19a4c22905280732db401c808115fe323408081cd06de17840cc85a107ae03341088737000e170c3e29451242902066068c8d0b420f5c5b683671012202c43a90610bc232e4a6b869d1bb2376c22885c32bd2090a01ccc6f191a16841eb8b6d00722bfc036836f194900e610b83d7181a32342d08b6d0b86178412185b3123e051c8ea8bc50e1e0d9c4038857101646fcaf4845118de066426d80392366385c03481c3188a4c2407e85170db202041af421796da0f5c2f0819918de30341b392b484230dbca5141c789e616842bd41c19972204c83088151bce43eca56419d833a00745e241bf83b229f20dcccb906ee0d9434e82e523f652dc40a86c7101a34242cd8aff220632320dbcc4506ee0dac13a85e105be533c40a87fd036e5dac4068aff201e02320dbcc450d9a535c82b41a5834a1f8c5f141a58d3a1be40d285ef0b460be45ce41a58de64e4c5ce84db2fa20d9c2f08b9d1626013426d8a9d268d05ae37987fb1182231c45f877720c201945f1869d0df25434111874f00a60b64406889d06e60d441a78c1b15aa0d146c2820b2ac63c6a032c7fb11821c3c37985e100ca05ac0bfc0db101905ae3fd88bf20c217c4b45869d0df217ea040c3732d15) (ReplayFast.packedGroup 6 0xb9c0aa8849095a2dd418b83870ca2138a00cc5b301421a540429773045e09dc682827b0031013e005805f1816013c029809f00be01d43fd88bf20c2231c3bb950d29b252f416c84d30b862e8c01b80818016069203ac7fb118e1ddc0058037181601969c3816a80bf1fec46387770df2013c029809f0016017c4f08cab00ca15d46c28df52b6629ec11280fd021e3bec645877901e6001c63686a509b652c465a40658ff622fc830800b17860dfcbd496ab2cbe170c65a97b9000d017e3fd88bf20c2231c3bb86f9013e002ca8694d90d3a52f448082d909a641942e183731746017cb5293871739017e6c2820b068a0ed44548e0480a7002c38887fb118e1ddc02f807500a602041708b6116d64e1c17c8b4300ca0ae2040c7fb117e418404a808106e643c437c800b011102563fd88bf20c21be400597a9011354343e48cab24e6179494a4081801654340968bc32d6e32d203ac00b00be0224040809900ea0dfca868bc281130b648db808186e601d62b08ed080bf002c592800b2ec2302a027c00b009e0ac43fd88cb103a002ca868b6b1886557c02f404f80ea1fec45f9061118e1ddc005804f0ff6232c40e82e523e2017a027c04f188501d63fd88cb103a22fc83088c70eee002c03a856f0df2017c0a08c431326306ca86938729b22404a5e82dd05ce12b41c0815280eb1fec461800b0de6001c0408f75100e013403a4081800e1fec461800b0de60204a38880700eb1fec460800b0de6017c1b28c4318360684037c69d06a9017e0058c0b16ea2f52029c00b0a924414b0e404fa9b2543402f94bc804b08c417a4023828e1654003400b80460134005402386fa008c027805300de00945f38b75179901be02787fb11822154444806f0046039c01187fb11822224029821d249e2f9a037cebd03b5014e02787fb117e41844608de71186008c37980530df200940378075100e24041a7886080eb1fec46086f9117e41846f3988912020d5c430406f8ff6232c40e8141183d00963fd88c110aa222438881db004a0e42029c023009e1fec4608889052615d410e83911b0a03f40058225068a37d417e87fb1182222410e86330c26215437989ab00ea31c43868839000e5f6c6848c67053e2b62027c7fb11822224011800b009e2f7462a924f0d3a0874029811700de06ea027c095009e0bf40058df30ff6231c3bb88c1111202240508575043a089492786330c2626ec6f0408983760d940598bf2809f0bf404a800b1be6008c38887fb119620744608de71112230c379966914ea2034003804f013e06ecade808925c2493c23b821d1ab65684056825927d60c0c352408981122fca04ac0230ff6230444486f3022e0874927809523b2203204ac023022e1fec4608889043a493c39a80c280fb47a44b3402bb03a001a011c37d0046330c005802b01e63d8c6c287fb118222246f382fd07e2032c465881d11861a5404a84e92bf6001c03e80c6812b002c1be87fb118222246f382fd1986008c1f880cb005603cc7b18d85011a0252079c3f10d2a01ee03d8260805700ac66182fd0d2a0c4c7b180853175032e30b924f043a0c4cad18f6280470df46728cc305fa002c3fd88c11bce222434a862f0046185c970924f07be0874ad18313201a62ec041802d01d203ec0658717059a03ca065c2fd062603a434a98bb0aea1d240658cf1058a03ce00280f281f70bf418980e90d2a185cad18cc3201a62ec2ba862f08a2356c12c8749019633c479a82c52c1203ceb9a95d080fb167c37c807d27c6034c615407d82562942011c00b06fa1fec4608ce501e6330c465881d0d2a01f401192b33126031c81b80fa818f624c55d808915950256c49966d1181008e03e84e90b6e002c661837d19ca03cc0948095010600b434a80230936431c85a93e48047008c005407d8016330c1be8ce501e6025404180230016330c1be8ce501e604a404a8083005a002c03e8cc30d2a1c4406387312f4e16c43ad85751b0a0d1465f970704d617fcb4d887c818f02343fd80c7118102560058cc30e220df43fd88c119ca03cc0948695317604240fd808d012a16c4063c0c7312659b2063c007011a1c443fd88c11b0a031c94a89fb06d21e4a04ac69503f6509425297a7012a13ac3ad8345043637ba084c00b0456008a07dca6517e651a461540f385fa1a5404291f51be603cc1429475005a432413d40f3868a0bf46f980f32192372a079c0850b7e08941869635181e59148bc92ce818f03f442a926501872fccbef8ae480470ecc08e8ef68017002c0f587fb1182222401180c3249d008e011800b03d61fec4608889062e18bc38885751bea0d1410e96cf04664df44ee8637000207f410781c51f8e19fc06387d9106a46bc7e387fb118e1ddc35f8fc9049a196c7e240c78ff6230444489dd118e1ddc3ee8317047a0b7408886c0818708742ba40338b1a001a011c033001607ac3fd88bf20c218bc2ba8df501323824119837307160e240119069215e02be1a287592752344cbd040998eb215d41a282fd076e5b3c7048339248a577a005c0c3018e1fec463877729e21fec465881d118e1ddc3ee80c300661784057846f018e03ec388863f01e6416c17186a90d4e075427180990015031e061803306fa031c003895d03761fec460871101f659b439885010ba6222431782fd2bfe))) (q (ReplayFast.packedGroup 6 0x1bdc39880631012203c434885b00621d6430285ad18ea4c7c15b80388063000c031803100ce6104afa406780062c1403180312e6608b42ba8bca8033000c03189ef0032000c031809f196631d426d95bd00ca02346498c1313de0034bc6806700da145428e86d101fa36145e5812104d101b60018cb310b22154422887b11164ec4228808a80cf000c1ef83e5007208b46688309039d0196026806380062dcc609836700c601940238c932ed209e2032c00316e600e40328e070a4d0196001806313de01942ba8df51b0a0d1417e870d1c124dd408e8e3525c9019603280630006607483140638006018c0338047011a01b4001804719261bdc5b98c1306ce500c55c852680db000c033804719261bdc0318cb316e6304c1b3808d10121ddc8938c7480cf018c032c00316e600e411086f51966304c1b382e11c0e149c0b88c751986023440492e708161f74101406380c64f84001807919261bdc5b98c1306ce13a463a85a70481018e001807916e600e411093e109a613a417080632a75017e11d8d7c8063000c58283692f0a00e400787c50dea32cc0188c93009a330c2ae8b7318ea0a2c0368489000e0f7c0a6948b2e1d00c60019785160a0da401c811521ce1bd4659850b0ee2001c02f80650e16109401881cd001901960019785160a0da465980392cda238c285811521ce1dc4003805f112a1bd429381e7148e4fd493b8921179610442f6870f0061017e001978d001900c60018501256246cc2e18c750a7a5ebc2a3402580061a745b9401b85c20b9459b401785ca2c22005c34d1fb9000e00580d9002e002c2918003002e22e400540038df2005c0018065198611b401891b8802f006c00b800b05ea08a44cd401b802e000c046801b00ca1fecb2a88bf13424184bb0869d164e09b458a401b802e002c2999523040a2c5cb558b28802f000c3fd88c1011a005c00586f30a66009417e8d8501fa017c406801b00de019c276800680df1c44b5783670f25019e06c87fb117e4184460885524ca1fb4017401b80be002c17a86910035017e00580d90a66000c3fd88c1011a1bcc018880c802f000c00582f5002e1a44320805f05ea08a494a808d0aba02f202fc00b002e1a4429987fb118e1ddc001826531424e1ca2f4017802e165c94a800b00ce148c005800300be14cc3fd88c910ee019c2d9826528be240c8dd800680cf002c2998aac80bf165c29987fb11821bcca0185bf2636203200bc00b0a661fec46080030de6005c02f8cc3011a2ab4406405f802e002c29980030e221d6c3a28731155a11b494a4045815205ca00bc01705fa002c17a8533008a59444a2806b04c2065c470830d0681011600582f500370ff403d40038df2011403280030036017c0b6830e8037002c17a800b004a000c00b87310a021c3c10685ad0ba6158491d850123c9000e00582f500ce000c959863d0035019e109800a80071be4005804500ca019c8dc800306de534cbb0952316021a64a714003800e1be4005804500ca019c8dc82f50006543403a4003843a0e643fd88c70fba178417382530ff622fc83086f9237201d4a5e8901035a1734463877729b2000c424806f09c501d654b87f927c6286a037c6f923721fec45f906111821bccc5797eb088e1a7448094bd0b9a4f8c1aa81ad00060dc2033c2f5043a1d643fd88c70fba019c8799567052d019e2cb89c315165d848ec40658a66002a022c00b0a66002c02f82f5043a1fec463877700ca534c17086990d8a134c02294e30ff6231c3bb82e10d8a548cbb094d311821fac37c8c7127da11fcacf4045a752170c99b8373236e3554022806680cb002c17a821d0ff622fc830806500ea01bc16c8ed5236e0dcc8be8ed121e24a1cb6685c30d322dbc21793a880df1fec46387dd00de094203ac6f916720ba46ff806f825a08d46df8b6e80cb002c3fd88bf20c21be45ba950d040a240416c8373236e036459b405f8016014e34883fd252607ea027c1fb0b5a174cb1e85610c1243fc083400b8016013c029805f00ca01bc94a406580ca13e4027800b0b2e167c0038075290255b4040d2f70ab6028a03accc300c901be029804f0016618a032c00b009e014cc31805300ca4a540278053001616a402f406580162d3cbb08c8a80bf2bf4bb08a9280a7013c00586f30ff623040298afd009a322c2d4889d1815014e02780530ff622fc83088c11bce09d400586f300be0194003980f009a01d46848ad500de2b8203ac6f90b9a002c4b98be3297a543434e845320fe173c173867480cb002c0328205303a3022032c7fb117e4184005869d04da01946dd8aa680cb002c1b48651134a056a02fc7fb117e418446085b7198613a402f80650e6260742e985610e1e58f428083052d2d01960058d570ac2002c37994bd101a170c87f984e80bf1a5400b87592566077c3029075002e13a42db856121fe46142e193510009014e3fd88c70eee013c005805300ca1fec45f906100be001c34e932c80bf002c3fd88bf20c2231c3bb88c11bce1be4379943d297a5434a6c8901044602042e185cb05ce134c4068cc30d3a09d402f84511bb21a1c1a7820712e64d6a02fc6950b6244649a6858d010604a419840538ff622fc83086f9009e002c57989012d4a1fec45f9061297a543416e800b13a61be448081ad118e1ddca6c80ed04ce) (q (ReplayFast.packedGroup 6 0x1a8cb7193f30b864f1c2b080a11bea02420b7c4f3032102be0b6867f0072076c04c86ff015e381c03340af83b618543ac9535112a21cc441888911ce22bc17581211bf21afc3a68c51015902662ba8099068a38241c490191a5a2354057414783da0814979413783da08140f5856100665b4400340fb828e083a07ac561026e03f40b780f52d6614fc18883a90866182207ac16f06e604dca19935f01f603f46c280b3037a04d407a944f1d72076a0b7c13701fa36140b786812d66470a0b7c13728664d7c07d80fd013e3614059870100621d64304860b0776134c0f682d900ea028419b91ed0d86076c1eb86990cf2505209bc5c301f64d7ca19809f01fa36140598031009e04dc1b9807506d208140a691db0afa20146b94137a8664d7c04f80fb006205bc09b836900e905be3ac943326be027c1dd860303d203f46c2800d01f600c4050818d252625141898d211d2e04e4708816f1d9d0636a19935f01f603f46c280b300ea0bec05097b4826f50cc9af80fb01fa361405981370c060eb4188818d011d04de07d80fd28664d7c04f8d850b86003402780b300ea028411382fb21c204dc6a442278142550a07dc2270dee50cc04f80fd1b0a0034080803b01f605dc03182fb06fe1c040278807157246c43fa81db0b860c7408f8cf8844f50cc04f80fd1b0a0034080803b044e076c19b8062844f50cc04f80fd1b0a00ec113837f00c5089e07e809f2866361401d8701308200e4113860502120f944af800e844f50cc949809f277603f46c28cf3044e33dc031803b00a209841bf860f1b8d089e07e917e8447131c10b421b8ade170210bc56f08d108462b7846a800f163c003420f8b22001a106c593000d081e2318006840b174c00342038a0e001a100c509000d07f62d9800683f716bc00341ed8b5a001a0f5c501000d06e63988006833f1b740cf4091812247920b8c59d0a7502ee05d817081231b9c04840f38a1603ca0d2c657008d068691c85de833f00fc71a41998bc660620b8c137063102fe2cd8c64804302fc01041638dd24bfa08bc5c720c255241a8875281e702342cd80ec80b3169c02c409384aa0ddc36386d3012503b6959800681cf61040ed40db82020032040d8410071013e02780db01ce06e427d808122e1039e661804f81ce00e4027817081cf003c073822101da03ec2d480ac81db18bc0b880db03321cc430280ed0d2a003c2cb869d29ea13a46c188ac81db01942d481a081cf18bc0cc873102e2036c34e924f2aae2224456951701ce16a4032860501f5039e05686050341013e06d80e703321a441fe84e9009d039e3ea80db81b6058a063d54f001d0286059837f00e9022e12b84cd0fb5021601781a1288600c200cc12b066a0222007c085009a003c079819f022e039c050400f801e00e40238084801f022c00c80ed01420b8c1b5839f102a20740cf8117010a29d400780c70b3a001c2b396b08117006404580ec833f330c04240e7810a0064076804700720b7c86c408b86ee022a042c01901da039c04280f3282220540cf81ed2639030e7e9800c810b021405080e70dee030c045801928ae03b2061c085014207ac003801901da02340458377003203b41b582e3073e204c83093c7303a076a042c1eb000e16cc073801901da030c04581a506ee07ec2d381170d2a1ebc04291fb0072205444487fd01c2296426986d7269a0d7c1ae8463028e09648fa8cf5032907ee073801901da022c0f8c6f701e10336066800c83d707ac04541ed839600320f5c0e70b361bdc00c80f101d9000e0018288811f000c0474039800600e20f3c003050d0796001827281cb000c07240478006011a028c00300a10036001800c83c7000c0f840b7800602da0efc0030739030600180c08097000c02541db8006149a0eac0031c6d071600182ee8383000c55441bf800660220dcc003308d06de0019716835b000c9f341a5800657120cfc0032a8106760018e868333000c560419380061aaa0bfc003292105ee00194c082ef000c4cb4173800654ca0b8c003288d05b600195f482d7000cae14169800657ca0b1c0032909056e00189b082ab000c4df41538006267a0a0c00317b504f60018c3e825b000c62b412b80062e82090c0031691045e0018c74822b000c6104111800631a2087c003135904260018ada820f000c57c40fb80062a62079c003160903b60018c4a81cf000c64940cb80062f2a063c0031965030e00189ee817b000c5ca40b380062eb2056c00316a902a60018b668147000c59d40a180062dca04ac003177d022e0018c128113000c5f4407b80062caa03cc003170901d60018bf480df000c4c1406d800625fa033c003163101960018acc80c7000c55e403b80062aaa018c00315cd00660018019000e304c01d8b0500ca324c37b803123da2f2a018c00300c600c46598c130032001c01d8b05029a0da44f7845d0b8615842ba8df51b0a089486591e48063000c00c800700762c142cf8c1300c617840268c930dee00c201dc0030032001c031809f014232cc2cc800d007631d426d80671b0a56cc07e8c932f1a3192033c00300c6027c65980a1001a00ec63a84db182600640038bcb02421c0419b81630a4e6134bc6403b8006006400380630c0a330c659808d192600ec0668b048033000c6098019160a0da403297691926) (ReplayFast.packedGroup 6 0x3c0f393832e8d00960428005004a01cc1bb82e501963582012c025010a001404e809901b6022204ec08502d20b940018d60813341cc3bb8098804b02140128005015a048406081730dee56ba042c1bb000a045404290730eee169c01280a301331bdc00780938d3a0564360803905b26104349822d054a07cc0ed4085804a05040028115014606ec0a9800f0d3a0214c20803921a6262c26d802b0131021600781db010a00e4349822d06121462042c69d07ca507c1a789e6804b00940dd8005022a169c37b808502f605040139073101a201443a88e3001e1a7412f907f1b2244bc6ed86d708a2170c07d836280e701d42d38088804b0dac002800f0d3a024c03a80890dee169ca834005800a003c01281db02da1ac4047817305e207046d3807308a24e6a047c7af013a00e2012c00f280600e404e800f02fe05cc0ab80a3018200946b0400582820b9400781e70d8222b46f38005280600e4ac9809d00f5001600781db2d964b441b98451000a01cc01c809d038101ce348978f2115002e005807300f20b9400781e7227653da039c141001705ac1c78073037602f437b82fb011e03dc08a810502e60bc4005410582d6032c75c81db0e0250fc3a788e70eee238c44498410d8200e4127839081ef1c0404280f702fe1a543d7803912d6003a07bc7012462032e34e800e811f05ac05e82fb03761bdc0a9838f0b4e045400781610d3a028c07b834d201501ce0b5836500e647ec17288190eee551c065407380e60414046834d022604b42cd808e822702342ce808f8056023a082c365071e05ac006834d1b5200541e84073871e05ac082807302e60bc4203407386ca1ebc01c966d102a01ca082c08d020a1a5426e834d083247d2082c17306ca516400740eb82be0832064c61701921afc9fc88ad08ee3792064c47b08e502a6075820c809b1a5402b84a0808f06ac015401d820a003a00cc0470152084c00e801903b600e497b83df009a1574882804f035a57c200ec0c90aba007427c8da0815303242ae801d09f23684023804d198600740ed81a5007218543518e0701520484700806681931574859873d09f255fc86d9109009a011c00e80c90e166234ab592d4819300e437a804f07be076c339886902ee2022032d025065e5c02023c7070abe007402382c9085a52cc3a084392ec9011e2af8175088a436a00ec01d0cae011c00ec70f003a13e417e80c90236046409b85750072007480784f90e1e032408d8119035a13e400e870f05fa032408d8113026e157408c8cc3027a019482a84252d4e4dd40dc8223062a33f2032c1db0dea403c0278807110201949d083df0ce504f6bb681c4826f236c186819e82332a6c46d94c881931c3c00e84f905fa55b4b87873d019103360d8857f029a00c2057c4db005d02160fe85bf0b7216f405780cd026e02140dd8115023204f209bc0cd015e16e40fe85bd0b7e022401b807502331bdc09b81c6810b0ddc06680af03fa16f42df859701b6021436383c10ea1036e0f8812c810b165c8d886d10109033605785b903fa16f42cb85c7027a00dc01783770dee5992057c5b9013216fc0fe80cd015e0222066c5b9013216fc0fe8365022a02bea5d800e813304f41b28036810b4224007406583b602640ed81b7015e021403287f702f9019604280af00ca16d42db812d022a04241bb80db001a072c57a4065815e021439e87410e8601946658111022a04242e397c106ee053408c406583b6021405780cd00ca041c1bb97e111d620740ef9602819b0214057814d019a06ec01781690b8e0464be040cd819a04f41bb80db03be2bd20bec6f502fa16d401881bb02d237b4006417d88de165c10d805b03c9021605781b70dea18bc0fd81ed02fa05a4042417d80ae076c0be87f7022905f60f6805703f6076c2cb817d021e044408481e3072e1bfc1bb95872f821abc40a881310361ef442a906110ee1d442e580db030200340cd96b926ee22da0bec7f703b502be0db81db015e07ec02b80750fee0222057c1db00c602bc2dd85b700ea05be0668036815f165c0a0808700f606dc04487f7009a01d204cc6150b2e07f42df85b90b7a02640b78037015e01d20b7c09902de04f40df83652be105be30a816f015e05a20b7c6ff0dea494cbf0836511c606ec4449412813304b40888089022a171c1bb80992fc1055601b93e900e904de2a6800c81db166ca0340b7804a1b0204cc8e910ee0262057c183001902ae34e890122a6568204cc5f90019010e00c8693015e02644fe81e1016e0a9412c80190d2603b40be809f01ea076c007861d009e1a4c358816d00861a24084812d011221d437b80aa816f0064349809913fa078407680af013e013c0be80f505b2426c021816d021204b404486c10dee2cf2021c00f042e05b42298ebf0252010a057c0190bae08b4273801902fa1a4c3ac86b1015e1b943128d5903da084421040af89ce1a4cb8e8649057a10f41fa84d1042207b204cc22d0033006433f80990c0a05b43588dea813319fc0ed80f502da1ac480c8ec901320c347c880b7015e0cdc03d40af844200e200cc0390cfe02bc0ed861503b61a8c3589019068a0062057c67f01ea02bc0b686b11d9216d43ac85672ff502be01c867f015e05540b686b120320d1409b415583b6185407a816f013e076c09481550dfe)))) (q (q (ReplayFast.packedGroup 6 0x1ecab28039001a00dc00e800500a6022400793e10ac204fc1699687068a076c102985100f10076005807b0006003c34e80750dee41ec031400d801e1a7403a86f70006002c00e88ad101a05dc007869d0bc2007445a8877000601d437b88ad101a379c421800b00f600342a680250112008ca5d93b103fa07ac2e1803308a2121413f8dd8804b01d4005807b0006003cab28039001a153434e801d116a21dc4578883115a482442a806f000a500c34881db048e5f540dc80790aea0d1410c401d8016545c03d4003800a023400192ad009d000e002808d0eb2013c0f78733001601cc007800301e6169c34b812101ca1a740d1801d0255000e0078005009e01cc046875903de1ccc00580ad033a000c0ab81a3007202cc00ec5751b0a0d1410596ef01b21fcc7e4400b801e00a400280250aea08b401c8d8501fa089410e8df5003a1a7489b96a9249e221c447906110b6002c04680231e020d3caa787530da2009c2e1851702b61524048400b8d3a00140128575045a00e410e924f111222b436082d90052361407e8345001600743ac809f19ca1764b5183b7077a009c1c481c3011204246ea8146805300140128575045a00e410e800b003a04b403a800f00065aa40648159015e0da404f8030804b009410e822d007200a40598701001e0284aa74029805200ac012822d00720874380837f018d00ae00e8089004a0874116803900560e444448029003a079c016402b8722223c42d83e500560012014c025045a00e410e801d000a04ac1f28391111e222442d88ad00520254015c0f5008e010a014d387001d009600e8025308200e4014812b00f2003c05983e50b4e001486990b709b60da404a809f007500a6065802500520134002809f308200e4005801d00a2003c4c5802a80a3013c084973301110136002809f009e002c01880032e6601d2014c701003a00a409680af000602849554029804a610401c801d0052032c0878111011a1c04044802d06fe0bec1368855287e4aac4728239046e136427087f5001a066c18e91750246038c1f183e9024d00a60128029003a032c016c8e3115a1afc13680228053610401c83e5011a4354517854901fa0dd2013c6cf0da20642012c01d000a076c02186ff004a00e401486a3004d00a604a80b303ea04aa012c005008602340ed86ff003a00340b68027012a0a0c09584db1dfe0734012803a804f0034046800b003a09d40028399066e3ae4044803703923ae41c18385066e380c26d8e011dfe22bc49090d70dae07340eb87f50b925afc08683708017007400286f70d920f5c096822d3082002c2ba81db005e02cc3518e00803b001434a801d0dee0f5c11698410aea076c0c980b10d62017c059401d80a21144013812900b2015c034804d00c200740168029040603aa016c02d1bfa0804054401d809a01840028027025201a402c8057001e1a740288451009e0874116803900da115c1ef83f1003a18d40168887040241841068033226e4fc42e18d8523921d4c1a7807880db08b401c821d001e134cb54404d80b2003c0288451000a009c09486952cc2013410e822d09a65aa401c40698d2a08ac68c405980a2114434a805909d24a4c8564059801e016410e822d0072014422a869d004e013c34a8005073222449278f01226e239c4438889010222b436082e700d2171c08b95490ea6018c03681490fc2099c9104069806e0da40834059801e0144228802702521a544fe98bb0106016437695212bd501660028575004e1a54189800d023a03bc074805900d200e452b80818d3a09b40ee94e680d36104b38922703b61b7c0a7823b0171016601d8079012a43bc0594051804e013c028800f0d3a01641b4880925de21d401c92d101cd0166007800500b2015c013812900de07ac03485c30066001c1038d2930ca076ca3d8fd906e601e41a28dee80d31a74002947303b6610401c8617093e227c10e87010aea01e2028c02700c60014007805100d200ec2ba821d045a127c01c406986fe0cdc38081db0156020202cc0270d2a0164034805309d216dc01c800f25265d42034c10725be003a02cc027009e01640298039001e185c34e92ef2b420da445088a51bce01d4036888110de22b496b924f27f21b0497681b107c60fa410f84ad018a0b740a4814b024d01660278059005e01d42e38369210a033202cc05906d205ba02cc80b01da439c0a68154804f023c00740258d461bfc86b8e030b86171c45681fd03d6210c0198451090a222c03483df1b45008e01b84db0111002ec208042800b003c01280050016045401186f70d3a013c0db880d101222b4360887505b205cc34a96790072610411681db17561d22012c023001e1bdc34e8005009e06dc40683948047008c007400b801e002c011c69d03760014018836d009e01d40b482e502ce03c2005c005009e1bdc0058023036e018c406881505ca030a011c1410017003c00286f7009e06dc406802720e622b4471880510ea002c011802504be024c0604025a0e621d434e86f710c2409c01c81db3082028c0b9805880471a7448094ad02e21d4c36984510b86008c1af400b800a013c0784005800a002c042802502fe0d9417e8df300ea022403782e50132076c35186c1115a22246f3941300721ee4349822d2e96003c0e7823f30e6409a04cd8410072) (q (ReplayFast.packedGroup 6 0x8c80a40bb8046256205cc0232f3102de0119700816b008c19240b3804658ba058c0232eed02be01181f8815b531c00140abab06000a054c023260d028ea3680028143008ca15409fab0a000a04ed551000502669f78002812b1a1400140938ada000a048c7270005023e390800281131d5400140858e3a000a041c70700050206382800280ff008c562407b804630ea03cc023159101d60118c4680e7008c5c94071804606ea037c023183901b60118c3880d3008c0fb406780462932032c02313ed018e0118a4a80c3008c61e405f8046293a02ec0231881016e33d800280b3008c5c8405580462882029c023171d014601182f0809f19f4001404d8e4a000a025c023141901260118b328087008c5c6403f8e46000a01dc023064500d61868000805b5dcc0cb874500fe1ab2014c00f1541007e01a802d003e03f42f0808d005200ec0a285fc8077000c0118039003e00a4949918b008a029c07e801303b206ec05f803b0496091438281eb042900ee00091e9061a00ea014c02300260c94014403b80763e3a00fc01f008500b601a80390092007c6de8eb1005a012c01f901a80971114814403f8a22012a016c02d007d012e01181bb0026054451283650331012601480030046004c2f0808d28561594001802300260c9494985e11d8204044ac8e7d055201242e3874b03fa412435c81968093008c0018013252617841928ec10202256473e82a92e021bfc2fb887920c21d3434c868508720cbc5bb806b0625007e0118013003d010601181b2806b00d40204029804600a400140418046000c0208029802600041c78028808f159400140418046000c0208001061a0c1c0099243025e50ac192856d1bba3b040808959231a16e4af08f0d00650106011800300260104921958504960924053915c8083000c0118373002600ec823856d248500ee001802300260004392867b1f1a3ee41278ff9087203449548064806b008c009803b008200d4192804380060004186801300723e1c8f4918b1fda029c127902900863ec201ac001061a03f4009813b234e000c01a8f37014e03447a5824f1ece3cec021c67b0495010601180030076047c2a48013071e0104021802d24861c1cac18439198e3a140da80328087008c1c783251d62037402197b12035010e288934b05e6154a020c023071e01040d483251eae3ac494980bb1cdd010609c813b1d3100ee011803b234e00e40098681214a3bc474780412856144477c403b8072004c000803b061a008c00196d523d2462c7788ed91dce029c921824f2b0a092c76f403b8a92000c01192930072004c01d803f24865784a638609213246342c1848f12b100fe00a8f568077008c0019293064a05447788f571d62347c714818f314a27fcac282c68073008c009838e806b462c74c403380464294067894500b900b60168ef100261a02016c13902763ac48d38f56805340943929028801f003c046859f0051003e0078009005a004c5d34031901a1b1c480402d804606ec1b682e528b2322a004c0090005004e00183470001003e0118003002600bc00783470dea06ec1b682e528fe034c51240298006008c2b187070eaa07b40f5820501ad004e01181bb03a60db41374011acda5492000c003001e006404680010046004c00493c30cf6532410e80290022298401596cb1cee2932015c023149e03c40a8402980060004a64821d278619ec0048023001e00a41568ca91876555c657402980060004a64821d0012003c01180132d9639dc61c401180064f0c33d8009001e006404680130022153400180010aca004c80394c9004623841304011804606ecb658c8900b62fc2000c0030aca000c00091c1071d000600080110052092c00180130656402422691c12709000601480130002003c358900b055a000c2b293c30026112c4a295028053000c009867b20110006001930d071e000c32686b1278600441258001002610e4b3f401180064c341c780030026003c986801127861594b22867b200e3d3c0388151004e293c5398a2d06ca17acadc402784765b2c510402580460e3a008c003261a003cb22838f0022004e001930d0025008e98680028027000c00986630006004c17e83730e120cf419d80032456008c0078019237a1594098813329921cfc39c87412f4248a4104913d298a541405a804921d63bec04882a726de061c0d04023aff2000a009c00f2486008c00c942b0026000c33d97012e42159401296c708723ba2012c0030cf65c04b9085651efe00fc001867b089a10e402a86bb1dd1008e9e18002803b000c3aa97fa801f4abc001400d80063d0c1a39043071d002e00185650cf619c2002c30d0555000e00c80050016008c1a2800f01b2076c35180030dee36d405686bb19b20b846c94003804600141a2800f01b2076c35186ff05fa37d46c2800b001a05dc001923106e6428c6c0400f800a008c17e834500165e7c006c00d00060014005800f0d3a008c2ba8d85068a1c3c10e80fd027e009401c968b003a0dcc05696af2a9e48fc9274025800a082c1a28575001603643588fc91b6e075410c4023801e1a7401181db004a036401c4025801e1a7400680030016007402580670e020bec196826d2a9e239c1278777016d008e006800300160cdc03380b306ce00d200ec36724a10036001800b001e) (ReplayFast.packedGroup 6 0x2c02001c0930005005e0308013002e013c68b4007801207ac0ec8001007e2f04380837905ca26dc04485c309b6001c02b8c6a80570024040803b00550136004801300ce032cb6540238012004c02980b92d95006e009806100464e5400d404994e60124031404b968a345a024c013272a28a2014c69d00e9006600c80288017002c0a3402f803200ba01dc01914c100de00580c6806b0064c01403180163c32016c00b0139009e00c8c52804b006401340238032298a00dc0191449005e00c8ba8802b00645a8401180323222007c019174d003600c8b788017023c00040059ace4b0ca0940018032000400280390026347c05a92932daa1a040c78e33001202ac06080651402023412e40058002004c00296d7016a0094006929300d60a8c005400d80264522005c0d91fe100160058013000202d40a8800506ca00340118a2d05ca516453f400d8026009400080b51f690016000801300aa3ae402f4001807200340078101002603f400080bb0156004405e8047000900463a08094800b0064009804d01fa00140088090800b03f43718179062500060558001001a003c08080fd000a153404a807f00234a4c0664005801a03f49498015012a011c06680691eb10006006800f0206040407f801301fa0b940088017000a000401c8ff1128a339405d80b725265ec473290e51fea3e647bd80b90a260f8c04383e5024a1dfc03b4001800a004c00093910625005e00680fd002e4a4c1678094802f0b94008800d001e04040098025017600547a24011801a003c080801301fa035c01d801700221f4c18980bb060204d4aa540178156039a008c00d01fa014406b80e5252603443e980eb02ca00b40c7400f8032003c1728070801f00640558071005e0764046800d01fa003c8b580130022026c13e8b7880230064055801100e200bc0ec800d00260de41d1881320c2597c0fe801b002e00947a2401b81fa1e8c0774011803201c401781d9002601a4014953906f200ec7ae400f8156003c00680fd2526033404a400f803201c401781d9011a0374028800f00d2350ca8e400d815600640088071003615340068047012a3b1439f803500f9006e00980250192010c75c807b000a00547ae4011802200dc00c802f0dee0234078401180320234009802503b2006c0508009003200441b29603102a204cb3690610062322a008c01916f23ae40088bf0803715340ec8013008e02543a08bdf013e07ac00385c30bf221e44429061103a349c9fa9603170100460028f5c801b02ac00c805100120034038801101ea153400c80f500e2023400980471d8a006c27881eb1b62145c05f88530d7a045c076401b808e368400d86b10d46413a008c01900e20044025806c8023006403880110092012e2a680471ff900461108f7b006a3aa2006c019011a004c004800d0dee004402582e306d61334a3f88ad00e701cca7a404b8012004c006801105ca006437b808d0026012c58880c528fd012e00c86f7011a004c0ec827d160e07642a6870106f226dc1d180890b92172c40a88171026138444488550f561fd4830851d0a2e050ca0783e907c61b5436c84f50d5218cc86781ff024d004637b80e900222c4c06d8b6106f21534b65809f16d1004600c808d06d651fc04294aa801b006404680510026002406e802f03b202a45a7801100960032054c019005e076404680c304dd027e002804717be3a6c0f58da0800f020c4aa8006811307646e18d9c810b07645dc40738d461a745e180730dea00945e38b83000a016c04f80f106ee0d945de8f5d0be60382040c0190119018600c8070809f00649f5404d816a02842a680c880034cac000404b82160002020c085000100fe0268000801f003c546400580b6001200bd293234e02bc0d78194800b0004002803f01290016000801701020244044873f00d2039c020818b000901060098081012202240798017034e0914073806901620104054873f0d6e058c3368df30626228c0c28f12802f006400b4041811201a43a080f8802f005c03880810122022403080f301aa004c02582e10102024404480411ffa3fc42a680b480970104025854d016640b200bc0810122022403480b1009e03cc06a8013008202340e1801705ca00440828b0c80230dac0088ba706f2365c1e84017810202440448061002602340e1801701e603541b5804101be153406c81051411037e1b582e501663fba00bc0df0dee52ac1e88379002d037e37b9454809f00043a087390e7e0204bec8623009e0574849830d01ee43da030c0810122022407980d50026010404681c3005e1bdc03080c501f6479c06f810586f23fc2030c08101220224046802f00920314040809101121bdc4038881001201b4110924f00c103eea2a8b1080cb47ec032404f809e1d8a016c0e500a24a040c4802c81f31e3c05e4041a28a010207bc0f921d9023e0478000804f003c571401f8032007a011c023004d03d601194ee808b008c02240df804653b200bc023002d006e011801a8007037c00140f380465912077c023181d03b6011981681d7008c89540e980460ac2073c0231e1d03960118f3481c73a7400140dd804638c206dc0231c9503660118ee281af008c90e40cd804639f2065c0232fc503260119242818f008ca9740c580460992061c0233155030601198a4817b))) (q (q (ReplayFast.packedGroup 4 0x4225800b001a165c2db9395003200540268011144500569ca802301a6004c9ca8019153e004617280048017024c000844b087216e4056803116ee00ca001c00700264a4c001800b0126000422584450872007c01c80b7204239c4010901c8017001c009800a8007001c009800300172eec95f8d168007000421c844b008215249498ce516ee003c1898261128a029c05280451a6e182400580170b86000c01f400f80265b5400e803d265e1cf42dc8034801b00dc06780ac800f000421c8007001e5b8c00084390022003c225801f00b6003426d806f03a21144014805b0026016438080070e9a238c6f395a100e9003600480010872003c009800d0bf221fc43c877720c2349c0394011800210e402d80070bc200acb71800f8b86171c0f58098800f004c0048007005a008c5e04007801200b4003804d14f1001e004802d000e017405c8eb8800f00342a6802d0e0217840408379272a07644db85c7000d0036004806100260034007802d06f25b2c008400d805a006c03081d90bc202040068097004a005400097230896009c26d801e801b004c03086a30dfe561c0309395001900fe0098a2d0096017a01dc00900ba16e40f6807909e6040445980748007166c37b803b01c616dc54a80028077002437b82e50b360b5457d8ad71176) (ReplayFast.packedGroup 2 0xc4c4a286090b8608744ee888720c24fd2000c4390001002e2258000800f000c0038013008600b403d80c91d7100160308003805a0024003800d001600bc0408003002600049ca8bb901160b9458880052e462e6a006c009000e000c005800d0102004c9ca8bb901a62a92006c0070091002e00180130126)) (q (ReplayFast.packedGroup 1 0x4001802d00120172000c0830002002c023802d000e0014001800f16ee0c4c4a280a3015a0034037803b00bd00360008083000e011c005800f16ee) (ReplayFast.packedGroup 0 0xc0048001002602e2001c0031d720012001c001000600240098052800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40454 : (runProg 6 (evenMask 217) (s40454,get4 s40454 0) p40454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h54 h56 h63 h64 h68 h76 h84 h90 h93 h94 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R Z7733 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z4745 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),(R Z5566 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2485,Z6894,Z2485,Z2485⟩⟩,⟨⟨Z291,Z3762,Z291,Z291⟩,⟨Z1087,(R Z4896 u76 76),Z1087,Z1087⟩,⟨Z1942,Z5768,Z1942,Z1942⟩,⟨Z2731,Z7024,Z2731,Z2731⟩⟩,⟨⟨Z453,(R Z4031 u76 76),Z453,Z453⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5047 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6136,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7279,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z678,(R Z4415 u93 93),Z678,Z678⟩,⟨(R u63 Z1569 63),(R Z5426 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2320 u61 61),Z6452,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3373,(R (R Z7529 u28 28) u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7778,(R u65 Z28 65)⟩,⟨(R u20 Z877 20),(R Z4800 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5606,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u57 Z2525 57),Z6921,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z317 7),Z3805,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,Z4956,Z1121,Z1121⟩,⟨Z1974,Z5826,Z1974,Z1974⟩,⟨(R u56 Z2829 56),(R Z7097 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z496,(R Z4105 u117 117),Z496,Z496⟩,⟨Z1369,(R Z5227 u93 93),Z1369,Z1369⟩,⟨(R Z2183 u122 122),Z6236,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3115,Z7338,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z714 7),Z4524,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5462,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z6516,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3671,(R Z7832 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z958,(R (R (R Z4822 u76 76) u93 93) u117 117),Z958,Z958⟩,⟨(R u100 Z1858 100),Z5638,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2605,(R Z6961 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z4981,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5894,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7163,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4237 u117 117),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1392,Z5261,Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z6304,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3202 126),Z7431,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5494,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2396,Z6592,Z2396,Z2396⟩,⟨Z3455,Z7634,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3727,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R Z4862 u76 76),Z1038,Z1038⟩,⟨Z1899,Z5730,Z1899,Z1899⟩,⟨Z2652,Z6983,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5015,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2050 56),Z6057,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u121 Z2956 121),Z7239,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z647,Z4363,Z647,Z647⟩,⟨(R Z1471 u61 61),Z5292,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6372,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3319,(R Z7472 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z783,(R Z4680 u117 117),Z783,Z783⟩,⟨Z1718,(R Z5535 u93 93),Z1718,Z1718⟩,⟨Z2454,(R Z6684 u52 52),Z2454,Z2454⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3599,(R (R Z7739 u28 28) u52 52),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R Z4769 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5572 u93 93),Z1756,Z1756⟩,⟨Z2502,Z6898,Z2502,Z2502⟩⟩,⟨⟨Z295,Z3776,Z295,Z295⟩,⟨(R Z1100 u54 54),Z4924,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z1950 u54 54),Z5774,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7033,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4043 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1317 90),Z5209,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2128 121),Z6176,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z7292 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z687,Z4431,Z687,Z687⟩,⟨Z1584,Z5433,Z1584,Z1584⟩,⟨Z2336,Z6468,Z2336,Z2336⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R Z7789 u52 52),(R u65 Z32 65)⟩,⟨(R u90 Z899 90),(R Z4806 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1846 100),Z5612,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2547 121),Z6927,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R Z4962 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7126 u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R Z517 u43 43),Z4195,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1375,(R (R Z5231 u93 93) u117 117),Z1375,Z1375⟩,⟨(R Z2188 u122 122),Z6252,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z3119 u122 122),Z7342,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4539 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5468,Z1638,Z1638⟩,⟨(R u62 Z2367 62),(R Z6533 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3430,(R (R Z7595 u28 28) u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z7845,(R u65 Z69 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4830 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z5645,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R Z2611 u122 122),Z6967,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),(R Z7172 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z603,Z4248,Z603,Z603⟩,⟨Z1427,Z5266,Z1427,Z1427⟩,⟨Z2242,Z6313,Z2242,Z2242⟩,⟨(R u63 Z3230 63),Z7437,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z765,(R Z4635 u117 117),Z765,Z765⟩,⟨(R u1 Z1674 1),Z5501,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z2409 63),Z6608,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3470,(R Z7651 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1049,(R Z4876 u76 76),Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z5736,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2659,(R Z6995 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1202 56),Z5029,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u100 Z2067 100),Z6076,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2960 121),(R Z7246 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,(R Z4379 u93 93),Z652,Z652⟩,⟨(R u62 Z1510 62),Z5298,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,⟨Z3323,(R Z7484 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z794,Z4703,Z794,Z794⟩,⟨Z1732,(R Z5540 u93 93),Z1732,Z1732⟩,⟨Z2459,Z6708,Z2459,Z2459⟩,⟨Z3527,Z7698,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R Z7753 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4774 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R Z5579 u93 93),Z1765,Z1765⟩,⟨Z2506,Z6908,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z302 7),Z3783,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,Z4930,Z1105,Z1105⟩,⟨Z1957,Z5781,Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z7059,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z473,(R Z4067 u93 93),Z473,Z473⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5215,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2151,(R Z6196 u28 28),Z2151,Z2151⟩,⟨Z3071,Z7303,Z3071,Z3071⟩⟩,⟨⟨(R Z701 u94 94),Z4443,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5438,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3388,(R Z7566 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7796 u52 52),(R u1 Z40 1)⟩,⟨(R u90 Z910 90),(R Z4811 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z1850 100),Z5626,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6935,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z4969 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7140,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4204,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1381,Z5239,Z1381,Z1381⟩,⟨(R u107 Z2226 107),Z6272,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7384,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4548,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,Z5482,Z1651,Z1651⟩,⟨(R u126 Z2382 126),(R Z6560 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z7600,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3696,(R Z7852 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4834 u76 76) u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨(R Z2634 u52 52),Z6973,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3873,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1172 71),Z5004,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,Z6032,Z2024,Z2024⟩,⟨(R u57 Z2940 57),(R Z7186 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z618,Z4319,Z618,Z618⟩,⟨Z1450,Z5272,Z1450,Z1450⟩,⟨Z2261,Z6329,Z2261,Z2261⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7449 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z773,Z4644,Z773,Z773⟩,⟨(R u65 Z1695 65),(R Z5513 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u43 43),Z6644,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3500,Z7661,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z269,Z3741,Z269,Z269⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4883 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R Z5743 u117 117),Z1925,Z1925⟩,⟨Z2663,Z7005,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),(R Z3984 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5034,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u122 122),Z7260,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z663,(R Z4393 u93 93),Z663,Z663⟩,⟨(R Z1521 u26 26),Z5305,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2297,Z6424,Z2297,Z2297⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩,⟨⟨Z804,(R Z4734 u76 76),Z804,Z804⟩,⟨(R u100 Z1739 100),(R Z5546 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2467,Z6886,Z2467,Z2467⟩,⟨Z3534,(R Z7703 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R (R Z7768 u28 28) u52 52),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z4779 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5601,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u57 Z2515 57),(R Z6915 u52 52),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3789,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,Z4935,Z1112,Z1112⟩,⟨Z1969,(R Z5819 u117 117),Z1969,Z1969⟩,⟨Z2825,Z7077,Z2825,Z2825⟩⟩,⟨⟨(R u90 Z485 90),Z4083,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2160,Z6216,Z2160,Z2160⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7332,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4455 u117 117),Z705,Z705⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u62 Z2351 62),Z6500,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,(R Z7586 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,Z7822,(R u1 Z45 1)⟩,⟨(R u20 Z922 20),(R (R Z4818 u76 76) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z5632,(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2590,(R Z6944 u52 52),Z2590,Z2590⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨(R u7 Z1143 7),(R Z4974 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5858 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7153,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z550,Z4224,Z550,Z550⟩,⟨Z1388,(R Z5243 u117 117),Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R Z6288 u52 52),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3195 126),(R Z7413 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4575 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u94 94),Z5488,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2390 126),Z6576,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,Z7623,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3712,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z4852 u76 76),Z1023,Z1023⟩,⟨Z1893,Z5725,Z1893,Z1893⟩,⟨Z2644,Z6979,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z370 71),Z3877,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,(R Z5008 u117 117),Z1182,Z1182⟩,⟨(R u56 Z2038 56),Z6044,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2947 57),Z7210,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4340,Z625,Z625⟩,⟨Z1459,Z5286,Z1459,Z1459⟩,⟨(R Z2268 u36 36),Z6348,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3306 126),Z7457,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z777,(R Z4659 u117 117),Z777,Z777⟩,⟨(R u65 Z1703 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2434 107),Z6664,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R Z7683 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z287,Z3758,Z287,Z287⟩,⟨Z1078,(R Z4889 u76 76),Z1078,Z1078⟩,⟨Z1931,Z5762,Z1931,Z1931⟩,⟨(R u100 Z2695 100),Z7017,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3996 u76 76) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5040,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6116,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7267,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z674,(R (R Z4405 u93 93) u117 117),Z674,Z674⟩,⟨(R u63 Z1560 63),(R Z5421 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2313,Z6440,Z2313,Z2313⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨(R Z809 u76 76),(R Z4740 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1746,(R Z5560 u93 93),Z1746,Z1746⟩,⟨(R Z2477 u64 64),Z6890,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,Z7723,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7734 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z4746 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),(R Z5567 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2487,Z6895,Z2487,Z2487⟩⟩,⟨⟨Z292,Z3763,Z292,Z292⟩,⟨Z1088,(R (R Z4899 u76 76) u117 117),Z1088,Z1088⟩,⟨(R Z1945 u54 54),Z5769,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2735,Z7026,Z2735,Z2735⟩⟩,⟨⟨Z455,(R (R Z4033 u76 76) u117 117),Z455,Z455⟩,⟨(R u121 Z1276 121),Z5049,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6160,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3033 57),(R Z7281 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,(R Z4416 u93 93),Z679,Z679⟩,⟨(R u63 Z1571 63),(R (R Z5427 u93 93) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2325,(R Z6456 u28 28),Z2325,Z2325⟩,⟨Z3375,Z7531,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7780 u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z880 20),(R Z4802 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1797 100),Z5609,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2535 121),(R Z6922 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3806,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z4958,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,(R Z5828 u117 117),Z1975,Z1975⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7098,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z499,(R Z4107 u117 117),Z499,Z499⟩,⟨Z1370,(R Z5228 u93 93),Z1370,Z1370⟩,⟨(R Z2185 u122 122),Z6240,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3116,Z7339,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z716 7),Z4528,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5465,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),Z6520,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7838 u52 52),(R u65 Z66 65)⟩,⟨Z961,(R (R Z4824 u76 76) u93 93),Z961,Z961⟩,⟨(R u100 (R u68 Z1859 68) 100),(R Z5639 u117 117),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R Z2607 u122 122),Z6962,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z4983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7165 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4239 u117 117),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨Z1393,Z5262,Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z6305,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3207 126),(R Z7434 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5495 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,(R Z6596 u52 52),Z2401,Z2401⟩,⟨Z3456,(R Z7641 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z4863 u76 76),Z1044,Z1044⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨Z2655,Z6986,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z402 1),Z3882,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 Z1197 56),Z5016,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2052 u36 36),Z6060,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2957 121),Z7240,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4371 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1472 u61 61),Z5293,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2274 107),Z6380,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3320,Z7475,Z3320,Z3320⟩⟩,⟨⟨Z784,Z4687,Z784,Z784⟩,⟨Z1720,(R Z5536 u93 93),Z1720,Z1720⟩,⟨Z2455,Z6688,Z2455,Z2455⟩,⟨Z3521,(R (R Z7695 u28 28) u52 52),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3603,(R Z7740 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4770 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R (R Z5573 u93 93) u117 117),Z1757,Z1757⟩,⟨Z2503,(R Z6899 u52 52),Z2503,Z2503⟩⟩,⟨⟨Z296,Z3778,Z296,Z296⟩,⟨(R Z1101 u54 54),Z4926,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1951,(R Z5775 u117 117),Z1951,Z1951⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7036 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4044 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u90 Z1322 90),Z5211,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7295,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z689,Z4432,Z689,Z689⟩,⟨Z1585,Z5435,Z1585,Z1585⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨Z3384,(R Z7537 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7791,(R u65 Z33 65)⟩,⟨(R u90 Z907 90),(R Z4807 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u100 Z1847 100),(R Z5613 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2548 121),Z6928,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3826,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1128 u94 94),Z4964,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5839 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2836 63),(R Z7128 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4197 u93 93),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1376,(R Z5233 u93 93),Z1376,Z1376⟩,⟨(R u107 Z2220 107),(R Z6256 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3120 u122 122),(R Z7343 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4540 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R Z5469 u117 117),Z1640,Z1640⟩,⟨(R u62 Z2368 62),(R Z6536 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3434,(R Z7596 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7848 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4831 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u100 (R u68 Z1863 68) 100),(R Z5648 u117 117),(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R Z2612 u122 122),(R Z6969 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z4987 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5930,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z7173,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z606,(R Z4313 u93 93),Z606,Z606⟩,⟨(R u90 Z1433 90),Z5269,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2254,Z6316,Z2254,Z2254⟩,⟨(R u63 Z3231 63),Z7439,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z770,(R Z4636 u117 117),Z770,Z770⟩,⟨(R u65 Z1689 65),(R Z5504 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2411 63),Z6628,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,Z7654,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z259,Z3737,Z259,Z259⟩,⟨Z1050,(R Z4877 u76 76),Z1050,Z1050⟩,⟨(R Z1922 u117 117),Z5738,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2660,(R Z6997 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5030,Z1210,Z1210⟩,⟨(R u100 Z2069 100),Z6080,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2961 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,(R Z4380 u93 93),Z653,Z653⟩,⟨(R u62 Z1515 62),(R Z5299 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u100 Z2282 100),Z6408,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3324,Z7485,Z3324,Z3324⟩⟩,⟨⟨Z798,Z4704,Z798,Z798⟩,⟨(R Z1734 u36 36),(R Z5543 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2461,(R Z6712 u52 52),Z2461,Z2461⟩,⟨Z3528,Z7699,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7758 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z4776 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5582 u93 93) u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2507,Z6909,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),Z3784,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,Z4931,Z1106,Z1106⟩,⟨Z1959,(R Z5784 u117 117),Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z7063,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4069,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5216,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2154,Z6200,Z2154,Z2154⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7305 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),Z4445,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5439 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2346,(R Z6493 u28 28),Z2346,Z2346⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,Z7804,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R Z4813 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z5627,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6937,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R Z4971 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5848 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7141,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4215,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1384,Z5240,Z1384,Z1384⟩,⟨(R u107 Z2228 107),Z6276,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3189 62),(R Z7393 u52 52),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4561,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,Z5483,Z1652,Z1652⟩,⟨(R u126 Z2384 126),(R (R Z6564 u28 28) u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,Z7601,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3707,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z4836 u76 76),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨(R Z2635 u52 52),Z6974,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3874,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1174 71),Z5005,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7193,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4320,Z620,Z620⟩,⟨Z1452,(R Z5273 u117 117),Z1452,Z1452⟩,⟨(R (R Z2264 u36 36) u43 43),Z6332,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7451 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z774,Z4649,Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5514 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),(R Z6648 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R Z7671 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z270,Z3754,Z270,Z270⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4884 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1926,Z5745,Z1926,Z1926⟩,⟨Z2664,(R Z7007 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z427 65),(R Z3991 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5036,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6104,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7261,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z669,(R Z4397 u93 93),Z669,Z669⟩,⟨Z1553,(R Z5308 u117 117),Z1553,Z1553⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨Z3331,Z7503,Z3331,Z3331⟩⟩,⟨⟨(R Z805 u76 76),(R Z4736 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1740 100),(R (R Z5547 u93 93) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2469,Z6887,Z2469,Z2469⟩,⟨Z3572,Z7704,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7771,(R u65 Z21 65)⟩,⟨Z859,(R (R Z4780 u76 76) u117 117),Z859,Z859⟩,⟨(R Z1791 u43 43),Z5602,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2516 57),Z6918,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3792,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z4952 u93 93),Z1114,Z1114⟩,⟨Z1971,Z5821,Z1971,Z1971⟩,⟨(R u56 Z2826 56),Z7078,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u90 Z486 90),Z4091,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1363 u28 28),(R Z5222 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2161,Z6224,Z2161,Z2161⟩,⟨Z3104,(R Z7333 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z707 7),(R Z4456 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1608,Z5457,Z1608,Z1608⟩,⟨(R u62 Z2354 62),Z6504,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3417,(R Z7588 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3665,Z7823,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u20 Z926 20),(R (R Z4819 u76 76) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1855 100),Z5633,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2596,Z6950,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z336 7),Z3839,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5864 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7156 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z553,Z4227,Z553,Z553⟩,⟨Z1389,Z5245,Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z6292,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3197 126),Z7418,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4576 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u94 94),Z5489,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2391 126),Z6580,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,(R Z7625 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3713,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1027,(R Z4853 u76 76),Z1027,Z1027⟩,⟨Z1894,Z5726,Z1894,Z1894⟩,⟨Z2645,(R Z6980 u52 52),Z2645,Z2645⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨Z1184,Z5010,Z1184,Z1184⟩,⟨(R u56 Z2044 56),Z6048,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7217 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z629,Z4343,Z629,Z629⟩,⟨Z1461,Z5287,Z1461,Z1461⟩,⟨(R u107 Z2269 107),Z6356,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7458,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z779,Z4667,Z779,Z779⟩,⟨(R u65 Z1704 65),(R Z5519 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2438 107),Z6672,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3509,(R Z7687 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z288,Z3759,Z288,Z288⟩,⟨Z1079,(R (R Z4890 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1935,Z5763,Z1935,Z1935⟩,⟨(R u100 Z2700 100),Z7018,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z436,(R Z3997 u76 76),Z436,Z436⟩,⟨(R u57 Z1248 57),Z5042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6120,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7270 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z675,(R (R Z4407 u93 93) u117 117),Z675,Z675⟩,⟨(R u63 Z1563 63),(R Z5423 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2316 u61 61),(R Z6444 u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R Z7520 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z810 u76 76),(R Z4741 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1749 100),(R Z5561 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2478 u64 64),(R Z6891 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3589,(R Z7725 u52 52),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7736 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R (R Z4747 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1754 100),(R (R Z5568 u93 93) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2489,Z6896,Z2489,Z2489⟩⟩,⟨⟨Z293,Z3764,Z293,Z293⟩,⟨(R Z1098 u54 54),Z4922,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R Z1948 u54 54),(R Z5770 u117 117),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2738,(R Z7029 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4035 u76 76) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1277 121),(R Z5052 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6168,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),(R Z7285 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z680,Z4427,Z680,Z680⟩,⟨(R u63 Z1572 63),(R Z5429 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2332,Z6460,Z2332,Z2332⟩,⟨Z3376,Z7532,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7787,(R u65 Z30 65)⟩,⟨(R u90 Z895 90),(R Z4803 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z5610,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3808,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u94 94),Z4959,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,Z5830,Z1976,Z1976⟩,⟨(R u56 Z2832 56),Z7112,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z514,Z4115,Z514,Z514⟩,⟨Z1372,(R Z5229 u93 93),Z1372,Z1372⟩,⟨(R Z2186 u122 122),Z6244,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3117,Z7340,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z719 7),Z4529,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5466,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),Z6524,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,(R Z7593 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R Z7842 u52 52),(R u65 Z67 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4827 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z5641,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R Z2608 u122 122),Z6963,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z4984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5906,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7168 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4240 u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u90 Z1421 90),Z5263,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2240 107),Z6308,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7435,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z761,Z4631,Z761,Z761⟩,⟨(R u1 Z1668 1),Z5497,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2403,Z6597,Z2403,Z2403⟩,⟨Z3458,(R Z7645 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R Z4864 u76 76) u117 117),Z1046,Z1046⟩,⟨Z1919,Z5733,Z1919,Z1919⟩,⟨Z2657,(R Z6990 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u1 Z404 1),Z3883,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5017 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u100 Z2057 100),(R Z6064 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2958 121),Z7241,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4372 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 Z1504 62),(R Z5294 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6384,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3321,(R Z7477 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z787,Z4688,Z787,Z787⟩,⟨Z1729,(R Z5537 u93 93),Z1729,Z1729⟩,⟨Z2456,(R Z6696 u52 52),Z2456,Z2456⟩,⟨Z3522,(R Z7696 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,(R Z7750 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4771 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5575 u93 93),Z1758,Z1758⟩,⟨Z2504,Z6900,Z2504,Z2504⟩⟩,⟨⟨Z297,Z3780,Z297,Z297⟩,⟨(R Z1102 u54 54),Z4927,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1954,Z5777,Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),Z7044,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z466 u26 26),Z4055,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u90 Z1328 90),Z5212,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2141,Z6188,Z2141,Z2141⟩,⟨(R u121 Z3059 121),Z7298,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z693,Z4437,Z693,Z693⟩,⟨(R Z1600 u93 93),Z5436,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2342,Z6476,Z2342,Z2342⟩,⟨Z3385,Z7557,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3644,(R Z7792 u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨(R u90 Z908 90),(R Z4808 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z5615,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R Z2556 u117 117),Z6929,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z3827,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z4966 u93 93),Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2839 63),Z7137,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4199 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1377,Z5236,Z1377,Z1377⟩,⟨(R u107 Z2222 107),Z6260,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3121 u122 122),(R Z7356 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),Z4545,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z5471,Z1649,Z1649⟩,⟨(R u126 Z2377 126),(R Z6548 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,Z7597,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R Z7849 u52 52),(R u65 Z71 65)⟩,⟨(R Z969 u67 67),(R Z4832 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5709,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2613,Z6971,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z3866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z4989,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5942,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2937 57),Z7176,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z609,(R Z4315 u93 93),Z609,Z609⟩,⟨(R (R Z1445 u76 76) u84 84),Z5270,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2255,Z6324,Z2255,Z2255⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7442 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z771,Z4641,Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z5510 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),Z6632,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3472,Z7657,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z267,Z3738,Z267,Z267⟩,⟨(R Z1072 u117 117),(R (R Z4879 u76 76) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5739 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2661,Z7003,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),(R Z3981 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,Z5031,Z1222,Z1222⟩,⟨(R u100 Z2074 100),Z6084,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),Z7257,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,(R Z4391 u93 93),Z654,Z654⟩,⟨(R u62 Z1516 62),Z5301,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u100 Z2285 100),(R Z6412 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3326,(R Z7488 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z799,(R Z4715 u117 117),Z799,Z799⟩,⟨(R Z1735 u36 36),(R Z5544 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,⟨Z3531,Z7700,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R (R Z7761 u28 28) u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z4777 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),Z5598,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2509 57),Z6911,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3786,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨Z1960,Z5817,Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7064,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4071,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5217,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2157,Z6208,Z2157,Z2157⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7320,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),Z4447,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1604 u127 127),Z5441,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2347,(R Z6496 u28 28),Z2347,Z2347⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R Z7817 u52 52),(R u1 Z42 1)⟩,⟨Z917,(R (R Z4815 u76 76) u93 93),Z917,Z917⟩,⟨(R u100 Z1852 100),(R Z5628 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2585 u54 54),Z6941,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z332 71),Z3831,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R Z4972 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5853 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7143 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4221,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1386,Z5241,Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z6280,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3193 62),Z7394,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4563,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1653 u94 94),(R Z5484 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6565 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z7603 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3708,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R Z4849 u76 76),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1885,(R Z5713 u117 117),Z1885,Z1885⟩,⟨Z2640,Z6976,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5006,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2032,Z6040,Z2032,Z2032⟩,⟨(R u57 Z2945 57),(R Z7200 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨Z1455,Z5275,Z1455,Z1455⟩,⟨(R (R Z2266 u36 36) u43 43),Z6340,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 Z3302 126),(R Z7452 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z775,Z4655,Z775,Z775⟩,⟨(R u65 Z1700 65),(R Z5515 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6652,Z2429,Z2429⟩,⟨Z3503,Z7674,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z271,Z3756,Z271,Z271⟩,⟨Z1076,(R (R Z4885 u76 76) u117 117),Z1076,Z1076⟩,⟨Z1928,(R Z5748 u117 117),Z1928,Z1928⟩,⟨Z2665,Z7010,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3993 u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5037,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z6108,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7263 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z670,(R Z4399 u93 93),Z670,Z670⟩,⟨Z1554,(R Z5418 u93 93),Z1554,Z1554⟩,⟨Z2306,Z6432,Z2306,Z2306⟩,⟨Z3333,(R Z7510 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4737 u76 76) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1741 100),(R Z5549 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2472,Z6888,Z2472,Z2472⟩,⟨Z3575,(R Z7710 u52 52),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7772,(R u65 Z22 65)⟩,⟨Z864,(R Z4782 u76 76),Z864,Z864⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5603,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u57 Z2518 57),Z6919,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z311 7),Z3801,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1115,Z4953,Z1115,Z1115⟩,⟨Z1972,Z5823,Z1972,Z1972⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7080 u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4099,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5224 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2162,(R Z6228 u52 52),Z2162,Z2162⟩,⟨Z3106,Z7334,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5458,Z1614,Z1614⟩,⟨(R u62 Z2356 62),Z6508,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3420,(R Z7589 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3666,(R Z7825 u52 52),(R u68 (R u65 Z63 65) 68)⟩,⟨Z943,(R (R Z4820 u76 76) u93 93),Z943,Z943⟩,⟨(R u100 Z1856 100),(R Z5634 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2599,Z6953,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z337 7),Z3854,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z4977 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z5878,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2888 56),Z7159,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z559,Z4233,Z559,Z559⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨(R u107 Z2236 107),Z6296,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3198 126),(R Z7421 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4583,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u94 94),(R Z5490 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2393 126),Z6581,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3452,(R Z7632 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3725,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,(R (R Z4855 u76 76) u117 117),Z1030,Z1030⟩,⟨Z1897,Z5727,Z1897,Z1897⟩,⟨Z2646,Z6981,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5013,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2045,Z6052,Z2045,Z2045⟩,⟨(R u121 Z2954 121),Z7218,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z632,Z4351,Z632,Z632⟩,⟨(R Z1469 u61 61),(R Z5288 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6360,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3317,(R Z7459 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z780,Z4675,Z780,Z780⟩,⟨Z1706,(R Z5532 u93 93),Z1706,Z1706⟩,⟨(R u107 Z2440 107),Z6676,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,(R Z7688 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z289,Z3760,Z289,Z289⟩,⟨Z1082,(R Z4892 u76 76),Z1082,Z1082⟩,⟨Z1937,(R Z5764 u117 117),Z1937,Z1937⟩,⟨(R u100 Z2706 100),(R Z7020 u52 52),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z440,(R Z4023 u76 76),Z440,Z440⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5043 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2117 121),Z6128,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7276 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z676,(R (R Z4408 u93 93) u117 117),Z676,Z676⟩,⟨Z1564,(R Z5424 u93 93),Z1564,Z1564⟩,⟨(R Z2318 u61 61),Z6445,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,(R Z7522 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z811,(R Z4743 u76 76),Z811,Z811⟩,⟨(R u100 Z1750 100),(R (R Z5562 u93 93) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2480 u64 64),Z6892,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3591,(R Z7728 u52 52),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3598,(R Z7737 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z4749 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1755,(R Z5570 u93 93),Z1755,Z1755⟩,⟨Z2501,Z6897,Z2501,Z2501⟩⟩,⟨⟨Z294,Z3775,Z294,Z294⟩,⟨(R Z1099 u54 54),(R Z4923 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1949 u54 54),Z5772,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7032 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z462,(R Z4041 u76 76),Z462,Z462⟩,⟨(R u90 Z1316 90),(R Z5208 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2126 121),Z6172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7288 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z683,Z4428,Z683,Z683⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨Z2334,Z6464,Z2334,Z2334⟩,⟨Z3380,Z7534,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7788,(R u65 Z31 65)⟩,⟨Z897,(R Z4805 u76 76),Z897,Z897⟩,⟨(R u100 Z1845 100),Z5611,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2542 121),Z6926,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3809,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z4960,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z5833 u117 117),Z1977,Z1977⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7119,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R Z515 u43 43),Z4116,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1373,(R Z5230 u93 93),Z1373,Z1373⟩,⟨(R Z2187 u122 122),Z6248,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3118 u122 122),(R Z7341 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4535,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5467,Z1637,Z1637⟩,⟨(R u62 Z2365 62),Z6532,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7844 u52 52),(R u65 Z68 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4828 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 Z1861 100),(R Z5643 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2610 u122 122),Z6965,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3862,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1163 71),Z4985,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),Z7169,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z599,Z4247,Z599,Z599⟩,⟨(R u90 Z1424 90),(R Z5264 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2241 107),(R Z6312 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 Z3229 63),Z7436,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z764,Z4632,Z764,Z764⟩,⟨(R u1 Z1672 1),(R Z5499 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2404 63),Z6600,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,(R (R Z7650 u28 28) u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3733,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,(R Z4866 u76 76),Z1047,Z1047⟩,⟨(R Z1920 u117 117),(R Z5734 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2658,(R Z6992 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z405 1),Z3884,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5019,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u100 Z2061 100),Z6068,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2959 121),Z7243,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4377 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 Z1509 62),Z5296,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2279 100),Z6400,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3322,(R Z7481 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z788,(R Z4695 u117 117),Z788,Z788⟩,⟨Z1731,(R (R Z5538 u93 93) u117 117),Z1731,Z1731⟩,⟨Z2458,Z6700,Z2458,Z2458⟩,⟨Z3524,Z7697,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R (R Z7752 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R Z4773 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R (R Z5577 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2505,Z6906,Z2505,Z2505⟩⟩,⟨⟨Z298,Z3782,Z298,Z298⟩,⟨Z1103,Z4929,Z1103,Z1103⟩,⟨Z1956,(R Z5779 u117 117),Z1956,Z1956⟩,⟨(R Z2745 u61 61),Z7048,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u90 Z472 90),Z4063,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5214,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2147,Z6192,Z2147,Z2147⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7302,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z699 u94 94),Z4439,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5437,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2344,Z6484,Z2344,Z2344⟩,⟨Z3386,(R Z7559 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3645,(R Z7794 u52 52),Z35⟩,⟨Z909,(R (R Z4809 u76 76) u117 117),Z909,Z909⟩,⟨(R u100 Z1849 100),Z5625,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2560,Z6931,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z3828,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z4968 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5843 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2843 63),Z7138,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u107 Z532 107),Z4203,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1379,Z5237,Z1379,Z1379⟩,⟨(R u107 Z2224 107),Z6268,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3123 u122 122),Z7366,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u71 Z733 71),Z4547,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1650,Z5481,Z1650,Z1650⟩,⟨(R u126 Z2380 126),(R Z6552 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,Z7598,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3692,(R Z7851 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z971 20),(R Z4833 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1865 100),Z5710,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2632,(R Z6972 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3868,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1171 71),Z5002,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5950,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7179,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z615,(R Z4316 u93 93),Z615,Z615⟩,⟨Z1449,Z5271,Z1449,Z1449⟩,⟨Z2258,Z6328,Z2258,Z2258⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7444 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z772,Z4643,Z772,Z772⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2417 63),Z6636,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3475,(R Z7658 u52 52),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z268,Z3739,Z268,Z268⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4881 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2662,Z7004,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),(R Z3983 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),(R Z5032 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2080 u120 120),Z6092,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),Z7258,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,(R Z4392 u93 93),Z657,Z657⟩,⟨(R u62 Z1520 62),(R Z5303 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3327,(R Z7491 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z800,(R Z4716 u117 117),Z800,Z800⟩,⟨(R Z1736 u36 36),(R Z5545 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2465,Z6885,Z2465,Z2465⟩,⟨Z3533,Z7701,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7765 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z4778 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5600,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u57 Z2512 57),Z6912,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3787,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R Z4933 u117 117),Z1109,Z1109⟩,⟨Z1963,Z5818,Z1963,Z1963⟩,⟨(R (R Z2821 u117 117) u120 120),Z7073,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,⟨Z1341,(R Z5218 u117 117),Z1341,Z1341⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7322 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),Z4451,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5454,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2348,Z6497,Z2348,Z2348⟩,⟨Z3413,Z7579,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7821 u52 52),(R u1 Z44 1)⟩,⟨(R u20 Z919 20),(R (R Z4816 u76 76) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z5630,(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6942,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3833,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1141 7),(R Z4973 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7147,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z547,Z4223,Z547,Z547⟩,⟨Z1387,Z5242,Z1387,Z1387⟩,⟨(R u107 Z2232 107),Z6284,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7406,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4571,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u94 94),Z5486,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6568 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z7621 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3710,Z194,Z194⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R Z4851 u76 76),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨Z2643,Z6978,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z369 71),Z3876,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1177,Z5007,Z1177,Z1177⟩,⟨(R u56 Z2033 56),Z6041,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2946 57),Z7206,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z623,Z4331,Z623,Z623⟩,⟨Z1458,Z5285,Z1458,Z1458⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6344 u52 52),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 Z3303 126),Z7456,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z776,(R Z4657 u117 117),Z776,Z776⟩,⟨(R u65 Z1701 65),(R Z5516 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2432 107),Z6656,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,(R Z7680 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z272,Z3757,Z272,Z272⟩,⟨Z1077,(R Z4887 u76 76),Z1077,Z1077⟩,⟨Z1929,Z5761,Z1929,Z1929⟩,⟨Z2694,Z7016,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3995 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5038 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6112,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7266,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z673,(R Z4403 u93 93),Z673,Z673⟩,⟨(R u63 Z1557 63),(R Z5420 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2310,Z6436,Z2310,Z2310⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z807 u76 76),(R Z4738 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1744,(R Z5559 u93 93),Z1744,Z1744⟩,⟨(R Z2475 u64 64),Z6889,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3578,(R Z7716 u52 52),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7774 u52 52),(R u65 Z23 65)⟩,⟨(R u20 Z868 20),(R (R Z4799 u76 76) u93 93),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1794 100),(R Z5604 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2524 57),Z6920,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3803,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,Z4955,Z1118,Z1118⟩,⟨Z1973,(R Z5824 u117 117),Z1973,Z1973⟩,⟨(R u56 Z2828 56),Z7086,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z493,Z4103,Z493,Z493⟩,⟨(R Z1365 u28 28),(R Z5225 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,Z6232,Z2180,Z2180⟩,⟨Z3114,Z7337,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z713 7),Z4464,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5460 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),Z6512,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3670,(R Z7828 u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,(R (R Z4821 u76 76) u93 93),Z954,Z954⟩,⟨(R u100 (R u68 Z1857 68) 100),Z5636,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2602,(R Z6957 u52 52),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z338 7),Z3858,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z4980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5886,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7162,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4235,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1391,Z5260,Z1391,Z1391⟩,⟨(R u107 Z2237 107),Z6300,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3201 126),Z7428,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6584,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R Z7633 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3726,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z4857 u76 76),Z1032,Z1032⟩,⟨Z1898,(R Z5728 u117 117),Z1898,Z1898⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),Z5014,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2046 56),Z6056,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2955 121),Z7222,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4356 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1470 u61 61),Z5290,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u107 Z2271 107),Z6368,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3318,Z7460,Z3318,Z3318⟩⟩,⟨⟨Z782,(R Z4679 u117 117),Z782,Z782⟩,⟨Z1712,(R Z5534 u93 93),Z1712,Z1712⟩,⟨(R Z2451 u127 127),Z6680,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,(R Z7692 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z290,Z3761,Z290,Z290⟩,⟨Z1084,(R (R Z4894 u76 76) u117 117),Z1084,Z1084⟩,⟨Z1939,Z5766,Z1939,Z1939⟩,⟨(R (R Z2714 u84 84) u120 120),Z7023,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z444,(R Z4028 u76 76),Z444,Z444⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5045,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2119 121),(R Z6132 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7278,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z677,(R Z4413 u93 93),Z677,Z677⟩,⟨(R u63 Z1566 63),(R Z5425 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2319 u61 61),Z6448,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3372,(R Z7527 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z814 1),(R Z4744 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),(R Z5564 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2484,Z6893,Z2484,Z2484⟩,⟨Z3593,(R Z7732 u52 52),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40454 ok40454)
