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
private def s21122 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 828750302701420570) (lf 97318390243469) (lf 97318390243469)) (lf 1108007568621060246) (lf 3506497)) (node (node (lf 7526974222789667537028) (lf 1130488178931875862) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925158) (lf 7231979457584931782704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457315920) (lf 105557411430407)) (node (node (lf 1237015) (lf 1130514568956166192) (lf 1237015) (lf 1237015)) (lf 117111478853765) (lf 131407076245678) (lf 125355869569052)) (node (node (lf 14966841503) (lf 855785093665898508) (lf 14966841503) (lf 14966841503)) (lf 7449747535) (lf 3260675) (lf 16644407416))) (node (node (node (lf 1335435) (lf 15436709990) (lf 1335435) (lf 1335435)) (node (lf 7449600047) (lf 855785095008075808) (lf 7449600047) (lf 7449600047)) (lf 15101272277) (lf 3244363)) (node (node (lf 1695883) (lf 1130494776270176282) (lf 1695883) (lf 1695883)) (node (lf 34638576148527) (lf 972886383511928902) (lf 34638576148527) (lf 34638576148527)) (lf 15369789635) (lf 125354794778648)) (node (node (lf 50031738740763) (lf 1130525565549002822) (lf 50031738740763) (lf 50031738740763)) (lf 13893181639) (lf 2056371) (lf 8265006121918684200988)) (node (node (lf 1008911880453079196) (lf 828750302298767380) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16040845519) (lf 3260687) (lf 9150449851752004452406))) (node (node (node (lf 10000375941) (lf 15302606938) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 7969849213937586257956) (lf 105564995961004) (lf 105564995961004)) (lf 122610379350171) (lf 3244383)) (node (node (lf 1319057) (lf 1130512368859136032) (lf 1319057) (lf 1319057)) (node (lf 141300197744825) (lf 1044953873557159998) (lf 141300197744825) (lf 141300197744825)) (lf 128108608643271) (lf 125356539822104)) (node (node (lf 1279039888305635348) (lf 6051198665889813790732) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 128107668906181) (lf 2039929) (lf 9150593952646429409308)) (node (node (lf 1351717) (lf 7674728321559367811092) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 3195163) (lf 136351656640566))) (node (node (node (lf 106507) (lf 1130496974353940492) (lf 106507) (lf 106507)) (node (lf 12349374612) (lf 7305766428382346068006) (lf 12349374612) (lf 12349374612)) (lf 14832803997) (lf 3408249)) (node (node (lf 14161207443) (lf 1130522264866586662) (lf 14161207443) (lf 14161207443)) (lf 14161600707) (lf 9076843046387410583718) (lf 1008922871206674456)) (node (node (lf 6375612447) (lf 6125012663782550487052) (lf 6375612447) (lf 6375612447)) (lf 981896882577490058) (lf 2056413) (lf 13423181896)) (node (node (lf 126455515504802) (lf 1044931880639922198) (lf 126455515504802) (lf 126455515504802)) (lf 121510330671253) (lf 3244331) (lf 15435874362)))) (node (node (node (node (lf 155659) (lf 9150539933640156676168) (lf 155659) (lf 155659)) (node (lf 95119165653132) (lf 1044923084815204378) (lf 95119165653132) (lf 95119165653132)) (lf 1777753) (lf 3195205)) (node (node (lf 385041) (lf 1130500273559961622) (lf 385041) (lf 385041)) (node (lf 12953526455) (lf 1044939578966261808) (lf 12953526455) (lf 12953526455)) (lf 123710025179345) (lf 12214951990)) (node (node (lf 10256632915856673923078) (lf 138001461477438) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 125908377182341) (lf 909361) (lf 7084369465202851627036)) (node (node (lf 53328528777241) (lf 1044939576550342668) (lf 53328528777241) (lf 53328528777241)) (lf 6375989319) (lf 3514795) (lf 1008906378532044854))) (node (node (node (lf 873787397950750852) (lf 9150566961834990714964) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16040468655) (lf 8191210140623480274976) (lf 16040468655) (lf 16040468655)) (lf 16711950553) (lf 3244369)) (node (node (lf 927837191354318986) (lf 1130507970409906202) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 105565935550638) (lf 130857454469230) (lf 105565935550638) (lf 105565935550638)) (lf 1035953273856082082) (lf 105564659515416)) (node (node (lf 120407194837147) (lf 1130525565817438282) (lf 120407194837147) (lf 120407194837147)) (lf 44535120453701) (lf 1126035161941164210) (lf 918844285615931420)) (node (node (lf 2617548835) (lf 1044923084412551188) (lf 2617548835) (lf 2617548835)) (lf 53331750363153) (lf 3227925) (lf 8043735279319965663286))) (node (node (node (lf 13221666949) (lf 1035953273654001760) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 828755801064947750) (lf 3959873587) (lf 3959873587)) (lf 120410684874907) (lf 3375457)) (node (node (lf 14027071633) (lf 138004279853088) (lf 14027071633) (lf 14027071633)) (node (lf 1153027620231119008) (lf 7969930297422576746566) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 131407277777063) (lf 119852807700504)) (node (node (lf 86322065875085) (lf 828743704692031500) (lf 86322065875085) (lf 86322065875085)) (lf 15638077641) (lf 25233924184) (lf 100067101327414)) (node (node (lf 11611185285) (lf 1044949472692011028) (lf 11611185285) (lf 11611185285)) (lf 14295916739) (lf 3391773) (lf 1008911876090232890))) (node (node (node (lf 1155211) (lf 1130512367516958732) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 1044946175365038118) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6376087631) (lf 3506553)) (node (node (lf 1220629) (lf 1130500274902138922) (lf 1220629) (lf 1220629)) (lf 8338874188302428700867) (lf 128108608659657) (lf 125358956036120)) (node (node (lf 4228112407) (lf 7969687071156861091852) (lf 4228112407) (lf 4228112407)) (lf 112713566560397) (lf 210014640652382) (lf 1008922876307046484)) (node (node (lf 3288653861) (lf 7231979443291280621590) (lf 3288653861) (lf 3288653861)) (lf 990909030104334484) (lf 3359031) (lf 13691781184)))) (node (node (node (node (lf 548883) (lf 136352864600136) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 1044953871141240858) (lf 3288719399) (lf 3288719399)) (lf 66526426865737) (lf 3162439)) (node (node (lf 647199) (lf 1130514567211335702) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 1044953872617635888) (lf 136352328261814) (lf 136352328261814)) (lf 9445746397716005191888) (lf 12886040640)) (node (node (lf 100066162565266) (lf 1130512370872401982) (lf 100066162565266) (lf 100066162565266)) (lf 1630279) (lf 811059) (lf 100066027552796)) (node (node (lf 87045020344130017658339344) (lf 1044953870201716748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 14027448519) (lf 3195149) (lf 1116992771199549494))) (node (node (node (lf 4630618117) (lf 1035953272848695380) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 1044953871543894048) (lf 12819226791) (lf 12819226791)) (lf 136903762026697) (lf 3178841)) (node (node (lf 5435957261) (lf 138004279803930) (lf 5435957261) (lf 5435957261)) (node (lf 105015575691422) (lf 1044942878440718398) (lf 105015575691422) (lf 105015575691422)) (lf 127558718603428) (lf 15302230040)) (node (node (lf 981871590655615114) (lf 138004280246352) (lf 981871590655615114) (lf 981871590655615114)) (lf 128106595147973) (lf 974903) (lf 8265096193911231774748)) (node (node (lf 11476967587) (lf 7010555462912068419604) (lf 11476967587) (lf 11476967587)) (lf 123709085556937) (lf 3211543) (lf 1026940574022451254))) (node (node (node (lf 581639) (lf 16644866168) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 891813892429758502) (lf 12282388643) (lf 12282388643)) (lf 15101305051) (lf 3514795)) (node (node (lf 1812111379) (lf 1130534359360454692) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 1071984268219891786) (lf 4765294659) (lf 4765294659)) (lf 131407143526567) (lf 1035933474257109016)) (node (node (lf 990879889489084564) (lf 7453151215494289850380) (lf 990879889489084564) (lf 990879889489084564)) (lf 12175256455500754599946) (lf 141303956054201) (lf 105564659515450)) (node (node (lf 1026915284114751620) (lf 1044923084546768918) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1728659) (lf 3244321) (lf 1116998268757737530))) (node (node (node (lf 1155085) (lf 1130485979774369812) (lf 1155085) (lf 1155085)) (node (lf 105015777091751) (lf 1044943976610185258) (lf 105015777091751) (lf 105015777091751)) (lf 14967070927) (lf 3416479)) (node (node (lf 83418980732527781374738436) (lf 1130514568553513002) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1459212463588810756) (lf 128108541542600) (lf 1035951066443415576)) (node (node (lf 10805829783) (lf 7969714092754625363980) (lf 10805829783) (lf 10805829783)) (lf 936861435992506508) (lf 17249018049) (lf 1035947772606201946)) (node (node (lf 10994520702000933650442) (lf 1044939577221431318) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14564253847) (lf 3391803) (lf 1026940574693539904)))) (node (node (node (node (lf 1204357) (lf 1117015866581385312) (lf 1204357) (lf 1204357)) (node (lf 4228243499) (lf 1044926383752790048) (lf 4228243499) (lf 4228243499)) (lf 53332287234073) (lf 3293511)) (node (node (lf 1433745) (lf 138004279771158) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 936853188446388286) (lf 1564735) (lf 1564735)) (lf 9445746397715736690848) (lf 94568469200920)) (node (node (lf 48930482233365) (lf 138004280098878) (lf 48930482233365) (lf 48930482233365)) (lf 12027736546106405347334) (lf 2023635) (lf 1008892084880883740)) (node (node (lf 87046201075363972785569808) (lf 828747003763834900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 14966972619) (lf 3326221) (lf 8265006136212335362102))) (node (node (node (lf 1155205) (lf 1026943874973302874) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 972878685588357156) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3391835)) (node (node (lf 1187981) (lf 1130496975696117792) (lf 1187981) (lf 1187981)) (node (lf 175926223028256) (lf 7969930293024530235454) (lf 175926223028256) (lf 175926223028256)) (lf 1892455) (lf 864791188308672536)) (node (node (lf 18143888236565) (lf 138004683096174) (lf 18143888236565) (lf 18143888236565)) (lf 128107668906183) (lf 16712130743) (lf 119857237147676)) (node (node (lf 12013854883) (lf 7305766418486741418004) (lf 12013854883) (lf 12013854883)) (lf 8265082710607389065360) (lf 3326231) (lf 123157516910646))) (node (node (node (lf 1638532) (lf 1130488178260787212) (lf 1638532) (lf 1638532)) (node (lf 12416491669) (lf 999900283486847014) (lf 12416491669) (lf 12416491669)) (lf 15101305045) (lf 3285391)) (node (node (lf 12013707411) (lf 1130507971215212582) (lf 12013707411) (lf 12013707411)) (node (lf 13624713411) (lf 1071984269159415896) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 1008916274136809496)) (node (node (lf 1302559) (lf 1044916486805815308) (lf 1302559) (lf 1302559)) (lf 120410282221763) (lf 1153058410315055288) (lf 125357211877440)) (node (node (lf 6912663591) (lf 7010510428015306260502) (lf 6912663591) (lf 6912663591)) (lf 1531272257522516036) (lf 3260711) (lf 125358956036154))) (node (node (node (lf 1206980094371930122) (lf 138001058529300) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 100617327796375) (lf 936849889374634032) (lf 100617327796375) (lf 100617327796375)) (lf 53332690018385) (lf 3441023)) (node (node (lf 10537312389) (lf 1130534359763107882) (lf 10537312389) (lf 10537312389)) (lf 125908377182403) (lf 909415) (lf 1867800)) (node (node (lf 12819095707) (lf 7010510422517748121612) (lf 12819095707) (lf 12819095707)) (lf 1695823) (lf 3187075) (lf 1117015864433901664)) (node (node (lf 95668988559498) (lf 1044946174291296278) (lf 95668988559498) (lf 95668988559498)) (lf 14966907031) (lf 3350935) (lf 123158187999296))))) (node (node (node (node (node (lf 286725) (lf 954875284611039304) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 7010483408616565243930) (lf 792728653582860428) (lf 792728653582860428)) (lf 1108004269683425430) (lf 3522881)) (node (node (lf 7527046280383705464964) (lf 1130491477466808342) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651925142) (lf 7305766433879904206896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457315872) (lf 10469212167)) (node (node (lf 84022336846697872777953286) (lf 1130517867491098672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 125907571875973) (lf 16040706222) (lf 11544002588)) (node (node (lf 1318945) (lf 936849886958714892) (lf 1318945) (lf 1318945)) (lf 5302214727) (lf 3318163) (lf 900819985864540214))) (node (node (node (lf 1335443) (lf 16644669560) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 936849888300892192) (lf 11879702699) (lf 11879702699)) (lf 14564368585) (lf 3342667)) (node (node (lf 1433759) (lf 1130496975293464602) (lf 1433759) (lf 1433759)) (node (lf 4228341815) (lf 127556637884486) (lf 4228341815) (lf 4228341815)) (lf 15369789603) (lf 1035913683047514136)) (node (node (lf 85231410240267290920763402) (lf 138004280164422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 15503794375) (lf 1859795) (lf 1026926278626246684)) (node (node (lf 1008911880453079184) (lf 7010483405318030360596) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8781650092566125297862) (lf 3326223) (lf 109963377180726))) (node (node (node (lf 11074117765) (lf 1117018066544164954) (lf 11074117765) (lf 11074117765)) (node (lf 97318457409680) (lf 1044939578160955428) (lf 97318457409680) (lf 97318457409680)) (lf 122610245066955) (lf 3277151)) (node (node (lf 1450129) (lf 1130514567882424352) (lf 1450129) (lf 1450129)) (node (lf 106115691323553) (lf 1044957172092092478) (lf 106115691323553) (lf 106115691323553)) (lf 128108608643239) (lf 1035927976698888216)) (node (node (lf 1279039888305586188) (lf 6124985642184786214924) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 14564270277) (lf 206716307161176) (lf 15302098972)) (node (node (lf 11611185315) (lf 7674737328758622568468) (lf 11611185315) (lf 11611185315)) (lf 6107603027) (lf 3244315) (lf 900825483422728250))) (node (node (node (lf 221195) (lf 1130500272888872972) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 7674701309857208188966) (lf 1499191) (lf 1499191)) (lf 14832738461) (lf 3424633)) (node (node (lf 12013756563) (lf 1130525563401519142) (lf 12013756563) (lf 12013756563)) (lf 15235342531) (lf 9076870068535266164902) (lf 125358553333784)) (node (node (lf 2080595991) (lf 828747003226963980) (lf 2080595991) (lf 2080595991)) (lf 981897982089117834) (lf 2105565) (lf 119860459044954)) (node (node (lf 126456052375714) (lf 855785094336987158) (lf 126456052375714) (lf 126456052375714)) (lf 990910679573217476) (lf 3260715) (lf 16643981370)))) (node (node (node (node (lf 286731) (lf 9150593976835685220424) (lf 286731) (lf 286731)) (node (lf 96768634421388) (lf 828753601236353050) (lf 96768634421388) (lf 96768634421388)) (lf 53332287332425) (lf 3227973)) (node (node (lf 647185) (lf 138001058545686) (lf 647185) (lf 647185)) (node (lf 16711622839) (lf 1044943977012838448) (lf 16711622839) (lf 16711622839)) (lf 123710025179297) (lf 123151745236999)) (node (node (lf 10256632915856606773254) (lf 138002669437008) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7822338331541218279556) (lf 7449747505) (lf 918834390011133980)) (node (node (lf 53330676293661) (lf 7674737324360576057356) (lf 53330676293661) (lf 53330676293661)) (lf 7449731143) (lf 3547567) (lf 125356539854902))) (node (node (node (lf 1089541) (lf 1026943874570649684) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 1044939577892519968) (lf 11745452199) (lf 11745452199)) (lf 16711885001) (lf 3342673)) (node (node (lf 1187857) (lf 1130517866014703642) (lf 1187857) (lf 1187857)) (node (lf 105565935550622) (lf 7305793463174249873470) (lf 105565935550622) (lf 105565935550622)) (lf 125909316706469) (lf 109962706092056)) (node (node (lf 120407060603027) (lf 1130534361910591562) (lf 120407060603027) (lf 120407060603027)) (lf 48933166964805) (lf 991351) (lf 7822320292945868685340)) (node (node (lf 2885984291) (lf 7010501419716539875348) (lf 2885984291) (lf 2885984291)) (lf 12396644407632502259728) (lf 3277077) (lf 8265096208204882935862))) (node (node (node (lf 13221798021) (lf 15302656096) (lf 13221798021) (lf 13221798021)) (node (lf 1499315) (lf 828759099599880230) (lf 1499315) (lf 1499315)) (lf 9224371956933029675210) (lf 3408225)) (node (node (lf 14027202705) (lf 1130534359092019232) (lf 14027202705) (lf 14027202705)) (node (lf 1153027620231053472) (lf 1044949476047454278) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 135805324288199) (lf 475160)) (node (node (lf 88521223348365) (lf 7010429357724455305228) (lf 88521223348365) (lf 88521223348365)) (lf 15638143177) (lf 141303956300009) (lf 864791195556511798)) (node (node (lf 15369347237) (lf 1044953870738587668) (lf 15369347237) (lf 15369347237)) (lf 14295916691) (lf 3490077) (lf 125357210992698))) (node (node (node (lf 1269899) (lf 1130514566540247052) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 7969930279830390702118) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12913153249393756454942) (lf 3539321)) (node (node (lf 46730922074131) (lf 138001058709546) (lf 46730922074131) (lf 46730922074131)) (lf 1613893) (lf 136904835915977) (lf 1035947767908483096)) (node (node (lf 6375596055) (lf 828750301761896460) (lf 6375596055) (lf 6375596055)) (lf 121509793849485) (lf 210014640652350) (lf 125358554054740)) (node (node (lf 19864535076) (lf 7305766419586253045782) (lf 19864535076) (lf 19864535076)) (lf 990910679573102740) (lf 3424567) (lf 8265096213702441074752)))) (node (node (node (node (lf 548899) (lf 1035947774753685594) (lf 548899) (lf 548899)) (node (lf 4228259887) (lf 7674584212968361459744) (lf 4228259887) (lf 4228259887)) (lf 48933972287513) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 1130517865746268182) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 1071984266475061296) (lf 34638576050203) (lf 34638576050203)) (lf 8302034753247350751392) (lf 119860458774618)) (node (node (lf 18143619768341) (lf 1130514569895690302) (lf 18143619768341) (lf 18143619768341)) (lf 12027628456416746422278) (lf 679987) (lf 864776894657544220)) (node (node (lf 87046200935750735069642768) (lf 1071984264059142156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 14966989007) (lf 3244301) (lf 7379562420672666271798))) (node (node (node (lf 2483200005) (lf 15302557780) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 1071984265401319456) (lf 16040452263) (lf 16040452263)) (lf 136904298930377) (lf 3211609)) (node (node (lf 3288604689) (lf 1130534358689366042) (lf 3288604689) (lf 3288604689)) (node (lf 1581121) (lf 7674737351848366751806) (lf 1581121) (lf 1581121)) (lf 1044961022799544484) (lf 1409048)) (node (node (lf 981870491076804746) (lf 1130534362313244752) (lf 981870491076804746) (lf 981870491076804746)) (lf 13490512069) (lf 7986798647) (lf 116558702215196)) (node (node (lf 12013838499) (lf 855785094202769428) (lf 12013838499) (lf 12013838499)) (lf 114912724066449) (lf 3227927) (lf 8486484158687564480566))) (node (node (node (lf 1179780) (lf 136354877866086) (lf 1179780) (lf 1179780)) (node (lf 12282388627) (lf 909828290939273254) (lf 12282388627) (lf 12282388627)) (lf 14832853205) (lf 3539297)) (node (node (lf 1812127763) (lf 1130496976098770982) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 1044953874765119568) (lf 5033730115) (lf 5033730115)) (lf 127008828350631) (lf 12885426200)) (node (node (lf 990879889489084556) (lf 7674512144379207122956) (lf 990879889489084556) (lf 990879889489084556)) (lf 1486230763019452426) (lf 136904835801273) (lf 13691617338)) (node (node (lf 1368103) (lf 7010501420816051503126) (lf 1368103) (lf 1368103)) (lf 14698569923) (lf 3277089) (lf 119860458373178))) (node (node (node (lf 9887580933094851559428) (lf 1130488178797658132) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015777091735) (lf 1044949474168406058) (lf 105015777091735) (lf 105015777091735)) (lf 14967070879) (lf 3359103)) (node (node (lf 10182981044251920580612) (lf 1130517867088445482) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 117111478853827) (lf 136355080093896) (lf 15033171992)) (node (node (lf 12819112095) (lf 1044923083875680268) (lf 12819112095) (lf 12819112095)) (lf 990906280989769868) (lf 17248821441) (lf 14631141466)) (node (node (lf 783720904639398026) (lf 7674728322658879438870) (lf 783720904639398026) (lf 783720904639398026)) (lf 14967005383) (lf 3440955) (lf 119859653066816)))) (node (node (node (node (lf 1335429) (lf 126459139686502) (lf 1335429) (lf 1335429)) (node (lf 7449468971) (lf 7010555469509138186272) (lf 7449468971) (lf 7449468971)) (lf 66526963769369) (lf 3342663)) (node (node (lf 1695889) (lf 1130534358420930582) (lf 1695889) (lf 1695889)) (node (lf 35738356244535) (lf 972881985465417790) (lf 35738356244535) (lf 35738356244535)) (lf 9445746396616225063072) (lf 819740897712504856)) (node (node (lf 1261056276323049492) (lf 1130534361105285182) (lf 1261056276323049492) (lf 1261056276323049492)) (lf 12027736546106338197510) (lf 2023603) (lf 10469457948)) (node (node (lf 123708011454621) (lf 7010456383720266088468) (lf 123708011454621) (lf 123708011454621)) (lf 16040714443) (lf 3162383) (lf 1026926280371077174))) (node (node (node (lf 1220741) (lf 8486511200076538052698) (lf 1220741) (lf 1220741)) (node (lf 532529) (lf 7231979450987862016036) (lf 532529) (lf 532529)) (lf 1558297154224275530) (lf 3490139)) (node (node (lf 10805715085) (lf 1130500274231050272) (lf 10805715085) (lf 10805715085)) (node (lf 175926222913568) (lf 8191291221909447508030) (lf 175926222913568) (lf 175926222913568)) (lf 61029808136231) (lf 954863182198259736)) (node (node (lf 18143888236557) (lf 5534689831825006821388) (lf 18143888236557) (lf 18143888236557)) (lf 14564270279) (lf 2023655) (lf 1026943870812553244)) (node (node (lf 15235080355) (lf 7674701299961603538964) (lf 15235080355) (lf 15235080355)) (lf 941365585509941392) (lf 3424537) (lf 1035953270835429430))) (node (node (node (lf 1638544) (lf 1130491476795719692) (lf 1638544) (lf 1638544)) (node (lf 12349489316) (lf 127555698212902) (lf 12349489316) (lf 12349489316)) (lf 15101305037) (lf 3482023)) (node (node (lf 14161191059) (lf 1130512369261789222) (lf 14161191059) (lf 14161191059)) (lf 14161584323) (lf 135805189808295) (lf 1117002666804314136)) (node (node (lf 2214846491) (lf 8781316788803793485836) (lf 2214846491) (lf 2214846491)) (lf 8043708269824413548682) (lf 1121531562716496056) (lf 12886310976)) (node (node (lf 88859811120685952352403462) (lf 7674593214670058078230) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1531272257522515988) (lf 3309863) (lf 14630469690))) (node (node (node (lf 112711552835717) (lf 1130507970007253012) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 972878686393663536) (lf 105015642742935) (lf 105015642742935)) (lf 53332690018337) (lf 3506559)) (node (node (lf 14295474325) (lf 138001058758704) (lf 14295474325) (lf 14295474325)) (lf 117111747322053) (lf 909359) (lf 15435874328)) (node (node (lf 14966579355) (lf 7453232280287582666764) (lf 14966579355) (lf 14966579355)) (lf 5436465227) (lf 3219847) (lf 126459139424358)) (node (node (lf 97318390292645) (lf 1044949472826228758) (lf 97318390292645) (lf 97318390292645)) (lf 16577519767) (lf 3375425) (lf 9150593972437638709312))))) (node (node (node (node (node (lf 548869) (lf 1117004871196672072) (lf 548869) (lf 548869)) (node (lf 96768634470564) (lf 7674566195271317061658) (lf 96768634470564) (lf 96768634470564)) (lf 1108007568620961942) (lf 3547567)) (node (node (lf 7527046286980775231620) (lf 1130494776001740822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076626847213796245654) (lf 7674701315354766327856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401054597152) (lf 1409163)) (node (node (lf 10256524826167014998022) (lf 1130525564072607792) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 125908377247941) (lf 131407076245678) (lf 1116987276057837596)) (node (node (lf 53328528793625) (lf 7674701295563557027852) (lf 53328528793625) (lf 53328528793625)) (lf 6375989323) (lf 3350935) (lf 954863182198292534))) (node (node (node (lf 1597587) (lf 1026940576035717204) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 7674701306558673305632) (lf 11879702695) (lf 11879702695)) (lf 16711885013) (lf 3178833)) (node (node (lf 1695903) (lf 1130500273828397082) (lf 1695903) (lf 1695903)) (node (lf 96111964126363120197550110) (lf 127557308973136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15504007363) (lf 10469212184)) (node (node (lf 85232590831888008332066826) (lf 1130534361642156102) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1035941177416278210) (lf 1859763) (lf 105563585773596)) (node (node (lf 1008911880453062800) (lf 7674566191972782178324) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1712209) (lf 3178773) (lf 125358017265718))) (node (node (node (lf 13221601413) (lf 126458467762266) (lf 13221601413) (lf 13221601413)) (node (lf 105564995960976) (lf 7969930278730879074340) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066907) (lf 3318163)) (node (node (lf 1712273) (lf 1130517866417356832) (lf 1712273) (lf 1712273)) (node (lf 106115288670369) (lf 1071984267817238596) (lf 106115288670369) (lf 106115288670369)) (lf 135805726957799) (lf 12214255640)) (node (node (lf 88521223397525) (lf 6272559594774731063308) (lf 88521223397525) (lf 88521223397525)) (lf 15638012101) (lf 25233924214) (lf 126454307012636)) (node (node (lf 125905692565667) (lf 1044943975133790228) (lf 125905692565667) (lf 125905692565667)) (lf 1745107) (lf 3277083) (lf 954868679756480570))) (node (node (node (lf 352267) (lf 138001058463756) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 7969849215037097885734) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3449251)) (node (node (lf 14161240211) (lf 138004279902246) (lf 14161240211) (lf 14161240211)) (lf 14161633475) (lf 9076870067985174806694) (lf 1035944469373550616)) (node (node (lf 4228112411) (lf 7010456379322219577356) (lf 4228112411) (lf 4228112411)) (lf 114912724082885) (lf 17181917404) (lf 1671340)) (node (node (lf 126456052433063) (lf 936849887629803542) (lf 126456052433063) (lf 126456052433063)) (lf 990910679573217428) (lf 3309867) (lf 109964048269376)))) (node (node (node (node (lf 548875) (lf 15302459464) (lf 548875) (lf 548875)) (node (lf 1433647) (lf 936849887898239002) (lf 1433647) (lf 1433647)) (lf 66526963769429) (lf 3260741)) (node (node (lf 385035) (lf 1130507970141470742) (lf 385035) (lf 385035)) (node (lf 136902151184567) (lf 7969930285327948841008) (lf 136902151184567) (lf 136902151184567)) (lf 141302345490641) (lf 475143)) (node (node (lf 12282159251) (lf 138003608961118) (lf 12282159251) (lf 12282159251)) (lf 8412634141899923931268) (lf 974931) (lf 8043600157037493141532)) (node (node (lf 53328528744465) (lf 1044943974596919308) (lf 53328528744465) (lf 53328528744465)) (lf 7449862223) (lf 3383707) (lf 1035927976698921014))) (node (node (node (lf 1409392645) (lf 8486511196778003169364) (lf 1409392645) (lf 1409392645)) (node (lf 12819226795) (lf 1044943975939096608) (lf 12819226795) (lf 12819226795)) (lf 123709622493385) (lf 3391829)) (node (node (lf 2214731789) (lf 1130522264061280282) (lf 2214731789) (lf 2214731789)) (node (lf 105565935485086) (lf 7674728344649111994430) (lf 105565935485086) (lf 105565935485086)) (lf 128108474179749) (lf 116559775957016)) (node (node (lf 711654513434574986) (lf 1130522267685158992) (lf 711654513434574986) (lf 711654513434574986)) (lf 48933703852103) (lf 8121147447) (lf 109961632350236)) (node (node (lf 2886000675) (lf 828753600833699860) (lf 2886000675) (lf 2886000675)) (lf 114912858317001) (lf 3326229) (lf 116560447045686))) (node (node (node (lf 188423) (lf 126458870415456) (lf 188423) (lf 188423)) (node (lf 1466531) (lf 855785095410728998) (lf 1466531) (lf 1466531)) (lf 9224371956933029675162) (lf 3440993)) (node (node (lf 1204243) (lf 1130507971080994852) (lf 1204243) (lf 1204243)) (node (lf 1153027619828400288) (lf 1044953874094030918) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 128108608413863) (lf 981890277923356696)) (node (node (lf 121506840682637) (lf 7231790286609372577804) (lf 121506840682637) (lf 121506840682637)) (lf 8560262142083443769540) (lf 136905775456441) (lf 125356540788790)) (node (node (lf 125905692565637) (lf 1071984264596013076) (lf 125905692565637) (lf 125905692565637)) (lf 1794259) (lf 3178785) (lf 1035933474257109050))) (node (node (node (lf 1400971) (lf 1130525561656688652) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 1044949473899970598) (lf 101717107957927) (lf 101717107957927)) (lf 15101321435) (lf 3187075)) (node (node (lf 46731190542357) (lf 1130507971483648042) (lf 46731190542357) (lf 46731190542357)) (lf 11953868501719538221060) (lf 136904835899593) (lf 14630469656)) (node (node (lf 6375858207) (lf 7010483400919983849484) (lf 6375858207) (lf 6375858207)) (lf 114912724033677) (lf 210014640521278) (lf 14228488276)) (node (node (lf 10994520702000933650442) (lf 7674701301061115166742) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14967054535) (lf 3522871) (lf 116561118134336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14631403610) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 828753601639006240) (lf 7449485359) (lf 7449485359)) (lf 66526426865689) (lf 3227975)) (node (node (lf 1187979) (lf 1130522263792844822) (lf 1187979) (lf 1187979)) (node (lf 1414164371814629418) (lf 882809992917844030) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9445746397716005191840) (lf 14630871130)) (node (node (lf 48929945346069) (lf 1130517868430622782) (lf 48929945346069) (lf 48929945346069)) (lf 98531217785703672605851654) (lf 2056439) (lf 112160655491100)) (node (node (lf 87046201075363972919820304) (lf 7010438369321756573716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 16040730831) (lf 3260685) (lf 7822284278442500816950))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 828753601907441700) (lf 16040583343) (lf 16040583343)) (lf 1117015867454554312) (lf 3227993)) (node (node (lf 5436088337) (lf 1130493677161185312) (lf 5436088337) (lf 5436088337)) (node (lf 35738356162593) (lf 7969885257028256448574) (lf 35738356162593) (lf 35738356162593)) (lf 125909249589412) (lf 136350985551896)) (node (node (lf 981871590588432522) (lf 138004280311896) (lf 981871590588432522) (lf 981871590588432522)) (lf 128107132035271) (lf 16712130791) (lf 1026940572277620764)) (node (node (lf 15235063971) (lf 936849887495585812) (lf 15235063971) (lf 15235063971)) (lf 123709085524113) (lf 3277079) (lf 119858981978166))) (node (node (node (lf 13422952580) (lf 1130484879725854732) (lf 13422952580) (lf 13422952580)) (node (lf 12416606373) (lf 936849888703545382) (lf 12416606373) (lf 12416606373)) (lf 14832853197) (lf 3424615)) (node (node (lf 10134659219) (lf 1130500274633703462) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 8781623070961850581072) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 1116998268757737496)) (node (node (lf 990878240020267148) (lf 7969660049559096819724) (lf 990878240020267148) (lf 990878240020267148)) (lf 12175256455500754599946) (lf 1153058410315186392) (lf 119858310889530)) (node (node (lf 3691307043) (lf 7674584207470803320854) (lf 3691307043) (lf 3691307043)) (lf 14698569875) (lf 3326241) (lf 14227767354))) (node (node (node (lf 9887580933094851559428) (lf 1130491477332590612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 101717107859607) (lf 1044953872214982698) (lf 101717107859607) (lf 101717107859607)) (lf 1008928926708908190) (lf 3383707)) (node (node (lf 10537312403) (lf 1130522265135022122) (lf 10537312403) (lf 10537312403)) (lf 125907571876035) (lf 136355080077512) (lf 1117015860944044056)) (node (node (lf 14966595743) (lf 7010501415318493364236) (lf 14966595743) (lf 14966595743)) (lf 990904631520952460) (lf 141303889002688) (lf 125359359361120)) (node (node (lf 95669055742090) (lf 1044942875756363798) (lf 95669055742090) (lf 95669055742090)) (lf 14161600663) (lf 3522875) (lf 1026943873228472384)))) (node (node (node (node (lf 1597573) (lf 1867980) (lf 1597573) (lf 1597573)) (node (lf 4228243495) (lf 7674638256163890004000) (lf 4228243495) (lf 4228243495)) (lf 66526426767385) (lf 3162443)) (node (node (lf 1302667) (lf 1130491477735243802) (lf 1302667) (lf 1302667)) (node (lf 4362592315) (lf 127556101013566) (lf 4362592315) (lf 4362592315)) (lf 1859683) (lf 864776894657298456)) (node (node (lf 1269787) (lf 1130514570432561222) (lf 1269787) (lf 1269787)) (lf 13490512067) (lf 2056419) (lf 7822284264148849655836)) (node (node (lf 864779649745649808) (lf 7674539170375017906196) (lf 864779649745649808) (lf 864779649745649808)) (lf 14966972615) (lf 3211535) (lf 8486367065097252634678))) (node (node (node (lf 1351813) (lf 123159932829786) (lf 1351813) (lf 1351813)) (node (lf 106114751783085) (lf 7305766427282834440228) (lf 106114751783085) (lf 106114751783085)) (lf 1558297154224275482) (lf 3539291)) (node (node (lf 11879456909) (lf 138001058627616) (lf 11879456909) (lf 11879456909)) (node (lf 106115691389105) (lf 1044949475510583358) (lf 106115691389105) (lf 106115691389105)) (lf 13208400242012121219110) (lf 981884780365135896)) (node (node (lf 15944730714125) (lf 5682263784414951669772) (lf 15944730714125) (lf 15944730714125)) (lf 15638012103) (lf 16577781943) (lf 8486511165991677591580)) (node (node (lf 12013887651) (lf 7969849205141493235732) (lf 12013887651) (lf 12013887651)) (lf 1008921229322158224) (lf 3522841) (lf 15302311990))) (node (node (node (lf 13422952580) (lf 1130493675819008012) (lf 13422952580) (lf 13422952580)) (node (lf 12349489300) (lf 1071957877524906022) (lf 12349489300) (lf 12349489300)) (lf 15101304989) (lf 3252619)) (node (node (lf 10403111059) (lf 1130514568285077542) (lf 10403111059) (lf 10403111059)) (lf 15235326147) (lf 9076870068535266394310) (lf 15302492184)) (node (node (lf 2214846487) (lf 7010438364923710062604) (lf 2214846487) (lf 2214846487)) (lf 927853687049044106) (lf 2056411) (lf 1116998272247857216)) (node (node (lf 127005875364007) (lf 7010555464011580047382) (lf 127005875364007) (lf 127005875364007)) (lf 1531272257522401300) (lf 3457321) (lf 15033172026))) (node (node (node (lf 112711552966797) (lf 1130525562193559572) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322647) (lf 127555698294832) (lf 135802505322647) (lf 135802505322647)) (lf 53332689952801) (lf 3539327)) (node (node (lf 14295408773) (lf 1130507971886301232) (lf 14295408773) (lf 14295408773)) (lf 125907840344261) (lf 16040902862) (lf 16643981336)) (node (node (lf 12819095703) (lf 1044926382410612748) (lf 12819095703) (lf 12819095703)) (lf 5436465223) (lf 3227907) (lf 1867948)) (node (node (lf 97318390292621) (lf 1044953870872805398) (lf 97318390292621) (lf 97318390292621)) (lf 1108007568621060294) (lf 3408193) (lf 1035953271506518080))))) (node (node (node (node (node (lf 155655) (lf 8265096218100487585864) (lf 155655) (lf 155655)) (node (lf 96768634470540) (lf 7969714100451206758426) (lf 96768634470540) (lf 96768634470540)) (lf 1108007568218308758) (lf 3178821)) (node (node (lf 253969) (lf 1130496975025029142) (lf 253969) (lf 253969)) (node (lf 9076653868811560468630) (lf 7969849220534656024624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025212113) (lf 136350985707640)) (node (node (lf 10256632912558071889926) (lf 1130534360165761072) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 125907840311429) (lf 131407076245678) (lf 819740897981153308)) (node (node (lf 35736342732825) (lf 7969849200743446724620) (lf 35736342732825) (lf 35736342732825)) (lf 7449731147) (lf 3449251) (lf 981884780365168694))) (node (node (node (lf 1597603) (lf 8486484175180238897236) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 7969849211738563002400) (lf 12819243183) (lf 12819243183)) (lf 15101272265) (lf 3211601)) (node (node (lf 1695919) (lf 138001058578458) (lf 1695919) (lf 1695919)) (node (lf 864796144030826654) (lf 1071975470918910040) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007331) (lf 1116978477548142616)) (node (node (lf 85232590957989897410068490) (lf 1130517869235929162) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1646665) (lf 1728691) (lf 9150449837458353291292)) (node (node (lf 1335331) (lf 7969714097152671875092) (lf 1335331) (lf 1335331)) (lf 6510223433) (lf 3195157) (lf 13691699254))) (node (node (node (lf 11074183301) (lf 136354072559706) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944592) (lf 1044949473765752868) (lf 105564995944592) (lf 105564995944592)) (lf 122610245001371) (lf 3342687)) (node (node (lf 11879587985) (lf 1130525562998865952) (lf 11879587985) (lf 11879587985)) (node (lf 869299194036617376) (lf 1044946177512521798) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407277777095) (lf 105557411708952)) (node (node (lf 88521223397517) (lf 6493920523659648335884) (lf 88521223397517) (lf 88521223397517)) (lf 14564335817) (lf 206716307161176) (lf 136349911810076)) (node (node (lf 15369281699) (lf 7969930269934786052116) (lf 15369281699) (lf 15369281699)) (lf 14698586323) (lf 3293467) (lf 981890277923356730))) (node (node (node (lf 614411) (lf 1130507969470382092) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 1044939578295173158) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510338139) (lf 3473785)) (node (node (lf 7748434236364146507923) (lf 1130534359494672422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15235375299) (lf 136904835916005) (lf 1117009263874179096)) (node (node (lf 6375596059) (lf 7674539165976971395084) (lf 6375596059) (lf 6375596059)) (lf 114912724082829) (lf 7449862207) (lf 136353133461624)) (node (node (lf 1035927981531652258) (lf 127555698081814) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 972894631594852500) (lf 3326251) (lf 1008918479602712640)))) (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 7969849208440028119066) (lf 3288719403) (lf 3288719403)) (lf 53332287332377) (lf 3342661)) (node (node (lf 385031) (lf 1130512368188047382) (lf 385031) (lf 385031)) (node (lf 16711688377) (lf 1044949474571059248) (lf 16711688377) (lf 16711688377)) (lf 123710025113761) (lf 1138746)) (node (node (lf 12282224791) (lf 138004682702958) (lf 12282224791) (lf 12282224791)) (lf 8412670172895966150788) (lf 974899) (lf 8264961085922410414108)) (node (node (lf 53330676293657) (lf 1044949472155140108) (lf 53330676293657) (lf 53330676293657)) (lf 14027448523) (lf 3178765) (lf 12214288438))) (node (node (node (lf 2483134469) (lf 9150593983432754987092) (lf 2483134469) (lf 2483134469)) (node (lf 16040452267) (lf 1044949473497317408) (lf 16040452267) (lf 16040452267)) (lf 136904298930389) (lf 3490133)) (node (node (lf 3288473613) (lf 1130525562596212762) (lf 3288473613) (lf 3288473613)) (node (lf 864796144030826654) (lf 7969876249829001691198) (lf 864796144030826654) (lf 864796144030826654)) (lf 127558718603460) (lf 123156845821976)) (node (node (lf 8043492070650799079562) (lf 1130525566220091472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 48933703852101) (lf 974951) (lf 13691486236)) (node (node (lf 11208532131) (lf 7010510426915794632724) (lf 11208532131) (lf 11208532131)) (lf 123709085573321) (lf 3162391) (lf 8265123229802647207990))) (node (node (node (lf 319495) (lf 136354475212896) (lf 319495) (lf 319495)) (node (lf 1466515) (lf 882806693175001126) (lf 1466515) (lf 1466515)) (lf 9224362949183415074970) (lf 3490145)) (node (node (lf 1543675923) (lf 1130517866685792292) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 1071984267951456326) (lf 1597507) (lf 1597507)) (lf 131407143526599) (lf 125357210992664)) (node (node (lf 720662262378037388) (lf 7305577262904345001996) (lf 720662262378037388) (lf 720662262378037388)) (lf 1663051) (lf 141303956185273) (lf 12215222326)) (node (node (lf 15369281669) (lf 1044919786011836438) (lf 15369281669) (lf 15369281669)) (lf 1728707) (lf 3211553) (lf 12885426234))) (node (node (node (lf 1663115) (lf 1130534357749841932) (lf 1663115) (lf 1663115)) (node (lf 101717107957911) (lf 936849888971980842) (lf 101717107957911) (lf 101717107957911)) (lf 15101321423) (lf 3219847)) (node (node (lf 10182728842672787832836) (lf 1130512369530224682) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1459205866317692932) (lf 136355080093924) (lf 125359358738456)) (node (node (lf 10805829787) (lf 7674566187574735667212) (lf 10805829787) (lf 10805829787)) (lf 990906280989769924) (lf 17249018081) (lf 1117009267364134996)) (node (node (lf 1342097980609806346) (lf 7969849206241004863510) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 14967054487) (lf 3359035) (lf 8265123235300205346880)))) (node (node (node (node (lf 1138821) (lf 1035951073288568928) (lf 1138821) (lf 1138821)) (node (lf 3154468903) (lf 7674593220167616217120) (lf 3154468903) (lf 3154468903)) (lf 66526963769417) (lf 3260743)) (node (node (lf 1302673) (lf 1130525562327777302) (lf 1302673) (lf 1302673)) (node (lf 1414164371814629402) (lf 891817192172601406) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 9445746397716005126304) (lf 16644137080)) (node (node (lf 48930482233367) (lf 1130525565012131902) (lf 48930482233367) (lf 48930482233367)) (lf 12027736542807803314182) (lf 2023651) (lf 981870486714007580)) (node (node (lf 87046201075363972919787536) (lf 7674521155976508391444) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13893198023) (lf 3293453) (lf 8043645207327418089526))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 855785095276511268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1794139) (lf 3342681)) (node (node (lf 5436219409) (lf 1130494776672829472) (lf 5436219409) (lf 5436219409)) (node (lf 175926223028272) (lf 1044943977952362558) (lf 175926223028272) (lf 175926223028272)) (lf 127558718357668) (lf 100059450884120)) (node (node (lf 1286173) (lf 1130534363252768862) (lf 1286173) (lf 1286173)) (lf 14027399367) (lf 2040055) (lf 8486484144393913319452)) (node (node (lf 11476983971) (lf 7231979442191768993812) (lf 11476983971) (lf 11476983971)) (lf 1008921229322191048) (lf 3293463) (lf 1026943872557383734))) (node (node (node (lf 13422952580) (lf 1130485979237498892) (lf 13422952580) (lf 13422952580)) (node (lf 12013838485) (lf 972878685722574886) (lf 12013838485) (lf 12013838485)) (lf 14832853149) (lf 3457383)) (node (node (lf 10403094675) (lf 138001058676774) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 1071984268622544976) (lf 13356277955) (lf 13356277955)) (lf 135805726941351) (lf 954873077803057176)) (node (node (lf 990879889489035404) (lf 8191020978444014092300) (lf 990879889489035404) (lf 990879889489035404)) (lf 120410416455883) (lf 1153058410315186360) (lf 1409082)) (node (node (lf 3691372583) (lf 828753600967917590) (lf 3691372583) (lf 3691372583)) (lf 48933972254741) (lf 3227943) (lf 1008926169741606970))) (node (node (node (lf 1206973497100812292) (lf 1130494775867523092) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015642841239) (lf 855785096081817648) (lf 105015642841239) (lf 105015642841239)) (lf 1843297) (lf 3408255)) (node (node (lf 14295408787) (lf 1130525563669954602) (lf 14295408787) (lf 14295408787)) (lf 125907840311491) (lf 1957999) (lf 126459138850840)) (node (node (lf 10671579287) (lf 828753600296828940) (lf 10671579287) (lf 10671579287)) (lf 990906280989720716) (lf 3162371) (lf 15033794656)) (node (node (lf 94569476931722) (lf 1044943975268007958) (lf 94569476931722) (lf 94569476931722)) (lf 16577716423) (lf 3277119) (lf 8486511185782886891584)))) (node (node (node (node (lf 1204363) (lf 136354744336504) (lf 1204363) (lf 1204363)) (node (lf 7449468967) (lf 1044931881311010848) (lf 7449468967) (lf 7449468967)) (lf 12691792317210304249880) (lf 3195211)) (node (node (lf 1433739) (lf 1130493676758532122) (lf 1433739) (lf 1433739)) (node (lf 4362592311) (lf 1071961177267748926) (lf 4362592311) (lf 4362592311)) (lf 15504023779) (lf 1008892084880637976)) (node (node (lf 50031738724379) (lf 1130517868967493702) (lf 50031738724379) (lf 50031738724379)) (lf 127007083520195) (lf 2056403) (lf 8043645193033766928412)) (node (node (lf 1008894837821505680) (lf 7969687075554907602964) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16040714439) (lf 3244303) (lf 105565330604086))) (node (node (node (lf 1613957) (lf 1035953273251348570) (lf 1613957) (lf 1613957)) (node (lf 106114751766673) (lf 7674701308757696561188) (lf 106114751766673) (lf 106114751766673)) (lf 1558295504352788506) (lf 3211615)) (node (node (lf 14026940557) (lf 1130507970812559392) (lf 14026940557) (lf 14026940557)) (node (lf 106115691389089) (lf 8191327250706466537534) (lf 106115691389089) (lf 106115691389089)) (lf 131407277777123) (lf 1008906378532012056)) (node (node (lf 18143888187405) (lf 5903624713299868942348) (lf 18143888187405) (lf 18143888187405)) (lf 14027399365) (lf 2023607) (lf 123155772080156)) (node (node (lf 15235113123) (lf 1044939577087213588) (lf 15235113123) (lf 15235113123)) (lf 1008921229187940496) (lf 3162395) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 1130494775330652172) (lf 1138699) (lf 1138699)) (node (lf 11946721428) (lf 7231979452087373643814) (lf 11946721428) (lf 11946721428)) (lf 14832804045) (lf 3375481)) (node (node (lf 12013723795) (lf 1130517866820010022) (lf 12013723795) (lf 12013723795)) (lf 13624729795) (lf 9076870068535266394278) (lf 1671192)) (node (node (lf 4228128799) (lf 1044917586317459468) (lf 4228128799) (lf 4228128799)) (lf 981897982156300426) (lf 2105595) (lf 954873083708735560)) (node (node (lf 100067236438178) (lf 7674638250666331865110) (lf 100067236438178) (lf 100067236438178)) (lf 117112149942421) (lf 3195179) (lf 1867834))) (node (node (node (lf 6346382602072256233604) (lf 1130534358286712852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968320663) (lf 1071957878195994672) (lf 135801968320663) (lf 135801968320663)) (lf 53332287299617) (lf 85771235328007)) (node (node (lf 954848892909928580) (lf 1130512369932877872) (lf 954848892909928580) (lf 954848892909928580)) (lf 125908377215173) (lf 16040902830) (lf 954857689472204828)) (node (node (lf 14966579351) (lf 7010555458514021908492) (lf 14966579351) (lf 14966579351)) (lf 6376005711) (lf 3252619) (lf 15436447846)) (node (node (lf 95119232770189) (lf 1071984264730230806) (lf 95119232770189) (lf 95119232770189)) (lf 999917878626533526) (lf 3440961) (lf 15302393920))))))
set_option maxRecDepth 524288 in
private def p21122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23ae28588de80bf017c03180651142234c0bc88ea8b6702ac5df457f828a22145dd804d0af6236c10a80930b3e15fc2d98bc5116e0afc154826317292f165e28113022e21dc470803b00b20d2c4724bc597762f0e0268104978302e402948db8aba0e1c1c588dd163e236a5cac04d17292efe0578b7110bd2eee06680d317752ef625d892297772df445048698aba01bc58f835f10d20d9c48f4bb982ba058c44e4b1b80762c6a5dbc8dd097624722c8c66f0b212ed65d18b069767247c1fc892e976321a41fc886c975f010c03f4bad866e2e8a5d5c66f0bbd2ea60ad813b012601d45d3c59b0cda163a5d2c069007201fa5d1c0551743158401c803b02a92e2e1c3838b1239161630d80930b0a168a5b6c59f01252d8e32e86148bb7176c3228618969f013c02888da91ff23fc486c4bb11f70b5418d48eb969208b401181f8917b15741c3838b12022c7c47f487980d62d8a432cb1f124105165a78b9716da2e2c475857b171608c42af806511f6051416682a9055a098c13d809702b206040bc888b117a24340898053007621e20a2c8fb0af62d3c5c58b97046205cc158826304f60514432490b807a2c020a2c88b028a058c069804d015e086c0328685121602a41bc8b9492170324285890a828b14844538b85028a097247dcb8b11f52e7e01d8052973b01bc1c780a8971708c41388b5b16bf2dcc0ef4b4f84622d7c0d78b8b169d2dee5bd8092973319742d9490d842a222c45e88a7009a034c0598103121a2dee2d9865d0b3d2d3e1188b4f16f62d7a5cac0930b3e15fc2d9810a96cf018c03288a28b5f19b42d74b5f96ce08c42908b5f03bd2436445890d009a0e340494b8f84622e2e13881de96cf006c5b38b7f812e2dce00d80528b8b19642e24b6784620ac41388b4f00a52d7e138825a969f157c04b80bb169d15ee2bd8b9516e12cee0b181028af715ec04e8b728af721bc59d8b971716232c056822700c22e6447c8209171e2dcc0c0817d02f224dc44d88b3027615ec0898b9c8af7034c0268b5f16ce2dfc049821711ce077c13181030b5e16c42bc857b0b9a17040c9846702492dce59d8b97044e2dca5cec87f008e2c8a5c7cb3b172e089c5c78b7396e60ab25c7c86f16762e5c5c588cb00462df4459813b173223e410481af11ce085c0278027015a2d9c030855d014a06040be8363126e226c4958b5f01a610e45c74b9b8cde17025ccc86f16762e5c5c588cb015a2d9c11380610aba07ec0fc88d10046009c0178b7d116604ec039858f0af216fc5cc82ad014a06040be8363126e226c49580d3087204925cccb3b16e62e5e103820b00da08b45c94b959676025404b8099055a08fc05c820704162e4e0d881f88c2319b43084b918c2a0c4a5c7c125171b024c2e0866f0b392e2e0b9822705860ab25c4c5cd03252dfe069804d16fd2d462af8b50970f024c5b0cb610b992e162ae8b8380d604c25c0c09316ff167c2bf85b302092df60bc8b488bb3035408845b58b6a19642ec4b7b8086014a5bcc19101de2dde2e785a78cde169a5bac03d00a52dce15e890e96db01b45b64b1380de2c4a2c1c5830bb52dc601c805296df09cc0884b638aba2d8a5b6c22d03e92dae13982bf05512cee59d877c96d30d0c02c4b6782b215740ad815d1166226c5b2c06b16c7037409a4b618cda166a5afc55d07120e145aec925163e24aa59dcb3b16b62d140294b5b812e02641584b5984622d5e0d781de96ab08c45a9c1af03c12cee59d893906962d1402c4b518132030c5a7c2cd05592d1628e803d007e12d256fc52b0ad62b7c2a14b3b968a1e042af851516752bce01f8af2969b02e402b4b4b8ac2147c17f83e2969315745a3c06b02692d1614c82aa95c3147c28a85ed864a0e7420042ab8a562b82154c2ab01460aa217dc2fb08be0f8a2c5c58b0bd906ee2128558837306e40dd85288c5f13ac2aa458987b618bc2a385890cd12d0e0c484828283047c0a0458d8cbe16343398b418a5615b2326c64d0bdd161e33185870bfe0ada59fc24b04b92cf629c8b3b85161562300c60105711ac60c786b0967306cc0144b378b1a17ea59ac5310ad92cce15c8269166317ec597c6750bd12cb6240864b8c5a19c43254b2b88aa1592594c0e30a512c9e02381d08c9b19d432f43bf8cc6199432643b7876e026c1df4b258a620a7c1334b238186014a590c34b00b1101616f8404963f01bc1cb82df06c52c7604b809b08e92c6e06080549633185c58bc6590b69132e19284c1099614a258ac17508e906d60508028836706cc0da852896270e641b14b118a6e1552587c34700a92c36060817103392c2e1d080a89613145c2918400960f03040b8819e960b03040294b0381aa03fa0d2c45b06ed06860d2809703412c061a4805695ff030c02b4afd868a015a57dc0c7058a091257cc3ab0c2219b43124af784521412202c06f072e0d6a1ffc4050a320ffa246c55f0ac2126a243c48d090e1592578c06f05b22bc2577c39115dd123e0ba848f072611d257ac391066e0c92579c0c5067e0152578c365071e0d6a577c33707792bb60e781c700512bae296841b0a8d2ba64ae8117130d2b9e231856495cb116c2b243af875e0ed40544ae38a56139427b8ae18a8a15ac56fc65f15bb19d43394adb8a5a151a1e5c3c9079600a214ac24905360a5240cc3a71031) (ReplayFast.packedGroup 6 0x14c099c0190072055c09945ef81ae074c5a445e9877e1ee22a3c05f17a62f5c14c855f0076014c06180c10595144e15186c483a7025c5cf417380be2f4c5eb82990aba1f6c0b981d31102144c06a811102e205fc457856708ce22cc1df87dc8a2705cc0e9888100be2f4c5eb85610a3e21cc2f488af0a261f741f783e5115a1f5420786ca8a27151c28987d48a8f15842f781510a8d17be0cd85478a8e1b2a2f4c1d310e615743ed805f17a62f5c14c84650ace119c45987dd077e1b2c289819b0faa151e076871a8a27158428f8bd8877f15842af82cb092e09ae1148bca83a705cc347805f0aba21e40e9826b0261074e43c817300be074c06b8b4904d7028c052817b112e159c281889a83a705cc43c878f0a6215743ed805f17a62f5c14c85610a42157c28f83bf07ca102421287e303a6151c44286610cbe097c3388675051a18e42f482cb04d6066c28987dd087b119c21e41d3884a1f8c204853103a607643f085470cbe19d433984210aba1f6c28e85150fba119c44b856907da13dc27243bf90f21e3c3ea83bf03b21f840b98be10aba1f6c1e1878f0a62017c5e98bd70a2a147c14786cb0fc610542a386610ce218e421e84650ace226c20384c711310efe3ea887902e6017c5e98bd70532157429085150abe147c442825d04be0a3c14681af0d961f8c16581df03c610540b7819b014e225421a84750646101a0b9c05f0f1e0994298868f0aba1f6c5e98bd70532157c365817305920b2c14787e3077e03a42c487d501f603dc38d8133113a045c0c488ad08421f722c4c3c3082a16221dfc52104be0a3445b811310ed0a361128b5682e71e3c365868f0aba1f6c02f8bd317ae14840c1817302de04d409880d7033609743ee828f08ce1f8c20d8aeb077e120a0b9c05f0f1e09940808bd317ae145428f88a711420b145ed823303ca13645e28406813f07a4466405f966e017c3478beb00be148412f809f17c621ec5f486ca813f148412f805f05521b2c5f6828c80bf17cc0b985ef16b62cdc04f879f057a22c411a805e91632d6c2ae87b50a2a147c5b782b1030222bc23387b9080221c6213805a8bdf24245f1817317ca096443d8be90d890afe295854482e717cc4388173055224245f1825910f62fa43694173857e2cda02fc8a502e6017a15fc87104b20a3c15f8be310f62fa437e8be30202092428a851f052e17bc2fa86750c0a197c33e8adb168210242328400857f21c415f8b5b1162027e04f8b7c916309642b0828d02a21a9442c8043178121c62f9852104b6097c0748be717ca0afc42e82bd10e22ee444f88a503d2017c45088b1046a13240f24be58a42097c2ae88a900d62f925f3c291051e0aa43488be711512fbe338863897d300f45f44bed96fa2d6c04f428d915221cc15f889d0226220401e828c97d72f9c4548b5b173d2f9e2ae8be581ae04cc5a480f917bf025c0294b378a422f7c48446ed84760ada2f9cbe704920a5c2fa86050cfa0acc154890917c604041488b350dda092414b85f30cca17ac2f786750bf624245f18b37164a0ae40f48113119a096443d46ed88ca157428a851f0dda119c5f286f297cf0acc1548909115201ac5f181010aba1b141488be7122e05ec09a801901ae21ec5f4c113160a22fa5f3c55d0f6a145428f846508ce1ee45f2c4290801198e332866297c722a443c888c90e321c40be887904e6044406a887290e3220442e887097c3222c43c88a68c5b19c43164bdf84ba21744534bdd81862e7a5eac1f911d92f4e1598bd517a52f6e45988a50aba159c457848f0a1622aa5ecc42107c92f5e3e78bd585460a743cf4b37979a0adc59b85ee97a70a7c3c74bd192260e1c48d4bcf82f20ac243cc17710f12f3612482a3052d2f2e1ca850296a3025c0608b50979300f42d94bc78a3e14542034bc58742140a5ddc39501512e961d08474972f00ec2d94b6f82fa09cc1584b2181722e9243ac2350a05217606b8b7c90b3217443a88550272216243ac13f027621ca42ec875113a04f442d45b380a615e604d8502871b05f45b7417382b20e3400c8ba10af22dbc0b94579857e03040ce438d960a05cc146c27316b6014a0b9cbb91102056c441405f8af6017c2d9804f042a05cc059838d051a019c049859b0af2163c590802b007200f40f4807710b92c86029809701322d6c14482ac851b15ec146850b17750a3602f81450af615842ae851d0a2a13945e3828d164201bc1b1835f003a0b645e083769643142c49344ef807a2c82146c09b014a029c02982b1055a00e45a2828d172e13bc5e24bc7828a145428e84e50af60314029805b00720d245cb8bc5977a1dfa1c6c55d0a3e14541bc8381070e0e341c58bbb1242247c0c08475177f12242014bbb8aba2c7c49380c5066e016a434c38b070e0e041bc8869171621ac493833716d700e45a6417380be05cc2bd48b5835a12ec0ed46838cba175a0b9c68302e60afc060819d00a62e8400c8b488d071a0c02980c50a162312341c03d03d222d22d9c17d04e62d6c2bfc111013f0064029405f8af608540a285b300be15fc0be827316d60aa415882b3013e029c0888879114222dc0ad88db0ac2157401280d506c621dc0a888dd02721a0c39c80930872166c471857908ea173423b81948aff051402f85b30af61574442857f02ba05ac45b88e3091e)) (q (ReplayFast.packedGroup 6 0x24442e0857b05aa12ec049859f108a1f8432e811f0c2a1d1418a83271745249e0808293124e2fb45d949278526145428e84e5169e0de44938bff0fc219bc2ce8093016a22dc25d88c0924f0de447388cb035a02d404989258b3a19bc2ef81ec913b0e8c1888391124e157c2b0849706f2175c44e891711c6231c497804f110302d44408bfe913b157421c89250fae22fc41ec47d10791f5e2ae82930ace1f5c23e88ca8747026c28e851509ca0e8c278889d124f2f6c489489d913a245c1498bf0913b10e442288998ace24e2278c34909e22d1402b418d9132063406385210a2a147c1d0839f07fa2274455c2c50502228e1528110913b068c586842717451b26583857f97422c12152c0191609063613585d7031a22ac44e80b5054a22620c6c89904d617dc2eb8b6706f20e841cf82a50b820ea40c688c7016a30521d4c927016a230a0c6c293169e157c2b084970aba10e42bf87d70cde184c364818d1182231416a83a90625170648a80b5117d15fe2ef85c1052615fc0f645f78bae2d9c2ae88f111a6013c2fb88f9070e30744518c0311e1228e0498baf091e228c4794c1d91e217dc47c838711a6013c06185d716ce22e46018093015a2dc44304c1b80722bfa601c8f9070e234c027859f0cba18545d783f911de0b5444b831a80bb00fc02e45f7913223c413588f306f6234c02785d716ce0e841cf85f70126228e058886110f300e45e045f791e223bc16a88a311ee10e41bd8b670b3a19bc30f83508baf175c10c821711b1175e43c88ec854b0e7c5a783a106f209ac5b380930b3e168432e86590bae17dc60182a501362f9611482448aff003c0d6812711ba10e447142a581360a94131857e9143006408842a585660e7c5a78c1b054a2f944504c1b873e2d3c46c8be5845206b45f281da98330c9c02d4c038b421964321837911e2228c47988f7117210e423e846a96df03bc2d5c6590b552bae1cd8bf883230ad40c848b195d62dbc47448af80ca2e52432c56710c9225e47c84bb11a521e610e88d282db05a40b6889710f222ba422c8d90af6157428e851509ca2114488479791621e5a432c55d10c922f645e8906924b300c4928c170ace304a60bc91507222442492cc1712660e444924c17872a0e7c48f4c1587420e544974c138aba23dc14987da8bd317a40cb435585aa0d52608c16502ce245a34ac55d0d29303e2bd88d90aba147428a831109ca211625d8844981b184c605c66f0c3d3026036822301510d7e037835e980f15741b1c06f06c5301627c87e098070e4c1ce891e980308940544bed97da24ca5ffc5df0c3e2ffa5f6c3110a3a14545f688de916708cc4594bb39766224a5f9c16500c62fca009c5df00c6004a5ffc06303e20d4a5fdc61517f52ff62b0855d0abe0e7423a80a907da032c063849a97f712ec18d4bf98466140a5fbc213043a23525f0c3a102ca018c1fc8be111a62fcc4434bf5874222625f9c0d304ca2e525f8c8e3126e147428a892117db13945f5c4bb0fc12fa604d82449237098c158457b8af6246a5f3c56712552f9625c84fe97c7081c5be4be1845e140a5edcbdb12552ebe5d788ec8b47168c0494bdb8ace24a25eac897087222425aec93708722d725e2c89b070e22425aec55d16b92ee62ae8911122e2c7c21c8912975f2e4c47c4ba7812e028c12141f184320a4c009c01303e12e5e17b84b49727159c47b4b8b971624941c1892a971f166c0494b7d856a0a4c3a84b6f95d6084c476486590ca24a20d3c0630ace23640d381ee96c3226c2ae851d0a2a07c43f085df09ca19bc58f859d11220e1c04948ad8aba0e1c1c588ac91630a7c45847978aba1e5c15187c6854b0a4c1524b41814a2cde0518502834f028c04e81a7035a2f52575c219041e23f2459c4d90a0d22c62ae8787853a1e1a456c8c3163e2302453c09316c2065a452c09701460912322c3850125179632285e4913f01b45c94877836221da305c65d0c15186e2fc861a913308a42814895974e024a440c66f10ff1674049487d91d20a4c47e417380da05ca43dc513057521de03681fb03ed21ce0d78b8e8fbb0a4c0f647b980ca07b23dacb4901ae055a388c29d056d19de10582090ceb088c0fc46738cee17c633885f08bd32e642e8405f8bd2229402f88730076014c04c80c5172e22ac28588b28be700ec58245e980be2f744394597818e09122a3c62b0bf216621dfc5e50c8a165a100c069017a08045d7405f877e227c02f80e9026200f45e08053160a216404c80970e4a1c6c156829d1151144e33185fe877f03a429081c104bd04c62b0815517422f0202fc0e90262017a0b9c1b7045607e2098c5210512097202fc05f02e60a8c2af805f17a62f5c14c85f303060b2c09885470ac20544388851310b104c62af805f17a62f5c14c85f303060b2c2a385610aba01ac1df817b0261144e05e8672877f017c0b985470be617a415183bf10fa044c36243bf8aba1ed40c18bd317ae0a642b384670f720efc43f81130a2517a6151855d0f6a21e40c18bd317ae0a6433a817b112e159c23385e9113519d6035855f17a62f5c14c8183059615842ae813182622d240ab8019017a014a2eec65b0bb917ce2f981730546017a2f9c5f30a8e0304339c52100a618e601e825e8be71a242a3805f17a62f5c14c85610aba157c165889d0186) (q (ReplayFast.packedGroup 6 0x7e40d8820b00362f02064cb4100262fdc0b2806301922374478804f035a0a4c135869311e224042b0855d040e21ac057875503da177c337859d012611a4494848f0bed09ae4788293120215842ae855f0596230c15a826b017200e434683a108ea18e424d80570d93147428a833706921b22346c55d0f8e15842af892908ce1f2431c849484d723c45f189008193004c135868d01921a4c2bfc2930026081c3ab40c98aba123c5fb816511d2234c47b804f070a10e4349855d091e23dc064806310c202bc04985a10cb2190c2bf819f08ee11aa389c2930e170ad43e747078762015a346c0130abe0b2c43c8561040e054c38388e910c222e409d82b50e4919162d0809289171584103815309160a4c322868d08722df4463468d8aba1d52322c55d1176218c482813b08721c5a245c55d11d2218445c88f702760ad421c871e84d7004c24588d3052609ac3498561040e17de1b9875284d7122c4698293002623542b0855d0abe0b2c13588b7017200e415a87c708721914471448b802617dc346869309151b2627084fc89170e842ae84750916013c10386c90e0f0a4c3ab4055864e0152364cbf702ca018c474886111e623d4057837b01262f842cf88ef0cba0b541968b908d1b1a34349c03916091a362b0820706e61a3414987528d1b081c2ae88f708721d8a344c03d160917de0098bf70ac215742af82cb04d602e401c85f70c8b0e8423a849b0c73109c02a45f7809e05940318311052606b449284f189e2240c462892f01661912278c37b012602dc05a88ba8623157c2b084970aba23a445c88f711e60ad421c847d0fdd09ae2af8013059615842ae85210a2a0dcc0a98311074211d424d83ef050e09aa188c55d09e20a4c18884390fa513c62af8561092e23a445c88f711e60ad423e87e6802713c400945d78ac2219c1b9815302761cba278c0970a42014c0e98638875300f459143218872159c190426b8ac20dcc0a983a905261e3c2788265116e09ac42f44f1910609ac42b43a99172234c430888702760994385431190da231c135c13b0e29063619e80568243032c1c880a88027004c0368223024207e20b6c0cb02630e4c054412181862dca082c89500ed004e28e85150026041402f816502c6304446c857b111a0fe42728911108a12ec09087e0820b04144548bf502d904165fa8c1080272d9c2b0855d0abe004c0c6805f026209ac08280c312120ea4278831108ea0fb424d833700ae00ec01e803917422164104870286230c442ae8bb90d920cdc02b803b00722e8442c873889e30e7444e43a981860b141d4819c820b148428a82870526041446e889104ca1e3a082c2930a42145414385d70aba13c434487db052613c42ae85f708ea0fb434688e7110a236c4708bff009a034c5e9866f11ae1f3c2d882c5020a045c45b468d81860a4c2b0855f009e09945e2888b17fe2f4c33787cf0b3a0b14049849b11060cdc05680570072215a344c5210a2a0a1c1ce889d0bee304c3cb8567058a243a2fbc43917aa099447144f185261e3a135c18d00be145428e84e504d62364488857b018612ec278884484d714540c6851d09ca04c402f852100260a1c149826b11ba22444958bb704ca1e32135c131031a017c290851500260a1c2eb8b67178e17dc1c9826a8bef030c2ae85150a3e11d443884028b831c1c14f871284d70a4c135878f0a2a147427285c117a6235c16287ce8b8309944478beb113509ae1498b8b169e1e3c13588df110222da135cb4f035a099444788831126226c25d80b516c104c60c6805f0a42145400982870bae157447688f111a6221c47c80c304ca0e1c1358b9317e604c42478337117202b443083a38072015a098c55d073a0fb423a80c30ac2157c479849b0162218401c813106de0ccc02b4131807201a40618081029604c2135c51d0a2a23bc27288970f7d063602f822900260e8c0c68311073e141c263826b17fa170448c426b84d608a42b0855d018602a403483730b822ee434945c185261a3a1d1c2290a42145414388ed11a6221c0618265031a0e7c34480a8831b145428f8bf5080d004e2b0855f0bee063402f801301860e8c1fc868d0b820fc40d18b0d175a1242346c5f7031a017c00983a307f20c4406185d70aba1a3445f8bb90d920cdc5d18c1b0e7204ec43346c9922e22fc2b0855d0abe125c41e89148d1b0fe4188805f16ce1b24432829307f20c44080855d070e1a343ed843917fe231c337859d012602b405a886d17660cdc60d46c985260fe418880c30aba232c5ae8321066e2e8c60d8717027621ba190c9370ac2157c19043a3874617042bf8b0c8b83148428a88aa8747145428e84e501860e8c46c89110af6303c25d84f18fc2047c3a283a99742014a1d1c5150a3a139414983a311ba24745f5892a87470a4c28a851d09ca030c2b0855d0abe0e8c23a83ef093613c449c87e1177a23921d1c2930746159c5f843a38a2a147427280c30ac2157c49b8439113213c4190c4970fae24ca009c09b031a17dc2b0855f00260e8c1ce839107e20c842488bb487470e8c23786c8802717dc0c683790136175c5b3889d07f20e4c5a785c11226237448e83a912560a4c25d80930b3a167c337865d0026185460c83148b8314540c6851d16ce17dc44e83f909ca2d3c1c9846506f2026c2eb892711b2) (ReplayFast.packedGroup 6 0x9dc294465b846a2c2a32cc5a90b2518e631c80ee8caf2e645e14655818a2c02328c34500b1193e22f83e48c8f11fc0c9464384aa14a231dc099012e0ab20e8c1b303a118e62d785a48c6f17bc5c4463587ae03c230fc61f022118ae16883148c4718941d5461f81be097216ec0750b2616a407742db85ba0b6c294461d81a6042a30ac55309e5176e2ed8314820b0184082460f815a2ea2304c0650fb9181610e8bf28c07014445a45f9870a23ea0d3c15d034d048e031812280ef018403b41ef80ca07ba092c0630249049e0318126862f014418b431580a20c521a9c06706a50c4e02883128637014418d431980a20c620edc04f03b5042e026810a820f01340834109809a0422081c04d02050d46033835080eb018403a407980c201e22fbc6650ca917ae33285ea8b7719942dd45c98ce2172224bc65d092d17d632e86348b5319742d445ef8cda2e3a247c66d091d177e336861c8baf181430145d38c0a17d22dec6050b79172e328864e8b7f194431d459f8ca2172a2cec65b0cad166e2fc86468b0317e431b457f8bf218aa2bec5f90c1d15ee32c86428aef19642e944f18cde182200ac5810029125e2be8014891f15dc00a448b81a6013459d426b82b609aa0ddc537037511a60628aee86b701bc1ad408580d20212041c06901050d76037835c86c301bc1b041f980da07e20f9c06d03e511362ae844c889f1574227444b8aba112a040c069010101fe034807e825f01ac097412d80d604b21d1c06d0ce90d5601e8afe864303144854311846a2eea152c1710bb109ae03180d10272048a11bc171022107d62158b1083db05c445141358ae62b92049c5f90c4501ce33685be80bf0184057802f00e5004e009806b0aba017c0b782a50269017e00985ef012615840298bc1012e017a0d3c0cf0226040a099c01b00462f7c5a44093807601ac2b0855d0265017e0ab8b848027017c00980c10a421a24029803b04bd015619d84dc8027004c0b981f500aa024c06281a700ae00ec01e80391742081442c8702834f0d2448c409380aa22fc43c85d680ab157c0fa82cb002605cc02a890111861c4c4784055802607d402a81ed01260a4c0d380c883e306bc0e84093818a157c1658173116223a447c88b9056a024c19b83a303e222e2049c17311d222e415a856711ee0e4c0598387018a05945b3855d0a2a147c47780510126166c33685cd046e01a401c870708ea05fc5878402846f23a445c82b503e315840a985f710c107b600981f50abe0b2c0b9805503da0a4c0d381f100a615842ae855f012e026c23a849b084e01620f6c1ed11d107c618883210526241438588c680ab004c1198bcb00a9069e01d80391742216438d40c9818a014a02ac013019208cc0fa855f059605940b988b116ce2fe404d83a109160c440d3803909e216742cf866f0cba177c30a81f109fe05cc06481a70972132402a8237062a248a121c323080508de1c1837b123d07de01f805283eb027c00941a78abe158424b805111de248448f88c1052611f434540c9873e22ca04fc3a9018608940b9824316e20822009c05f002603240d388d911fa1a2404f41a78192004c4898063117e056c0fa8bd1034e246448488fd117e02cc46c804f0422024c2ce866f0bbe09ac0628349046e015c476801703ed08de108823684d723f445f88d90abe0b2c1aa806d04d607e40d8809e84d7028c053826a86ab02cc02782110126167433785df11da08de0d681ee834f244c48b84390d2a11a40d3891903ef03141a4890b00ae006c01c820b03ed069e4898917087211a406283a50af61a5445f815b00c623f405988d9009e08445e880930b3a19bc30f85df11da08dc1aa81a7182e02a2234c57b11fa142c48a41f5921223f446c81f508d203142bf848e8b4308bc283457f87421b22272c03d00ad123e0f48057007a2332234c3a10abe0b2c59b826b8ac2157429085150abe11d424d842907de0a1c14841f58abe0b2c48b843911fa08ec2ae87f28193004c06481f504d615fc234855d091e1394475855d091e1a2438b44e5846e05d428e851510fa030434780a9180a0e74272446988d2241a135c1f50afe09aa234c68908d115fe03680c10d12014c00d80390cee07da135c1f50d2603242bf8bae83eb032400985210a2a157c16581f504d6240446182b517ce24a40bf828717ad11a638a88e683eb157c00982cb01922fdc0b280630ac2157413588dd120224ac461804f056a02cc234806d17ce24a43468071007202e40fa84750c72126c38385d30cb2168443480928d1b230c2b0886b02a617da234c90111860ad42af82cb11e20a4c3e7426b8abe004c16580c904d611a443c868c83eb01b4053839303ea07fc38bc50b03d2233a383c477017200e40ca81370e0e020238ac1e911a11a362328bf702ca018c2b081530d1a22dc46588ad10b6013c057809317e6167c441865d07f2185448688c08d1b0ad4059868d0bee217a346c16500c6013c392813b10de0e1c5f9809310ae167c5d8865d05aa2fea234c013019221e42af82cb0ac2054c23488cb0ace231a234c2b508d2159c43685f782761c92234c55d126e21bc21c813b0e3d09ae5fb88d5117622f44838567120a21e4027816500c6218c05680930b3e197430a8bf311120fe447f41ed91f2142c47940c980260324036822f03ea)))) (q (q (ReplayFast.packedGroup 6 0x5e415643b3876602a25d9c52309b92ec61e7802890f721ec2a14baf8a620a7c2b54bad8a6e0ff233cc1f9004e0d8a331c6630cf12ea617e88ee974705dc06e812e974314bc27c8568820b0144082483589f220d25c9c3d10a51162607685889723028c0d14b8f85fa12d25c6c3071717073425a4b7d8a620a7c5be48bd89f222f25c4c16f0151091e0268246970b088c1224b8183121b3a5bec1d90a2119ce1518bcd0ce615aa000c213000103ce01a80f296470e2459147db81661f6a5bdc0c100b517e60b585f88cb701a432d4077805e01da5afc22516bd24160b3890491870e2c4614b71816201d2304c2190c112da61c383508c07086c30148e388b2238a59dc37b167517de0bd85f696cf05ec58049a3805a268a497c463125d2bee1148afa966b0a7c59a476381ba1d8a0c6c0c30319048e0bd812291d315bc4744559874208bc054442f885e15625b0c42307c503ce1eb80f2940f06bc0f1431785a20c5a4b4c3a1030211d2480c1ad1201232e4b488cb140d2d7622c83e4969f14f424f84dc969b030c122412381ca048a32dc0b90cb52d2601c834916992d161a38b6a8fa702e43e94b0380762c0a449c17b11252d06253802896770b4c1a84b37898e2422599c0e508922d1a499c0c1122517de1cc89328bd7092c48144ff8a76137227ec4fd014e13fa288c4f90ad619e42f585f704ce144425e4b31844a0782278c32f006202c41be82d1121a184c5b184f10c520bb420783aa9647018c02881670b0a2432588c2d106fa1d4c2c98b6306252c3e0cf884503392c2e061891287b30f0c1ec45878b0e1522580c447025d2bfe15e82ae92f70184033897a92d304fc09c896895fb0a642c64aef82d62f0a1b2c36515e2280e43e830a934704fc0568074934316a42e14659805a02b432c499b8a460fa24ccc53b080d16362c682be92e3045c0ae8196891312241de496d8c2e2d8c58b8b6d00122f0a4b3c49f096125962918517080524e627a84f3093e12d2307c0630c1d196609f86588c8712ac321486d878a117c43649378a5615a2499c44708e924be03e837692570b541a8465980ea196407849298fba01d2444c5711111249e11d82ba924b076c2da810a89c7140c2714921853e2cd448fc2b70cfb175c33e491d88ae159248bc1cb110a096a48ac49f09c1244e1a5805a9223058c0b28b32921f115c0ab490d85a20cac189490b807e2da2484c39f0649241e052809b0345141e04d80990a0d11161b482d906b50efe068813d0249048e2228b46800706e40ef40018526000c0918001001e0efa001c5c70b8a17942ca8609000601d2482c439024d0efe10783be8c3b058c30e4903879e0b9c2944901842e076a238c45506ae11c247fc5130a9123f61e288fb8a7e14a247cc03b00b123be24f88ee91ef14fc1fe48f5849e03dc12f48f380fa081a478c2f5060600a22abc5350ae2155a477c4e9095d23b6258852504b5221e215888691d7149c12e48e98852221a473c3b109350dce231837291cb26844cc813b1291236e034806d11b5238e21683e291c301a4035846101f605520cdc06900d6066a121c53b048521c622c887085570a8c15548df85620b2a0cdc45d0336054a46ec3c307b50f1e037806b08a60f1c227468d812a1a3225fc4bf0a51236e0e582088b1709a42c58544919f149412f48cd919e23344d1813d12d9233e4678a028b17162c33548d980de01ac46ac3cd089d234e00f809d0221234609f813912cd233e4cd813f12c9233609c813b1295232e09e8970918f08ac0db81e0918b08945a941bf808a020a0dec1bd037e14a2247c04f0352123a385c2d70e15230e25d831891830d741b18455112922fe13b8110917b14bc2b548bb863a00a245cc21117190efe03a83bf0f7118d601a8634916f01b411680a8916b033c069893c9167038c5a348b1809a2e02456c04b005122ae25288a98a7a14a2451c20f035607ba44ec0a70136078400d805691170e5c445424782ba2dec0844241848e0264120489b88c601f40ab48998906172c33d489788b20f8a44ac3cd0899224e06b812c912313b40fa488f87c6148c257488d878e0f8a445c2df0649222614788878a6e1562442c5250969220e2b785649103119c241487d88a60f1c1f24871878a2f62437c1cb04bd21b618283e890d70bfc434c3c507cd219e2b9849090cb0f141f24863860a12d2331c663057d218617f84ae90bf128c014485b8946128401445138a260ae242cc0fb04bd215e0d881f2908b15cc2b2483d845a2f3a3f3c455089d1f8602280808fbb164430945f9809a17e458c810a834f00b402680ad0fb6069c2d7858e8fb704fc03a47d788ba055a3e9c039010111c623883cd08951f3e0bb80dd0259126604d80990a05124e24c856309251f1e071812c8f7f030c3cbc03f15f91d8e0bb81108eab05a413281028ea702c4018807689ab0d1c02d44cf899e135429442e3895214a2170c2e305c214a239cc227057a1c4a38bc2db06151c56125825a8e27032c122470b86620c92383c37f0bdd1b260bf81108d2b2cc415b468f8b5e2e22346c01700a51a2e0be8227057a09cc1534677844e165a33ac227048905b6113818102d919c60c0865a8cdf03fc06c825a85f7108c1e282fa8cdb11fc1d5466585a20c4a188c17d062119760c980750b9f16442e7427d84fa) (ReplayFast.packedGroup 6 0x3246025830e991f22c44b68adb80220c4a220c17b08822e0a35bc6b70d711e2614e829f0f1125ae1eb832b0dad1e0e14f87828c9b030c02d429595b6193414a48cb919625aa646c45f060a30da645c2ff16c12d762168b5c9913158c5e74c878a36149426e45858b0a31124cdcb631889262e5b183148fcf186c568444b88be0c144cd886287a700941e987e71316112a5c5c3091715321610480bd01012c860fe8b20859b0ea41664c83819e041a640c6110c6131fe2c889a2925302c44948c4498fb05a460f45138a5a144a372c82d08361b9263dc40d082a1bc261ec03518790ece29983b28d571aac5fe4c7981b200a2042c041010931de126825a98eb072c4b34c738182067a5c9cb93005131c623e8194978f033c0ae8bc692c7114422e812e810700e40414961980e0b6400943e380920f8a43ac3a110e9173e4b085cf12c531be06b80db089931b623083e896c30f145b04961827e258a3e6c13f027225823cec7cd05461e72568c15f016a168a563c22f03f129a622f83ea940329a456384bb15a1267e00e805692d725544cf813b134d258e4b5813912c5173e09e8a00833302b409f89a30b9e0662635c0d3178531a60de81f8836f06dc26481e098cf025c05283ba931705ec09645e987020e2c4c5410382ba17a40814c6582262522631c57d0b31135606284d498c315bc24d4647816a191a5e8ca2917a11cf638781d90e79317e24f84e7096131760db822b03bd074e06a81d302212d5e5ab8c4d807a2ffe04c8052979731340f280e115ef028c088491f979605c40a841a38182068a45ec8bd0476247a357c22917d22bda336c32d0cd917fe2b78bfe889f14dc2ff42e78a46113422782e717a91ab662e86af081a1ab23b7c76f0ef2103c35a4c5d883610543b44c5b88d604945cd863e855713e41554c5987960f8a62bc3d1080531561448b3e98a70a2438a4b2b8aba2caa628c04b1845313e25d8aa2802b0b4c01b8014989b06e40f14c4b82d6307a624c3891219311e1be890c826303140c08130988b0e0c16a8312988703440ad8124988303745b34c3f82d6042a61ec2d1065630ee1eb82ec953f2a7c25d8a96900f092414d826689b3136440347db805a1f6a61cc11318752ffe29b8c3891cf01f45ff465b88b6239a057c1810cb501de0578076911b114c446491182b624424b6c04d12d930ee0ae8c1e967300f459c4c3988521552289c5130a8908f61058209047a07e25e7c06b00d22f3a61bc06900de0dd261ac06b00de113a2f6c10d0bda100a619c10d05092e4e4048b928a33146428d80e6810702e40414c3189420be42574001815e000226bc4d70a511ade14e86b68fa30c243e84c2f894607142584c2d81322e425f0c53f17c130660e78c188adb092c45543c985f20f241f4450f8a1e15b25e7c095013a2f3a611c06f184523ee2ae88fa8e930a7c14e8748852f0a7414b48fb901223ea615c0c7034523ee1e688fa8f6b15943da8152985300fc02c4b25849e2c92613cabd08fa2b0a5b8c03116e130960bc8b4690bb054c0ab806b0266035c42e80490026308e16c8028984307644164c1f819e2f0a116c22d03f1301e6038012983b0b941ad4c1b8462078215cc29d057124de22b83d5025624dc5ea844e926f115c49b844d06ba04ac0da41298252113260ccaed182630623d0c53d101214a23c8c7910f41306607a825c8f070a743c14b938a7e2e4a60bc4b10a4a1284251825f182b03d40144c13849a093c01447d185f21f42404c251101130461e689369013094c01448078466078236cc6d90dae106c40346d9882a103436c47d181f6303a3d0c7d105461e8236dca9908fe2882205c6db081620244174c0f91ea097c1268028980b098412f824b0521300e0e5820a8f8b01f41b947958f8a0a8c3ca4791853e0a743c8488388ba220a06cc0d901b614a25ffc46306e92c965a3814e926f115c225492184920764592475f84762482355c0df0805198e331893688231d7c20884150d551d7e3af841d0d592ff620186c907f90abe04c8097055d2fee148825a85930a3c1644bf98a6a15bc219862e91cf15bc21988e6968314ec29484a5894a2d025fbc4a700512196211886497eb012c0e84bf386460d321e7c3cf1155151e2a383aa97e30a4412e42b7853e0ada3d7c29f0f5d2fb6212886497d713ac0fa4899913215b22ffc42b0ab516f62de8652897b03040ab43b383b212f21d6c3ad076516ee2dd85fe97cf1004201839d08e92f8e11980029013106440442e9879e0c741744be1879e14a25edc5a70c252f661458b3e97af03e40e7825e97ab0e641ae44ff893e13fa5e9c23303bd13fe19184fe957705440aa80bb010522a600d80270615202e24f88a8887b0f0c21e46db8db6102a373c40d0822105436c46db881e104c40545118a621442205c6f50db6102c3734a2997a62aec23f8a2897a711ec23c8a2497a3289c55c847d157d2f3e0d18152979705440aa80bb03452f1e0788b77032515ae48f856a978b0f1421283e2887f047421f4bc185b20d825d6c3c5084a2eb2253c53d094e14a2300c53b0a51167e2cf860097672ecc1fe4b5f81862d7a42fc4b709620c1c42f4baf89ee2eba5dec29f05712ee655c8ab506522aba33cc099013619e25dbc18b030e1bba5c0cb810e451a960c586a4976b028c0528678855b)) (q (ReplayFast.packedGroup 6 0x26c02780dd127a018c10b839d072e0e7c4ab895112b6059c21c85a301261b9c5b445c592921a2c4a344c5866a252c26b8943196e15ec4a9895b0db2251c39c8948866b037449e80cd0046131419a85c50f2e0e841cd895712a2241414985e28f2f131407080df10aa1e5c25f89588f2f14142624335898a15ec06e893d02ca135c4a1804f00c6038406f8217004a191419a89570f2e0df41fc894e8f2f131406e893d02ca018c10b84d71286013c2bd8645003e02341bc84cf815203144a9433590aa0dfc1c4894f099e0cd4484457b803e02340558cb701520e544a944c5803e02344ad857b015632dc0548953072613122f1c1f9128915ee4ad80dd127a059426b8943009e085c01181f9128a06b414987b900c6085c06685e31756171443f812707160e1c21b894f163e254226bcc9909ad136e26984db0a51135e01181de842f085c106802303be085c26b895b04421e5a26bc217041a008c65781e089a3134426b42179286085c4a2820d004607e227dc38104422db218ac4f908fa0584232894f05a20df41938cb7011a0c5430b857b12b20d2c4aa846b09f610dc591893d16ca0ffa4c5c94d129e0b441be805100de0c9c65b808d0732267c4ad81db127e030c64f8c011812089c4a18945129612ec0af898b1265267e1cc808d12db08a464f4017873e02341148c9f002e06344ac4615897225641a58614924b08d445ac08d15fd19de1a480cb00b5160e1148bba848f1b644a3417992da0c4a0acc0c500b5040e2c18900811b02341938cb0811b32844a9808d06fe255c33b894f02060fb44aa4103848e250c6508953011a0dfc4ab8181129605fc49d826502ea24fc0bd88b5196e11fc08b8cbd020502366508953196e05640ed893f011a252c0be8179030224ec45a895708fa24946598bc2924b19dc4a782471286025c08b8955067632b2046cca112a632dc4cf808d03b624fc33b894f048e250c0278159043a19142bb8cbb127605fc4ab847d197a065c1f88924997b025c05182b3056a09144a3492582fe24944ab4cbb848e250c6508953196e08740074cb9822e2552046cca112a632dc123894300c6023449e817702f224ec007894a996f02d457d499f897219dc4a7899f15eb0cf44ac499f8cee253c0528097133e0c9233bc6771961230e19486648cef32844a9837d15ea24ec0bb893d00c605641238943009e05c449f80b502fa252c10e8b6d16c6029405183270632230c25c8676996b0d2c4ac4af595ea255404b891312b12bd657d8ca112a60cb41be80b508fe2bd4659c5b90afe0eaa650ccb312b12bd608b82471286042457a8ca098cf0d24052809701461c4c1de813518cd32ce1a48cb1812e016a650c26512952dfe0598afb83b624fa57ac15902fa05e449d88b517851e5e3e5894a848f091c49d80970146014c00d8c9903bd091e12380a316fe077a123caf50972076c49f809712b21324266895b129e091c08b805b06962552123c0970f2e253413181db127e32841c582d1016a0ca412383151296185c0bc8181162e22d461f895695eb025c0518b7303c124964aa80970146076c49f8053022e006c49d8949124a250c13a81de924b25540ed893f022e24ec0bb893d012e08744ac8797129a016c19e8349129e254c05a8b22848f0564110838b12da091c032800d128a0c6c25c88c68d07098c0ef42c585aa0c5210fc337133e2bd20edc9590d06253c1628943043e076c4ad4683867a2dea0edc1db03d2252457d894683b71a244a0400f82d20134132800b16da2e54341800f03b5002e004800b124918761068225044e250c4a581ad04ca076c2da861c995f13244ac433592a60cd44ac4cad80ae32ae01e894103d219344a34ca9867a016a653c33d099a22741924ca5802e01bc04a895112b2015c1a48953067a24344a74c9f818602a264ec1370259266e0af82130bdd24ce032821916d922b616d88ac921b186405a805106f6019c4868947036e266c5b6815f02c2056c4a58957127a01ac285895b093219c2486c0b506f62c2c4aa866d133618a233bc50512b506de106820f042208544a28943036e256a30cc329129a00fc193805882630e240988956858b087c4ad82330992078400d8b04843f13dc64e893b043e32944a3421f8f7e25341c5893312aa243430c85830752250410f8225193d087e4a1821f097606a40ed894904ca0b1433b894a994b030402d83491947142c4a94c9d81823274650c9530692016a64ec95b018205c464e8947160a005c2ed80a7193f165c16289488bb7300460489430bb6251264ec50b12b5326e01f8b04993309d44a448e587160c623e5c27112911b9e16a82d3129e2534370c33300b91b660f489591282142c190895282630e0c1be895112a601bc0984603888e2c7a2f4cb630631176e4ac864d064e1efc4a6833d0692253c2f484bb05a2176c3df894d0186019410f804f0976180c1c582d104c607b449f89490d16252c02d832706920c543f38952898b159c4ab44bf898a12fa20bc331166d102e20586d90dce107420b86e08f3b096c59f804701fd1e2e20a841b1055173e2e788e48ea31d443cd82a30f951d4614f829d0f151d2e3ce829f053a1e323a4c7490e960a8c3a847c98f320a8c3e4476f8d5a1dba64bc53f080104a622b8128992b118c1b7410982ba0422649c01d0649) (q (ReplayFast.packedGroup 6 0x2cdc00e80588017049c4ad8017128e06dc0718953196e076c49f800b12760574026837d011a25541a5815918ca30a4277894d128206545b68b630c2a040a0cac065128a07a44a184c9118d05660ed893f001624ec0718953196e005c4a381b7011a25541a5837d02ba06540ac8c8e832b005c4a381b7001624ec071895306fa076c49f815d196e02344aa834b001a05e40acc32918522532046c37d02ba045c196808d001a323a093c017128e038c651408d822e0cb4093401783b624fc652801702b2256a00bc0e312a6076c49f808d002e079c4a7890d12a1056632687bf129a038c4a981db127e0cf44a78315121a255c4c589508017002c4a980e386920562005c1db127e002c04680e302c2056c4ab893d07f2253c4868951088e2d1a071c1db127e02340718947018632940ca81e7042e256c4ab83990bb506560ed893f12a224340ca894e842f038c4a381db127e329404681e712b6085c19e818d05be329c6558942842f038c4a387bf129a030c0ed893f062a016a0f3c39b12d906560718947018632a2071c00b011a2154071894f12920cf402d811100b2026c1fa826f003a132a071c0e3129a04c601f865081c70df40db81db127e32dc19482d102620fbc4ab847d01c504c6168832903b624fc1be81b7196e255423f80e3929201440ed893f001602341c6894b06260ad430b8b630aee2db40ca806301c5049e0ae817882070df4194862a81c7327449e40e1898e1402043c2d7082d003e065858280170094192894f024e24f4005837907120e0c1be895712a2254c223835b0bee0ec40ac400b95f6003c18d800b12ae04c4070893b042e033400c815d03cd003e0718943064a253c070893b042e021c115895b0976003c4a58227048d021e05380e31286002c4ab8325129e038449d80cd010e32dc5bf8953128e0e4411482230216256c4a285b70976040a115c0e31286038449d8217019a08d4117894b128a05a413288ae81c708ac093893d01ca038c42a853b057908ae157822b128a019410b8225128e2dfc070893b0462252c0b480cd00460cd2157c127127a03940128019003e008c42a81df03c20abc3d042bd8a520abe2618958854f11dc1d54131803e02340558cb701520e4c4a9400b8046002c4a1813104621a0c0058943026208c4070893b02d6085c06682a7172a01940b98944854f008c15741318016250c0118131054e2dfc4a38225055f0af425c81e0854f252c06680e1127604c461f8b990016250c0b5804d042e2e54499894504560c6a098c00b1286098c070832508ca049c49e80e5004626640f1400b81c224ec00582650586252a005c131128e0c944a782a712b612ec15780e1127605ac10b80cd057a002c5ca42c38262251c192894f054e256c25d82af011a098c2c242af81c224ec0668223044e25144a58265097e30fa153c131128e038449d816b042e033404682290af60c6c5ca82af04c6099449f894b05860a9a18dc02300ca178a157c131128e08a42bd80e1127605ac10b80cd11622e54632826304ca24944a5413181c224ec0b58217019a00645bf81db127e1b644ad813103cf22c408b8955196a0162098c02300ca2b1c4a2412783ce252c1578947024e0c944a7813103ce252c1578947024e023448d806301c224ec0b182af128e2dfc1cf41e7855e079c4a342af8636256c00f808d045215ec64f831b12b6038449d816300c60c944a7804d042e0de41cd83950b4625444a9861b05aa186418941e7824e2dfc0f3894301c224ec3028325129e007c046837906fa133a093cb7f0636256c0f3894301c2047428c893b02c60c944a780cd011a08d4117894b128a099414982af09ae049c1c4837d086e255c4a98ba507a22efa18dc1e71286091c18d8325129e079c4a184bb01c224ec111861d12890c6e192894f03ce250c25d80e11276023418d84db16fe0af44a382651296161657f894889b7079c4a1824701c224ec0f3894309b62524132894b063622d226dc32509b6253a18dc325129e0e2c0f389430976038449d816300c6085c0668263172a0af6192894f01c224ec066801f011a02ac65b80a912a60e4c1c789570bf225420f3c0230636079c5bf8b31128d079e08e831b03ce008c15e84d683cf0c944a780e100460e2c4ad823303ce094c1e880e68637008c18d82310f96077a18dc959063632dc5bf89530cee251a18dc4b912962564264831b064a253c4ad84db8716135e070893b00c6058c1cfc0cd042e2e5218dc325129e256c1c580e11276058c031804d042e0334012802304c60e7c4a38b7f03be317443f85a3014e25145cd861b0526049c21b836312a20b5418d44c581c6039426d4325864a0c8c00c80588723038449d801f011a05b4065894b180209944a14325804a0e4457a83248723038449d8217019a006404d8379073a0e5c1c8895712a2254c0b58067196e22c402b893b03b60cec65c893e897f16d4480439f844a008c3414335972a0af613181e2855f171c2f281ad0c110386070801917fd038600f808d073e02a419a894b09ae250c070895b0db2251c4a48273057a0aba070c39f12b2038406f8855097e14121cfc3351296135c4a1804f01ba24f40318217003e026c1bc84c5073e253c2e2895b06220e841cd895312ae25440b386190b09171636c85c4873f135c4a184c506f2) (ReplayFast.packedGroup 6 0x2d4c29e80c50156025443c83a90d1206bc0d684c313ea27ec4f0895f13a2273c4ff89f70062056c1c082150209069e5ab803d00a602645a9853d012a0ea40d784d3063e20241418145035a0972032c34500c9041e016813f1251036e02980990a3a16cc26e408d807a041a032caf300ca02344fd8af30e7e2a92046c08d04662f22046c03d035e06dc1d481a7064e0ccc06d8065011a281c13d8333190e097213dca07097206bc0ef820d16b20df402886890e7e27444fc89f100ce1f9c16241a7835e00f416c8aeb04f631740ef80a7034e07c41ae8369040d069e16c81a684f706bc01e81b78f2e041a0d3c2fd06b902364fb873f154501965ab806515e602343448a2e811b06bc01e808d020f2ffc0f0408d864e12e40d381070b72186c046410784c6019406d83430d1226a451880cf022a041a0d3c06506661a245164065864e2bcc1998343034e01946268b5317921e5a046c37d0631019605a815d009a06bc62e828d03be2d64503820d046612e413f808d159a29d45608ad906fa01942f484fa811b02d40ae804d08fe02345388ab7159e019415a8381170e25c20d3c15d01b60ccc57981af13922b2c08980cf034e317414681df14e62a3c106823300ca02cc458838b15ad069e57980db139204261318879034e263a06dc343066606dc080810901b600f4029809908e62d4a084c1b716ae098c268834306662bcc19381af18a209ec2ae89351262248c0098c25022e0df460d84b9021109ee5ab803d04f6014a084c3190c2e2c5c084848b142109fe3e58a8a84f706bc04a80990fba1ee20dbcb570ff206dc4f8887313cd06de13d8b9f01aa09e413f8919012a06da3fccb5705321fe45cf80d504f209fc04a809b12c206da3fcc25913cd1f7629e8b528f972a3c0468a9089a30ccc2f98a2d15e628bc1be88c9007a06bc1d48b5700a621e450f8263012a0264055897316a6018429e87b9019a094c06a80d701b6274450484d102c628cc10a8b948f73095c45647978f2e06bc01e81f103ba0ea443c87a183f2081a3cbcb4f066623ba3aac173040d1cfe13a8b568e1314f45a7849f05c206b234aca33145a12ec50c4491893605d4248455989da113a266c4e9169d0f561ea80e682b30cf465384cd004e056404c81e085bb1f743a9420180da15620d6c03b18f1010e1e68400800326d438482dd0f9e28340688063167e098412e88d3049e000453c820110ee0a344c18a6f14aa06b40278043174e0442021c02d049e072460982cf092e164c4d186948003097412782dd167e000454c817d0221000612e824f04c22cfc4da870905ba1f3c506873f0086260c09e800114de2bdc42b473f84ba093c1308b3f05ba07245ef81108e73080413042dd84c21a2416e40438e12010c05c807e85bb26d44f28a2305ba21e44c142dd8226033c016813f015a0b72384c9b5026e2cfc384826104ba288c127873f13ca044c43c89830e1600b4056873915311cfe38488790de71bcc0a7473982be033c0778b790b4a0ad42d78a790eaa0a3452a470b829e055c22b8c248e131a2413046f3921e19f234ac11102e2288a33dc6c7181a311231ec51b0a4a137a2cfc29b0d2a24820a0c59f0281174e27489668b7f28e453d81e914ad0a5e31e85bf0ba619ec14b45c18de61702383c13d00011bce14e82a30e111b9e1e2889689831304385450f81ce129214bc50f052d1b960c58bbc843b26cc510811313c5086610e82191491191632287f90e7e061c37946db8a36100a36cc7cf1129023605a808c8213045c08443d386b20f4a253c023094d00060b280008d8f0e0c495439581960e5235bc37d11851a9608a8c4a8d1704e46214683884621aa33ec17716c917ae29f85ea8cef0ca458844a7803224da128c251094d19460b18c6a86df116c1d882fd06dd19163228189031e1c92322c6a50da510ee240843b074a0d3c64a46318a6e10942aa462b83622b1a30ec46116c1155e27585568c332dbc322460583161812241c18f081e120a30ac53b06462eca304c3230a760f141fe4605966a19f45de460189f2214a1bac45506b20bdc1ba4395872a0ef2239c53b080504a623981288bf3072c60245f58db62a6a142c49f0c0108c620180d517f90656141828504620652149ca49052629322f2c28b0e29178e2b8828f110d176e01882ed18c601d22e3c259050917160ae81928b6f046431a42c98ae20b222dac2fd096d0e1e64b88f7021a22ea0edc38703b5168e00d802301fd16161bb845506c60dc2045c41f0c6217d430885d10626024404581928b070e2423d83131902107a2bdc38508f611aa28cc1190c8e2ddc31a4501808e010c0aa44db81b62ec226bc24b0ada2fda267c85b039612d2264c1cb181d04be06b812e897f010404042658396099420bc88504bd0e7e01e80588723304c12f438d919e12ca1bcc56306ed0cd60e4832581f2097a18dc18711fd0c56191891485870e3c1b3835e857b31ec37241a587620692157c16f18e509be25082d70969099617c830907c2303a123c24f01ea21ba117c51710c108ae0e480fd04bd02fe2b1836f06ea02fc03f40178166005a10fc6b7053e0a8c36342178ac6055a0f3c0b50e0d076e1698352836f06bc456419583720782005c00b12b1056602b889d1925049e062821e802f08545b6400b824e256c005894f067a))))) (q (q (q (ReplayFast.packedGroup 6 0x2640fc426996d61efc105426583860e420ebc26511b6072c391886f07920c2460941d5927212da069c0d303aa1b1420e84150f461eb417d87a683ab14b40ea86d3056e15120eac0d3082a07540eb87ed04d21cca0ebc1d501a6107429681d70a8a19ac2eb827f0db61cb213fc52d0a8a19ac2eb82fb0dbd075e3f282fb0fd10756069841503ae1fb40ea87d483af034c204854103ad09a60c3829f0a2507be0e582ff0e45075e23080fb0885075629685450cbe2cbc124829b04d2045c28940d381a61e3c2a4866b0bae1e7c11d871081a709fc369852d0a86197c59786610be21b2c124829b179a201c14a81d704d224440ea81ef01a6195c2f0427f84fe0aec18d875b057709fc29685430cd6175c2fc82bb05361bb215dc2bb0e3517e613f852d0a861984316854105221c942fc87ed01da0f7417589170ffd17e634885410fa21ffa13fc27f0a5a150c15bc66b0bae0ada13fc75b0a5a150c330862d0a820a443ff827f0bf2245c3f680e905d60f723e8c1cb0bf2245c27d825a8f97071c5fd40c7851a031c1f5427f84fe238417c87088dcf0be460946df8dce1b7a3e1c57516551ee628d85e88f43146c2f4831d18251e7646d84b10a4a2f5c60b444b90c6323422547978d0a1d94431844b89a6112a391c8f5099e12d4292822a8993236c6188c2f096e0c2426447038e062edc5c087f48cdb02d433646ef816a1c8a26dc4db10bd143e37788e10a1d13fe27484fe862b13a418a422f89da08ba1e9c45507a5129e01284a68f17158442e44db8942136a3c1c20b0eab0e8c104473f84961e7239dc16718b515ee0b0857a8e5f02cc4cd41e782c2079a336c37d0cd91c8e0b08c70802b019c00a426591b60992267c8db099d1c2660c85b28e071c8c350818f0e7519be024866e8ddf23843e846e78e5e1e9c36dc18717790c3e024830e869b0d3447142a191c20a842f688588797157446c83cd16810c6e14f870306361aca1a6c30105e60f541e58b5c819303241a642cd8d120b32218c2eb08611afe18a8bd309fd1aae23086aa8a1f03ec1508c6d039e143a35dc2ff07ce218425083d48c13108c304441b8d7e103420d86ba8d831b0414f86ce8c7b108c43440038a4e146c001863c86330a4418c46bf8d7e10543d546ab81f62192268c78b09a1185e12e85ed86020bcc60945e98a4e1aaa2d9c25b04c203e46094579879e097a2b6c3cf1826097221fc24d087d138629d832312ca138218ac53b0629143e0e383ca89f70be412683d489bb072c25b44db85ee12ba05ec209040a02f425f41e1918e078206cc0d901fd134e25084d2844b02643f041e183c2089410244c987aa132226cc53f0bd9134e25183d489a31bbc20686e282530f3409443e58a5215841f243d581fa0f521f1c3e307c91336086810a87ab03dc014412b82560f52262c113178d130e21086e6894b116c24d449580fa118c0a9444388860f9215bc23b056d10c6231843089171e0c3c9878305461f0a239c763123d110e07d852717e110fe2d1825e857708ec0c382ba886301f44738155069e10fa1f5c07d04110fa644f8206879f03e460a40c7818e2e1218fc2d105d90c660e588ec862f2a8452b84bb154d0b16162825e854303ec42c852718d9099e0ec851083af09240eb82a104cd0b9629386da85bb0df418942c58a4e0fa2146c07d041509fe07d88eb18d909ee292851b0a42149c2708be3190d09e617e84ae84db13b417f84310aaa158c44741f189da12da0eec46107d5069e0d3813d027626920d3c00b027225ba0bcc06b171105a62b9849480ab01541cf40db85ba040a006cc8f001a05e2046c15d02d22892032c4430732307202ac08d04b22d5c01e8053012a036c02a8101035e01940ac810a80cb00f402980c501b601540808065035e0d3426c81a681b700f40d7808d16ae014c04c8b530696095c19d83a90a7a036c0ee827b03e1077604a834b09321c22085c53f0806259428f81098a4e09e2046c1af011a00f413f8109074a01941468bf3007a0cec5ab805303ba15e42664109807a014c062809516ae14f4131826d035e019414682550d1212e402a83270646036c13c84a5145e03340ae810b0b72186c08489c1062e270a084c03d00a603140848b56851b00f4274827f83e20ea413dc8790ea909e65f08b9284db09741258b5684672abc55a89870cee2ae20dbc3d70b05015601e83a900a621e404c8b5300aa06dc274875503e106de5ab82790e7e00f4029809916a614f404a81af04ba0354014832301b60f3a0a2c4eb020b0a2c227405590f200f402983a916ae025404c809b16a60414439814500aa14f40d781b701b608cc0d7826d03f20d745d4820703e109b6172856c836f0c7c60381b6846701545ab810504da21cc01e805301322d4c062809510f201940d7837100260f3c01480e5101620720dbc31f098a00a202ac03d00a602642d9803d00a6025404c8b5316ae04141368259035a051429e80c500ca01545f941ad8a46143a0a2c03d00a602645a98879075206bc27487a103e104160828b5704962d5c01e805301322d4c29e80950506051425280d704b9051601e805316a22d5c04c8b530a7a02540d781450a51041601e8053013216cc082414589b60972082c1a716ae00f4029809916a614f41d4806504962cfc1418145079e2d5c01e80530132) (ReplayFast.packedGroup 6 0x26f22cbc995023227ba2a0cac10232045c4df81d313e1082612088a51812082229dc4eb0aa6016c54380c10232286a022c04b008a1e0a265c3f309951346154801288db0c8c29d823082d310240b484d10a8203fc0e5876e82d311b4228816887ef0fdc1f981b282072be40814579822e04644e981d31355156e29b855a86e3031405c8370871316bc308838915b62bba2bac23b0d5114164838507172214121dac45d076915960538be88a7b30ac0518596897b23e443c805b097a097c04b80c108ae2c92289c56f15c9078643c81e100b5143e04b87c689b3153c25b44bd90f212f402d41a38ac6085c0aa816f0345135e3ac86b10ee9133e029805516a20a02264c71311e513060e58714834f069c50281a711a2267224ec9bb136e002c33b89b8817b14fc40480bd0051110e5b58370887f119c59688dc887b220432588dc84a714fc129423d88b208f221dc2eb0875075618281d4885f118c3da433989fa18045494297853a119c19c811f052d0f1e29c83c70ade10ba1e3c3c70496028404e8539084a06ec1e284750ab6157c2b18529175a13045e2425384a630ca216c7790d6a0624382430d8c9e0c341f3441b837a197a20bc06d00d2081a0b9c22d02e60a021d9c76308010ce608f843c861725f425d898c8613177c311404180821e0a132c01b04c90af612587b88577072c3ce427f83961c8a138c1cb099108be117826c84df21e4105425d81fe20720cac7e7062502f608681948083010405e423d885a0972112c3c505f2136418482f9082d0786061820a826b28dc52681e914ed03fe15d80490f3a236c21a80ff096a0d14160410b8a7e14a42018273002503fe15d80d304961c540248bd711b610d425a8541048e1e7428780ff021613a429e88a90e2e0c2c611801304de0a641388ae28217150415d804911b610d425a879d068a13ca07fc24b17ae236c21a84b5048e118c03e828d0e360fac063878b02a6088c389824509ae1f1404b8b32817b09fc32f40498576012425a84a30a4a097c2a0849f0a2e147424e872301fe314c29580bd026a1514333859d0216106c1d982bc8217150415d80490e4612dc25a85230a2e127c49c852504be128c28e80ff047a010426780bd026a14ac2a286690b96035408587330cc5042e232833881ff078412f84430a260a1c06a80ff00821d5460140498576012416081ef087e0c0c17e865f047a08940fc40498a820aec60280490216149428b849f0dbe128c06a80d303c20a1c289c63b045a19d4102410b8a823014258810b09d223e2085c2bb09621504602804911b613cc38583410662110c21f80ff01aa042a15dc78505761a3425a84358a4a128425185788823092c21a42bb8576174c2a08797082207543cb82eb0a921984316874501d2144a15dc7970d661d743cb85a318a615043b2871b0b6a148c28e85170a921984316876d05761dcc22a86d90aca11b42ba46d98db20ce23c2c75d05fa1d923aec54118520752359c6b3082a1db23a2c5a318a61504602473389f21bec4268b430e89168e2a0876501a60b045d4871b093a1d3c29585450cce16743bf83b389f20eca224c71308921f1225fc09500a50eb616d82e287470eb41bb40bd8b4612fc1d180bc897f168c601820504ff09fc25f472d876a23e238dc71b09611c9e43c83a9040d0c3e16d830e8e4b08ec3ae471b971e13ca171c1b305c514062808aba8b1709343e5452d81d6125a187c30f1922097a124c52d0492162a385c1cb03de13cc264470789d231d2369c3c7111a1b4c43e41ad8a4a06b2221c29108850ebe0f18a0718ed09761d7849a845708ac12d81c304b90ed62f983b500a5067e0cf82ca8deb08ec43d43078a4a304c18384b48ddb006c03f461788460f1430b83e68dcf044c51846df91b6216a36dc2f907a91afe07b80fd00520b6c35f46d58f121f22203c4070daa063c3a046d58daa101c39345e98a360c8c2f446d385e60f52353c9bf13e2044c51540cb819630220c5c18b0d4d0ed61da849a8d8b12440ce849a8d7f03f462c469186121b9a337cbb90cde2ab41968aaa8cdf0cac1978ab28cbf321410245f98f2a0a7414f87848b67206440244078312061c3fd418b8dea062c36a433988020ce420342c18ada0b042b9826100b60a2404c80970182030c46f456d8a4212ce1cf843591f2097a160c261073e23e402d809916d6030c12f85270a36102c614828f03aa0b02205cc6904050b06144828f09ea016c04b80c30182016400d809903e60b0446f42c5951e29b40f48a468583016c04b839f11f2097c5b580c30182016400c84b30f8e0a3c2b182c1058a102c21a85f8839316cc0e181c90ad916f62b0855d002625842de465790de072c29284b08bf32a445088a751582272c38389908967085c38582ca871b12cc1c684a309420f3a12ecc1304b9178605688a68b7b0ddc1af451387ba1db20cfc0990146067a162c8f9073e30a4162426191f20e7c130445395b22a442858ad284bb0f5412e4443922e072c3378260874f0e9c0c480ed086312142de811a80030edc000441d8aba247220bc85b101223f21e4c8dd07b203a4218439180da01a4104431b8396097c18d8525172d0c6e0e588db04be0e442928b8c857723741ec80e905d6105a15bc4e90d7d0a6e2298c8a852b1494127824d096a0bdc183802884ff)) (q (ReplayFast.packedGroup 6 0x178c16040eb87fa0ffc1e8823681b7148c29280e680bf0624242404f88721cea024c2c101a500de0e580fe805f07340e2802880570b04148400b90f20874024803700be002c089802b12ea257413a81e912f100ae005804f043a012401b802f00be03ac1a580590056038c06d813f024e054c13a8159147e28ec51e812316e105660f48a6314c219dc52f4153843a00dc027802f00be0124075834b00b2002c08981270056038c06d853b13d627b409187da824f05641f8842903d215e2005c04f10f208740248037005e017c075834b00b200ac07180db0472002c4db89bb0ea6048c4dc81590a820fc421441238652048a075c5970c9e09d40f484bc80bf21e402780e3005e13bc09380db01d60e7c19e849d023211644c3402f809e038c06d821d10f223e41a5833d005e09641da402f91f200dc0f4804f067a0d2c19380e301b600dc024821d10f2054c02f802f14c62ae413a811713d900be01780770b32048c2bf866d155d017e02f8ae882a7298455a8275022e27aa091c5930c160b44177404f81b600dc10e88791562262402788f9173e031455e81a902a6048c19d8677156d06a610e8259009f036c55888791312018401b8049043a060c32586a7137e135413a813f157a299c5b8804f0422163c0f383ef1585061643c83790595036e4858c29068a192c06d8c29068a242c01b821d148607a4091415383d2290a091c4a514cd036e12c821c806f00dc01f8c29068a014c0618a88806f00dc06d8bdd01860ea402d80530246049c1a4864a824f2ae408c89ba824703ac10e80490b2e09d425e864f0352013c01588790c960cf4091800b137213c44de4123874a04644c38061063e164c4d140eb955e04644db40db806e21e44bf8a81150e04644d888f9173e031454284f115060cf4544403781b60d2c01b83a9151100de06d834b006e290a06dc90b09aa21e432688f9150a25fc54089b10226268c4ee859307e22d8c35b8a82806f13541a58abd06760d2c193890b043a012443c80b503062ac455b8a89131200dc1688bdd00c226fc353813f134609d42ed858f14ce03ac247405f84ea25e2024c21d01b60a441608127030a074c024823306962a22024c21d01b6061412c8291173e03140c18127059621e410585630092242c1bb825d0ecd012610e80db030a096414882c100920a840c181270596158c43c8153026e2e7c06280990416074c2b982b30a5a2ba402f81e90b2a1dbc2bb8a6515721bbc0f28abf0246090a024c183043a036c1488127059621e40c28259041615cc21680490e0206243ba4233950e045c4ee4185843a036c14882c1030a0d2c26a8183024e0b2c43c82170ae61a9c0c181010ec60fbc4668c27047906160c1821d01b60a4409382cb10f2085c2b9859702021d8c4668233057a097c01e805500a612f40628185047b1c3c3a082490e3106160558183030a2f4458e8437047a26f423f89ba847b013c08c89871572283c5438ab500c20efc1be88b8846721e40c185970ec6233410e80db0522049c16582170ae6157c16083fb066e0c8c1fc8bd117961cf425e4127843a036c14882c110f2060c5ee80c307522d7c029825f003208cc2cb823d097a1d8c36488cd057a17a4093849317a21cf2119c21d01b62f7414883a904be2d7c16084d506960cec13d89bf02260d2c43c818313e2299c4c48abd07de1bcc09f8427158611f439e421d90f2060c4c0823309aa242c54c8a950b460872119c879153604644d988f9173e03141878233068a2a72187c33d1539036e43c80db09c603142ce8a9b023226cc47c830f089d167606d859d0b4723e41a58a9c8b3b036c4858a9509c6031454c88790306260410ec21d07e219dc54b44e381b6014c01d89b302322a6c4898a9c861f0cf409882339536260454c8a9509e22a5a06dc23309720c3c01e8055073e014c2758099013603142718bf30676036c55b44e389d614d419984e28a7727a408989b6861f08cc18784eb0aa6167447c805b0b2e030c13a84bd0a82046429d81e9148115064d881e9135512f65328119135d0c3e11984b90306290c1878a8903d2299c25280db156e0cec47c83f10d4d12965608541022e09d44f840db90f2262426a890b157a036c558430f83062f7435389bf02322b0414585d284670c3c119842b09370e7c25e4429935e044c4ec430f85160c3a1daca3f147a25d451d84f114810c3e187854d0a810c3e119859d10f208f401d830f076a2e7c0e98555067a0b22187c54f0a810b2620183ff079a2c7211ec1830b2e1d8c0a7423390f2060c164856f085200f41cf80530866196c04a8099012e026c062823d0b7a124c12c82550b2e14dc44883f9061e127408c823288b319dc55a4429859210a416485ff059215bc43c818301c604c424d8493094a114422c88f90b2e2e8c1fc88cd0cde1ca222cc1830ade038c24d8459091a153419e85a30b2e00ec4b280d88b47060c2b780e3093611642498b03167a168a327ca41023226aa2d1c6c901be097a164c1830592168a2bcc9ab0226274a296c57914810c7e3058aaf0cde2ad418f82d10a59192e5608119137d168e0c1828b0b46154c2e986a704b22e7c5ee8a4301322a240f481e514cd174e215805b00b2025c45045a385161504145859d09da1c0a2cec05b00b223e404b80190222165e2cb8113022e) (q (ReplayFast.packedGroup 6 0x16a4008832f0109004652a8a4f16e2164c2d48b6300f203144d6802d0022021652b80ef018a26b4067808480232dc42c985a901620f5c31a80110bb505e606289ad00f20fc462589d681af00141b487e100de0b640e481be80bb035c02e416b864e0176002805c80c3018406289ad00f20014067816b1162307c10685b102f216444d18a1483ff03144d680cf027e00b403c8639187106461c78005068e0eea059c0c5135a04e4068807914ae18d40c88a4e802f00145ce838f018a26b42e1826b002e292c60482270525005e06289ad01a2056c2e18125086e00145ce80b314ba005c58f8a50802f056c03180510716005a059c079045208d452580b31499064616c803f067e0d920acc0c513ae26b4068807915e6293c31a81590b4902ce0598190835331245ed8634832b0cec02d417396d625da0acc5af0ca1054e00286e080ef0da403b83aa823305742e281190b9904ee5798a4e825f083405441198c2216bc18980111785038e528833114b5038619e8a5a81af0d0452d40c5800a2e7a03cc07900ea295205dca5501732dac055c34914b501e643c8079149e021e00281f6810b275c35b83f114a101e64bb8a5b000a016c1a5833d14ae13c4528407581c6296a020c87912ed00c602d8005840a00c452c80c1142a031452a847d06fe05cc05583ab0c4e164403c8041135a030450a8005012e04dc09d81528083031452a803114b2030450a847d06fe05cc055802d027e151c03a4005886e021c05c8a0b000a25dc09d81fe800b00c40028527086e02e422684551416021c09b80bb142a04e44d6808504ae093402040b9800a021c09b850e810f07fc05c8977018a29540188a5906fe00140b980ab012e11f40b080e1149a035c4eb8119149e11ac320859b1732175461c8193135a045c0438a568233151c5b840e1806229642b3849914b9035e06f88be810f0d0c47c403181ae021c5278005018a29540558097017203040188977142a29441f683f914ae275c23f815d036226b407085930b2a2e642bb86510b8a282c09b87c681c3031452a8b71026e04ec4498a0a81af030450a803114a20fb41fc8a57022e275a018c087149e02e44bb8031018a295435b8613181616440ac4087818a295406b837d14a20e0404340d781c2035c20480050a36149c04a803f0232100c16b880916b50466002851b0a4e09dc06f83f917f9035e0ff8a4d0306030c01f82c701ae03864858a5681af030c52582b50426057c05c897700c200140b980c514aa025c04a847f01ae046408b89ad13ae0fe42ec8a5110120144167819481af018434085e081231f3c4eb407786f6294a002c0e114ae01dc0b980c514aa02ac04b80b9018225dc50a847f0352293c0028137027e04ec4d68a0b01ae04bc529843706f60c2459d4005817225dc0628a550352293c0028a5101c2295c0608a1508fe01dc0b980ab16e216542cc85770afe0eac0488647022e07361fc89d68353001452880770136235c16b83330996296a002c0c514aa0df40608a1501c2295c03b81730cda18a43138b63181616440ac80050625056605c8977018228544d189ad0156025c03a81a9026e04ec21b8153825e282a070c07701c2294405c89771216293c0628a550186292c0e68051018a29541be8159149a05cc055815312d211dc0e2c1c5075505660608a150186292c030872f0b1e056452d4153818a29541be805102e610dc0a98a0b088e19ec52941538062030450a80c31496183c1098152838b18a45b186b6835302ac04b89a300ea1b1c0e240e187da01de0628a5514b201dc23e81fe80ef29640708a51017225dc0ff806100a2031452a837f02e602ac03b81e70c4501de0d480c514aa0dfc0618a4b041e292410886270b2201dc3158a34842305cc0628a5501560eaa070c0e10186292a102c0b912ed03860628a550a1629740708a5a83ff030450a408794ba021c52d4173818a29540b98a57065e0cb45278a5114b6030c0438a4b039b142c52e41c5935a035c529417394b605cc19380c514aa026c0d484c707e20fb444589d714b2030c05c80c112f601345258977142a05642c781e7041e168452441a9835229720d8c13f0d1e30e20d4c0c514aa030c0cdc50b149505ce19380c514aa29441948c29149d056603b84ef1469038604d809901c1054e43a8a4c81af04dc09d8a0b01ae2c02099c4470cf903e6299829f09f215aa063c28f0aae0b02052c5210a2a0a2c26785e4814714d42aa40a18a3a02840e584b08143158405080a3095a07fc19083768147147425a82fd04d1028628e81cb096a1efc102402f80fa0284063889b092a035c0178ae7083a10bc6128133014602942de81f9099100be0a980f90abe031c44d849501ae01ac03e8159005e0bdc1ba88e712062ed44594159818e226c24a80d701420a340b9828d0446031c24a80f90abe02842248c6881f3031c44d849501ae01ac0ac84db0a9603e20b9c8a5168d05660a980c71136125406b806b00fa00bc17b837511ce2ed45a34153818e226c24a80d700d6028403e83eb11e600bc4528375168d031e05081cb018d028615d80a101f213b416040a180de0254050819b0f8a239c17e83bc81f301f40e5831b048e300c1f58435096a03e411182fd05ee0b040148713048a162c1b988fb0cf1049e125828918a606c429f81728247) (ReplayFast.packedGroup 6 0xb4c06289ad006a01e417686070c1a177c2d5835101e210dc09b81391746282a030c00914a6019c0208a4d02be088406289ad00c2005c4bb80ad18fe21fa030c00d14ae0104526806100c702d40568a55017225da030c00914a6019c0af822105a603144d683d7006a2db430582ec808303144d6800d14ae018452783d714b201e4002804114ba02bc338897700d619640688a0a808303144d68061149e00d452c8181000a01041c988b71492060c10d806302da01ac0348a0b029e173c4bb867f0c1d018e0048a531492293c5258a5b064228d445185e70126076a030caf3008300c44bb800d14ae295452c80c5135a01045288063149e018461e406394b60d1402e4041800a01a43388a5d03020e7405482270335003652c800d00820176018817280832964006800507261222018c0c5135a04fc008402d815a05ca006c3ed14a2002452980c5135a0c9c1f78c4500e6275a004c00d12ee00b450a80c5135a04fc00884d500110036020836714aa00b450a800d14b211f41bf80b5006218941d58017864e2daa006c00d14a20fb4004400d805a2854020836714aa03144d68017149e01e40068a0b00c603440ad813900fe0204032805d00de001410680a90302293410c8213149607f437681f281030314016800d00820dac0a8407f86fa014405a80350c310036032805d00820d9c52a8017149e0ca41be802d142a02d4004806f00f200140bd80a9041a0fbc4eb815d00190196020836714aa005c527832906fa00b450a80b514b211f40e2405d80820d9c52a8017149e0ca41be802d142a02d406289ad00f20e641ab8a5900ba058423e8193075604dc09c862514160e245d189d68083010452a802d142a005c5278009018a26b403283ed07de29444eb837d06521994039cb19187101960168a150082295405a807914b2058423e805d032604dc3e9405d80621732020c191001100c600b8a4f001218442d786b714a20fb40bc8a58805b010400b8a4f001203144d6802d14a2135452a801101621adc1be8329026e04f45b18a0b0c520a9c157402d800a0654004401d95de16e430d8664802f0174004c0c5005a25dc01c801d0012293c1b48333010900260328137003a0b7c1cb80091416005c52c8167018a26b4068802d12ee295c03c86350b4a01cc092843706b60d9c52a85190061019601689770072005c52c80091416295c06289ad00f20014040836706d22954527832f08f20f5c20f80c5135a034403c86330b4e18d409c8030803b00b44bb803914ae03144d6800514a20074040836706d229540328a4e803b005c52c8a5714a203144d6800914160344016897700f204dc0d480d7149d005e00b802d12ee0da4527836714aa295c06289ad003a2944032cc3d0c0e184462340318d26285200ec017005a25dc00e807d018a26b452b8369149e0f5c1b38a55065e29a41b58009141600c4070872a806303144d6800511ae04e450a8175161d007606289ad14ae00b44bb801706d2293c1eb803506ce295419780091416034403c8005007201fc09b86350b5a15f41784017802e00745ea40178062293c0328399018a26b40048a0b01a200b44bb8a5700f2001446b8081026e18d42d28073002e28540a6835f094e0b9c21b812502c605944eb8a4d04fa08da00bc0c5135a295c0048a0b01a201e431a85a902b6146452a801702fe0562018c02d01ae25da004c00914b2111c0bd8031026e2e0a018c03114aa295c0168977001229641cc8447088a293c06289ad00f2021c4eb80cf0c6a16943088c470c062942043c00902662962030c60b0c5219b2004c03114aa00b44bb8a57069e03144d6807908f2022c0488147142a058403080b5032617442e68b990d4a275c0bb8009149e0da40b5808706b9002605a847900f205840c985d10b521734037834f018a26b4002832f0b6e001c0048087025e079a048c08b005a25dc0188a550072295c23c8465018a26b43e9836906d6293c53483d70e62124c433816f0e3a275c11d82051496296c0c68a50811700b44bb803114aa295c23c837f018a26b409b87d306d2293c197808b075618a45cc86a50121022e0188a55005a25dc09b80c5016e1ce45254031805a25dc002838f06ce00c409b808a80630014016897706ce0e3c018808b810200741ae4031805a25dc0188a5906ce0e3c52b8147142a0d74030c47b018a26b403c82cf05b20b7c5278a5107ae0cac0454031888e0b0a016ca57018a26b4038802d00622854056813f01de004452c80611416111c5788a4f07ae02cc4eb84c508ee17da059cc410fae17da030c031142a03bc52c80c5135a04fc0088a5702b205fc00b85a90165005e2e88016806306fc0308337006101860df8397018a26b452a8011026e04f4505816f13ae01843018a5880c302c41bf8060837f29440df821194ae03144d68079000a015c01f8a4f10d225aa0dfc327015606fa102c6a5163231220dfca5114ae03144d6807914aa00440588137027a282c0b789d7040a084452c8479037d084622383991629081603c8477037e29642238b67004a2c4a0dfc37d0712188a0b7c16f18822c3458380dd12c6219a077c0c5135a00b452b8079015a058409f847b0cb9021e3088a53072e0e6c5288a5d09f22392042c2d914061012008c08714aa03144d6802d00f2293c5b8859316c6)))) (q (q (ReplayFast.packedGroup 6 0xacc0e0801104b200b42958695005220d418585450cce17740188acd138a103420a8198806312ec0f5402d8c0200a634a8029159e27340838992802f005c002402994da2b5c25d8aca802f313c554400980aa00241298315007a001c02983a90d12025c04c89170a0e004406986010e4a29fa008c2b1058d0026012803d0012014c04d801107de035406e80df10de23041b8876480230024003803d00a600441d484d50d12072c1448b5b030a1d9200ac6fd106e03b43a34011807a014c04c83d1004a007c02a829104b214fc40480e7055a0a1a004c3d1004a007c0118055062a00f40038009066e004429f810d10120e1c143846504b20a6434480cd0b1a005a008c009066e1a241e88055062a001c00883f901aa037c1d4849307ce21bc27e876f08a5004602a831507a2004400483370d12033400f8023000e096435d8015002f180427e88790752114c4e689ff158a28cc56b899302ba04fc28c4015804a0f44200803d003e304c12c80e702f613f4232868901a60ea400a857315fa0b2a00ac3d117ce05a422940118a2e12ba004c03d0191001e21581f50a6e157c003800900320f4462b80d501be14a412f84ab0191002600385ff0a6e10ac0048965059207dc25740098856156c004803d00a6025c1458110801312dc258830303ee025442d4007885607d42b18537000e00240218895020a1d8a004c007085600245848333095d0026004842b163e0c742ad83f50cfa0414008852504aa12c2008c1f50ae210ac29b826d0bf217fc36a85630abe156c29480110032035410f825f0cae11cc20784ab017e020c0d088cb0b81004625188d30abe23c459c84d8801310ac0fa80070ae2156c2ff801106660022008c28b055206843228a2a8013156c14585630ae217fc26c84af04b211cc5844007800e073c00381cb03ea10ac2ad85370abe0c741f980070c8612bc29283f707f2158c2ff825900122f9c61a802901b604ac2fb80bf0ec9003e2fc800d881e087a004c09d02f6036c0144007866612da002c00702a6001c07080c5135a293c004807514aa001452b83d7065e00342218802801b00140628868800b001c0028194800f294400384d501560842003c00d000e285409b80110d2625da006c00d001e001c50a8171018a187a007c007142a00140068171033a031462a400d94a2002452982d50706003c00685b0801f00245298a5113ae003c622832705aa0e0c06289ad019e01440338079000a320c3288c7d04c6282c52684e5146a00cc1a98621092e06ac41e8a48801f002452982d50706184c006cc0b06a5001e003800d00b9001e003800d14aa11f405a800914a60e1406289ad064e003c5288015149e00d416983ab0c520cec3058c3b14ad0056071800f864e002452982d5000e003452a847d016a0e141d5862916c60b72006c00f068e003c00380c5135a00544bb89a30b2616445cc800d02f2294200acb45001d0036006800914a6001c1c2816100ce0144016887e801f00245298af3149e001c06289ad14ae0f5c0078a0b002a10dc01880171746077401c832b14a211a452b8af3149e002452980c5135a001c0078a0b0062005c00a84371746296c0c18b490fad00e603c86d6806300245298af3149e001c06289ad07ae0b4c03c8327066e160c528401d864e107a00aca570012294c0038af3149e0e14169857b0c7e302c1a8400f81a204e421c85b713421a2a006c00914a62bcc52782d3000e03144d68079001a0c9c19b834714a206dc52b400d801a275c0038465001203144d6800f01a2282c33e8c110f9d003e00689d7003a292c1aa8a35011e02245798a4f000e05840048a53018a26b403c8005001e292410c821b0356293452e801506220e542bb806b00d211dc3e68192801f00344eb801d149608345798a4f000e03144d6807900da003c52e8221149a05f40908a51006206a452b8b0b14b500c606289ad026e04fc5908976801f00245298007070a03144d6800f072a05dc23b8a0b0272013a00ec0050426083c10a8a4d149229740368310801b2bcc527800703fe25dc5b580c5135a033c0048a53070a01e41938337003a2942003ca59001a00245298007070629441bd8a55066e2bcc52783f9002f03144d68a5707ae01e44eb80cf16d619644bb4007800e00e4018801712ed00e609d800d14ae001c52c832b14a2005c4bb83f903fe275a003c00714ba01045268a59000a235c031804d0072084c10c8a4b0402015c6338a5a80af03144d68a59000e29740028041149a018c0268039043208040bd8a0b027203440bf89d702be003452b807914aa00c423f851912ee0464527806114a1013652c805114a201340e6403994b2001c52e83a1008229340af800d14ae00245298067018a26b403c800516da21fc2f7860b0b221734032897700d200e40378139141605ec054822914960ad40cb847708fe015c52a8469067e294461e8a4e80df057c0048a5300ce21fc2c885ef0b9a01944bb80790c8e02ea032c0c5134626b2003c007149e01944bb8af30061019600b8007149e01045268221001a295c52c800511ae0184528805100ca29541c9836d067e121c1dc406582be0024529806700f2001405a847f15a218dc2bf813700ee1f82030c33316d5001e0068a57018a26b403c83d700c2013400389d70cb225dc00b800914a6) (q (ReplayFast.packedGroup 6 0x943ab4089806600dc3b24077813601da043c037006501f601980370eca020401982fd10f20692019c81d01020bec019407b839e03fa028cbdd04dd009e03888528043009c010401b803601ec3c1404b8a460422021c455002d00be0058a20802f00bc00b87f2805f0b04025842b1112005c01787f0802f210400b804b00861dca017c0070095005e03e80170f661e1c45e401780a2005c5be8771005e204a03ec04b0516018c2ac804b00c601f4275805080fb012c082806280cf1064024404b90821dcc01b8846804b0a7456f85090b0d005e03e8067002e1cd4025812305161fc40128051907e22f414e87d880971ec4028883f03b2012c5be87f080a312e406384eb00a21fc437286050bf6119456e842b175e185203ec087002e210a033c06300ce00ac130406780ae0b040318049002e1cd43d887f10dd220940c3841301da046c2dd8bbc80af015c212806680af23e402740178ee6072c46d801704e207bc0eb827f089601f403182c101fa1a4436d83df04560d8432f802b09a215340de40178ee6072c0438815002e16d42768846802f1dcc0e588db102a0a5412d8063002e010c0154017810e1dcc40a80890582018c02480a10116144c00b87371076015c375408b8582018c2798318802f1dcc0508513002e1c7c3f780570d99005e27c852f0476005c45e87af0e1a015c35e40898582018c41487a90fda010c11d80f9104d021e3b980371081021662981270e4d020e011806280931d84041880d00860122041c80f01060b040318793091622f2041c2630582122c13340818582018c069404980c60124408407f8786119c21d83d880fb0be401c407993fa1a2437340778c7616f2004c4e90011018e12584b280c32fd412f4051907e2fe441c404b851e031c0184045864a0672020c5310ce5008e0f786870d060f1407b829b01fa216c17f88e3084601445a584b511fa008c5764029802600a414882608053010418084bf084601140e186d300820c041e2834d0052182458e8052805301140e1804105e60f5430b801305fe00a41e285ed05c614dc14888650ac60d34355872703f608b40cf81f8808b004c47a804105fe108c17d83c5066609745fe853710a10106211801309862d8431e888d0ac6010412b804b082e018402282910456008e18e8b7503a6008a030cb610c7a01042b182590599012e1d48040808b0964443404196c2158c211888d0986004c1e280450096018444388f5114a04440204061802618f402583910522108c07e805104b5012e022863d047e2e7a022c61d05f61f4c1054041852214dc5f340298846004c2b08b610a2a0f14290851d07ca0ccc0354013878a14fc12580450082018417d842300520bcc031851d0aba0f941b0801300f214fc5aa85c7009614fc03b4079809614fc121807784e6133a031c0410496011403080290a7e0f140d98423075a090c08688ad012a2dd2014c4230a7e0f142618b610c7a22342b080470366018c1718029163a2dd2031c423078a090c30488ab021a043c0da847480c30e7c020c41105f6097402082fb103e0116125886f0496011447e81cb0722134a022c561191614745c580588083092c1e2842500ee011418282f905fe01842af851d0aba06ec0208bc10026042c1398ae080c3011403b842504960f1447e828509560e440304045808a092c5f68425078a0f8c29f80a5051617941e38062808b01dc212824b0a7e0f142b1856108be11841f088fd05b601e41288beb008a0c3203cc4a905c6006c20d4077884a2f142b18b3c80eb101c0c5407390a2208c017878080e30a8c133406f95922b5425d8a6a80db16042d640698d3a1a6c03486a280d70f1411840698476167a033c13111f221a2032c5350c5d018e1e281b30d7d0086010826480c30bfc112405f80761cb202ecc370745015e20c83a680a3092c3d0404f97da158c318404d85ea23ba021c4e718e9001e27680068083139c0514039894212d201ac24f15da0c1a019c77d103a20cc01980350a9219843168bef00722104330862d08c6010407483db07ba0f041758c35125e239c1c78359039204a412c828d01960faa020c07d08c6226c0aa8183023a19ac2eb86610be21f7c4938bcd0ffe31543de403987860f22019c03310661be429587430b12210201ac4150df100ce37c8833082a00d42a486610c5a0f6c28684150a861984316803305d600d41ee4033882a00cc01ac0ed0e8500ce2a184550aba1d0c2388033108a1ffc0c386f480671d0c33485cb0cc21724425805f03120e940a183d300e21612014c2e107f90096275844e803f1da4012801f0516130441540258f5600a46108025003e0a3c018c3af000900b61cf81e08053007c06380258f561fac00f87691056072c62f882d18420a7c288401f905620bc01b8768802f0a7c2b5401186fa040a004c00910f200440fb80c304160d0c19980ff000e126427f83390e4a314c15e825f03a625942584011896e0026004803d00a6025442d84af001200f4029809505ea2bb2004c055062a00f4003800906660d0c00f8011004a014c1488507002d009601e83330686007c069885280230024199834305fe0bf419f8055062a001c19380111041008e58e83fe802300f402985070136025c04c8689075221e400f802500aa0d740088a00803f007c01184cc8023) (ReplayFast.packedGroup 6 0x271c07685c1034601943a5852f0902192456e856909ee07d419e806f057a015412f400f804a0034007401b80360102018c02500620052020c025002a0104018c00d000a0aa4018404588560052020c025002a0064020800504b2003436a85f9043e10cc49689c701da220c2e04041804a005400680410daa2fe40f281e301322dca020c015004a0a64006803f15a610cc36a403f802a009400680050aa613ac5228a6b03d22a3419e80c317ca010200dc0250032003401f801b008a087c00a800504b200340238a3f003b2f745cf8a85013207a455e801d14c50116002825901d2006400681170be600540228a130132030c50e81e9145e285c00ec4eb03c9006e0128015007e04042048019001a0aa400d801d006e1b5429b85ff067a03ac17281750079007601282a9043e26ec067801d19362ab200ec3d701e601b400e401b804a0aa4024808d043e28944dd887900362612024c115022e269201fc025003201242f98047001a07b458289ed132e00fc2fc83d713e50126023800d000a012412c8025002a074c5ee8b9f13da27544ef80990daa07a45fc81e513b501262048015004a21e4023800d0092012c36a8c61092612344418441034e1702025c00b14490126012801510f2087c36589ed144a26ec3b188d1029e1a7c5fc8068808f009400682a8808b2e7c4d2403d804a2c140608689008900de01b89ed001a07b201bc115022e26ec2f98a2480632ae42a98abc803f00dc033801e805720cc013c015000e0062006c0150516001600a800500c6001c00680270df1003600a800500c6113c27580070056212400a800500c6001c0158025001a22f43fa4027802a0014031844f09d6001c000800d004e103c00a800500c610ac0068a9b0bca009431d8b74804f00943f688bd1061001600a80190856005400288890551001600280270062079400a800d026a2a745858889169900160188019000a00ac42680150856113c006803d0caa1a242fa4031802a006400684eb1539001600c801502460aa400a84b909fa113c01381e5000a003419e8a9e804f005409182a900320054006802b0246009c227842b185a13ac54d8a21006200e436886f10d8611ec3af403983b222f435c402f804a0aa2013c015024600ac61682a9005e003600a8123001900960918014801b00540068063028a0054006824b053214e41418281002a231c01c806300560004443842b021a043c2f2855f0ac61cfc46281af16a62f3c5ec80a7008e2c9c1e78027040e17ac0a48024807300542ac8062801b006401586d5007200042fc800d002a13ac3a583af08560124357833d062d012600a84eb0e960ebc21585bf007a005427584ef067a014c28383168073113c00a402d802a15bc02f402b91d2005200cc261002a2dac03182c105520e7c24d88f900b2016c2b68b7b0c9a000429b80190132025c096825f0a4e102c3a488cd0d321bfc00580371456154c5134023802a10ac27584e080270964105400980860172000c001004600b2000c0010046004c00482c109ea0244120802b14f900060098023001200ac0118013007221c44368093000100e601c8023009100e6011801303aa004c02780fb0046002401c83b70126015a01cc04f084200e402540578522068403a8a22809f008c160404b80260274011800905220aa404789e315362c6c08b8a208073002401180130056096c01c800911a613ea01cc009096a00e425188d307a9012612c82608047004c011808a80832ae4037874a802714dc2128009002601ac02b8333178a158c19e863080271094027813110d100260098009045e018a004c009002714fc00983c5008203f404580a503a21792020c53f00260f14125806310ca18f42b08060806f104c0244035886e11d200bc44d002d00ce22b801680530f3400b4027804e0e1a00dc0ad0035009e28f804a80230ca40084023845e008a012c8d508e9006e08981b0802302c400840038a42000a00ac015004e00a40194015806601ec00a8027010e0a74031808b117a1c1c04a4015804a04dc00d8015002e009c3e180368037009c0438081002a005c03e8451006e01ec04583d300e21d7c18d81cb003600d404a846518de0f2a00ac01500fe0214013808700e6022414b807a802b00cc03d8015004b01cc0444015804e021c08f801501022f3402085f10bfa14243884015806e10dc031842707620054249808b08de072c012836306dd00560138087053a04dc0c1801502810026004808280470024011409d80121bf2039c00900e501d60048074802b002400a40958012214a049c0090b6502460048724811f00243c8408b80122142044c0090e8d021e0048800810b002441b408180121f0203fc009109d01f6004869680f700243f1402780121f8c00482c1006621440428707004e1f0201bc009104500ce0048780804b0bdc01c40098012021c04082fb0ec9002601280090066020407f81c7056d009601280870efd00960048033006e1d3c1558756801301f415f86690b9619845f7862d004a00cc1448c55001203d403d803701021d9434287770d5a1db403f82fd0e12216c00b835905d10026012808100660a240048c5501d203fc0e3807b006e01f415f86610c5a1d9434286ad0eda23741ed8017078215741e980bc804b00cc01b808100fa022417d86ad0eb6))) (q (ReplayFast.packedGroup 5 0xc07488790032002c032804501160124513401b8006003c076800d0476006c00e804715121a24346807f19360e3403e401d800603a400e88790032085c032401d8476006c001800f01da0034017807f0016286a00dc09310f2030c1d48096801f00040154003803201b4000801b0096000c2078021008a272c0078050800700340178085003a099c0278003001628aa00dc00d0036021401088bd109631d426e82fd102d006e00d8007000220ca00dc40f031e003402280650ac610f400d8029002e119424186490ca62b742eb8b3517420ae43c6402180da009c043800d0032009c010874d011e1dd414f840f117a006c3bd40218002009c3b5401b8006011421e89a7005211b200bc0590766005a00ac07500d2103c042400580b60012009c0310009000e001803716f5000e0028003003601945bd4003800a00cc02b806100ba012404a80030296004a001c00d00ae018402e8015006600840ef8095009201cc026806b0a06000c26f833504be06b40a383e8809b01740248563013100ce02b806116f60174024805700c20174039877d000a158c2af805700e2127c019804d15da096402f8500806700cc13c4099854a020202fc0e5165100e602f8004801300040044025804a00e203bc02500ed00560128c2c800f001c00a4097804a082204ac0250a79024e01285648123144c00a408f804a135a046c0250ae9022e01281a2811300943604087804a1ffa042c0250da9020e01286c481030094239407f804a170203ec0250ea101ee012874a80eb009410f4073804a3222038cc5f002901be630801480db17fc00a406b804a241a034c0250bf1019e5f5801480cb07d400a406388660052030c5550029017e2a7801480bb15bc00a405b8a9a005202cc5370029015e29a801480a70094390404f804a1fda025c0250fd9012601281a080830094367403f804a1ff201bc4eb002900d6012879a806713b400a40318aa6005200ec0250f31006e2a88014801f096400240098036002400780e9006210c400a8025008e003c0188879173e01dc04c80e9001a063c3f6843f003a07940ef8535005206e200ec00517ba006412c801c80630094006821f0061007601f82c4801f003c0238015000a096451f800d003a0062004c0150036011c00c8033001e26ec0048035008207c401b8aac808304c455e403787ae1b8a01ac0370095002600a887908ee1a245ba8a290096026404b809b006a001c55e834500121b72019c031002a009400c800d0bf210ac00a8025001a087c43c801908ee271c07685c10346019402084670ace00cc56a850502ad01060128015001a006443c8477043e) (q (ReplayFast.packedGroup 4 0x2df43db40038032009c000800d00c6000c1a48005000e116c5be87a4800b0064031800306920cf422e806f002a0af401e4001801e0064006887900020014031800306920d1419e8009008e01ec55a898700222aba002c027001e2122000c027001e212400c8003067a0d24002840910f20af4000825f16ea1a2403b849308ca005a000c00d03a600b401d89650ac211740004007800e0304037400f801a009c007801f00361eea007c0270032002c007801d0ded003e00c80270016003c01f807d04cd003e00c800f081e002c298829f16fa063c44c84670025007e0058018802f024400680270ebe1e92009c0270052063c00180130f7614c414f889908ca005c021881a803b009c0068041011222f200dc027001a00d403e88bc800f001c04140018002036200ac0070921002e03380078072000e001800b008e00343b1807510f200640e981ed029e233400386a08017000c006800b18ba01d4017809f10f20154101808d1511002e00c8023001a000c03a800b004a1bea005c00d005e000c03a8a668007011c001800f01da0034074800b00fe01b400d80810032011400a401b8ac6019400c40158002003400a80e900360074030401b81d2146c03c825e801701b4000801b0006003c07680e90016007c207806500a6007643c808a8017) (ReplayFast.packedGroup 1 0x1004e003403e40018002099c00140018002009c00680348007000400f8027007d000600c800b004e003c0008003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21122 : (runProg 6 (evenMask 217) (s21122,get4 s21122 0) p21122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h54 h56 h63 h64 h68 h76 h84 h90 h93 h94 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s21122 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5648 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R Z7297 u28 28),Z1114,Z1114⟩,(R u107 Z2238 107),Z3618⟩,⟨⟨Z295,Z6172,Z295,Z295⟩,⟨Z1389,Z7697,Z1389,Z1389⟩,(R (R Z2475 u46 46) u64 64),(R Z3997 u76 76)⟩,⟨⟨Z493,Z6512,Z493,Z493⟩,Z1753,(R (R Z2874 u117 117) u120 120),(R (R Z4931 u22 22) u50 50)⟩,⟨⟨(R u71 Z751 71),(R Z6992 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1987 7),Z3323,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1149 7),(R Z7444 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2269 107),Z3665⟩,⟨⟨(R u71 Z326 71),Z6244,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1564,(R Z7750 u28 28),Z1564,Z1564⟩,(R u121 Z2541 121),(R (R Z4745 u50 50) u76 76)⟩,⟨⟨Z615,Z6644,Z615,Z615⟩,(R u107 Z1796 107),(R u121 Z2960 121),Z4984⟩,⟨⟨(R Z807 u76 76),(R Z7072 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u71 Z2023 71),Z3386,Z5441⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7535,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2325,Z3753⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z6324,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1639,(R Z7792 u52 52),Z1639,Z1639⟩,Z2642,(R (R Z4807 u50 50) u76 76)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6887,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1858,Z3071,Z5040⟩,⟨⟨Z864,Z7147,Z864,Z864⟩,Z2083,Z3443,(R (R Z5504 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6056,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7598,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u126 Z2393 126),Z3859⟩,⟨⟨(R u65 Z428 65),Z6436,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1700 65),Z2663,(R Z4861 u76 76)⟩,⟨⟨(R u7 Z714 7),Z6919,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1922 u117 117),(R u126 Z3198 126),(R (R (R Z5254 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7246 u52 52),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2180,Z3521,(R (R (R Z5577 u53 53) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5670,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7305 u52 52),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2242,Z3633⟩,⟨⟨(R u7 Z305 7),Z6192,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 Z1421 90),(R Z7703 u52 52),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2485,(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R Z518 u43 43),(R Z6536 u28 28),(R Z518 u43 43),(R Z518 u43 43)⟩,Z1758,(R u56 (R u54 Z2882 54) 56),Z4953⟩,⟨⟨Z771,(R Z7007 u52 52),Z771,Z771⟩,(R u7 Z1995 7),Z3337,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5766,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u71 Z1165 71),Z7458,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2274 107),Z3691⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z6260,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z7768 u28 28) u52 52),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R Z2556 u117 117),(R (R Z4771 u22 22) u76 76)⟩,⟨⟨Z629,Z6664,Z629,Z629⟩,Z1819,(R (R u121 Z2964 121) u122 122),(R Z4991 u38 38)⟩,⟨⟨(R u1 Z814 1),(R Z7080 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2048,Z3415,Z5465⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5838 u50 50),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z7568 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2339,Z3758⟩,⟨⟨(R u71 Z369 71),(R Z6344 u52 52),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1655 u94 94),Z7823,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2646,(R (R Z4818 u76 76) u93 93)⟩,⟨⟨Z683,(R Z6891 u28 28),Z683,Z683⟩,(R u68 Z1863 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5208 u22 22) u93 93)⟩,⟨⟨(R u90 Z907 90),(R Z7165 u52 52),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u121 Z2117 121),Z3452,(R Z5514 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6076,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7621 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2415 63),Z3863⟩,⟨⟨Z440,Z6452,Z440,Z440⟩,Z1706,Z2695,(R (R Z4877 u50 50) u76 76)⟩,⟨⟨(R u7 Z722 7),Z6928,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1957,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5270 u22 22)⟩,⟨⟨(R u20 Z971 20),Z7257,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2187 u122 122),Z3572,(R (R (R Z5604 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5703 u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R Z7393 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2256,Z3642⟩,⟨⟨(R u7 Z315 7),Z6212,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7728 u52 52),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2501,(R (R Z4456 u53 53) u117 117)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6576,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1765,(R u57 Z2946 57),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨Z779,(R Z7032 u52 52),Z779,Z779⟩,(R u71 Z2010 71),Z3373,(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5774 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),(R Z7484 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2282,Z3725⟩,⟨⟨(R u7 Z338 7),(R Z6288 u52 52),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7774 u52 52),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R Z2608 u118 118) u122 122),(R (R (R Z4778 u22 22) u50 50) u76 76)⟩,⟨⟨(R Z649 u93 93),(R Z6684 u52 52),(R Z649 u93 93),(R Z649 u93 93)⟩,Z1847,(R u63 (R u57 Z3031 57) 63),Z5014⟩,⟨⟨(R u65 Z843 65),Z7119,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2067,Z3424,(R Z5482 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),(R Z7590 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2377 126),Z3763⟩,⟨⟨(R u1 Z392 1),Z6400,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),(R Z7842 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2652,(R Z4833 u76 76)⟩,⟨⟨(R Z701 u94 94),Z6895,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1893 u38 38),Z3116,(R (R Z5222 u22 22) u93 93)⟩,⟨⟨(R Z913 u84 84),(R Z7200 u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 (R u107 Z2125 107) 121),Z3471,(R Z5519 u93 93)⟩⟩,⟨⟨⟨Z247,Z6104,Z247,Z247⟩,⟨Z1372,(R Z7671 u52 52),Z1372,Z1372⟩,(R u107 Z2438 107),Z3875⟩,⟨⟨Z462,Z6472,Z462,Z462⟩,(R (R Z1738 u38 38) u50 50),(R (R Z2715 u84 84) u120 120),(R Z4884 u76 76)⟩,⟨⟨(R u71 Z736 71),Z6942,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1973 u118 118),(R u126 Z3303 126),(R Z5287 u22 22)⟩,⟨⟨(R Z1049 u53 53),(R Z7263 u52 52),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R u107 Z2224 107),Z3591,(R Z5626 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5736 u38 38),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),(R Z7421 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2260,Z3649⟩,⟨⟨(R u71 Z321 71),(R Z6228 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,(R Z7736 u28 28),Z1553,Z1553⟩,Z2505,(R (R Z4734 u22 22) u76 76)⟩,⟨⟨Z559,(R Z6596 u52 52),Z559,Z559⟩,(R Z1790 u43 43),(R u121 Z2956 121),(R Z4972 u93 93)⟩,⟨⟨Z784,(R Z7058 u28 28),Z784,Z784⟩,(R u71 Z2018 71),Z3380,Z5436⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5817 u50 50),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,(R Z7527 u28 28),Z1182,Z1182⟩,Z2310,Z3735⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z6304,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7787,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2613,(R Z4800 u76 76)⟩,⟨⟨Z653,(R Z6712 u52 52),Z653,Z653⟩,Z1852,(R u121 Z3048 121),(R (R Z5032 u53 53) u117 117)⟩,⟨⟨(R u65 Z851 65),Z7138,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2078,Z3430,(R (R Z5490 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z6040,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u90 Z1328 90),(R Z7594 u28 28),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u126 Z2386 126),Z3823⟩,⟨⟨(R u65 Z421 65),Z6416,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1692 65),(R Z7851 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,(R Z4842 u76 76)⟩,⟨⟨Z705,(R Z6899 u52 52),Z705,Z705⟩,Z1902,(R Z3120 u122 122),(R (R Z5241 u22 22) u50 50)⟩,⟨⟨(R u20 Z926 20),Z7218,(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2157 u46 46) u58 58),Z3503,(R (R Z5560 u50 50) u93 93)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z6132 u28 28),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1381,(R Z7692 u28 28),Z1381,Z1381⟩,Z2459,Z3883⟩,⟨⟨(R u90 Z483 90),Z6492,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1746,(R u63 (R u56 Z2830 56) 63),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6962,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1977,Z3318,(R Z5296 u22 22)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z7281 u52 52),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u107 Z2233 107),Z3613,(R (R Z5634 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5653 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u94 94),Z7298,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2239 107),Z3619⟩,⟨⟨Z296,Z6176,Z296,Z296⟩,⟨Z1390,Z7698,Z1390,Z1390⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4105 u53 53) u117 117)⟩,⟨⟨Z514,Z6516,Z514,Z514⟩,Z1754,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z4933 u22 22) u53 53) u117 117)⟩,⟨⟨Z758,(R Z6996 u28 28),Z758,Z758⟩,(R u7 Z1990 7),Z3326,(R Z5419 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),(R Z7448 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2270 107),Z3670⟩,⟨⟨(R u71 Z330 71),Z6248,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 Z1566 63),(R (R Z7752 u28 28) u52 52),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2542 121),(R Z4746 u76 76)⟩,⟨⟨Z620,(R Z6648 u52 52),Z620,Z620⟩,(R u107 Z1799 107),(R u121 Z2961 121),(R Z4985 u50 50)⟩,⟨⟨(R Z809 u76 76),Z7073,(R Z809 u76 76),(R Z809 u76 76)⟩,Z2024,Z3390,(R (R Z5450 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5826 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7537 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2332,Z3754⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z6328,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1640,(R Z7794 u52 52),Z1640,Z1640⟩,Z2643,(R Z4808 u76 76)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6888,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u68 Z1859 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5043 u50 50) u53 53) u117 117)⟩,⟨⟨(R u90 Z895 90),Z7153,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u57 Z2089 57),Z3445,(R Z5509 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6060,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z7600,Z1341,Z1341⟩,(R u126 Z2394 126),Z3860⟩,⟨⟨(R u65 Z430 65),Z6440,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1701 65),Z2664,(R (R Z4862 u50 50) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z6922 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1923 u117 117),(R u126 Z3202 126),(R (R Z5260 u22 22) u38 38)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7248 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2183 u122 122),Z3522,(R (R (R Z5582 u53 53) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7322 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2253,Z3635⟩,⟨⟨(R u7 Z306 7),(R Z6196 u28 28),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1424 90),(R Z7716 u52 52),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2487,(R Z4393 u93 93)⟩,⟨⟨(R Z519 u43 43),(R Z6552 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1760,(R u56 Z2888 56),(R Z4955 u38 38)⟩,⟨⟨Z774,Z7017,Z774,Z774⟩,(R u7 Z1996 7),Z3339,(R (R Z5425 u50 50) u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5768 u50 50),Z35,Z35⟩,⟨(R u71 Z1167 71),(R Z7459 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2276 107),Z3696⟩,⟨⟨Z334,Z6276,Z334,Z334⟩,⟨(R (R Z1602 u93 93) u127 127),Z7769,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2596,(R (R Z4772 u22 22) u76 76)⟩,⟨⟨Z632,Z6672,Z632,Z632⟩,Z1820,(R u63 (R u57 Z3019 57) 63),Z4992⟩,⟨⟨(R u1 Z817 1),Z7086,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2052 u38 38),Z3417,Z5466⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7578 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2342,Z3759⟩,⟨⟨(R u71 Z370 71),Z6348,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1656 u94 94),(R Z7825 u52 52),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2647,(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117)⟩,⟨⟨Z689,Z6892,Z689,Z689⟩,(R u68 Z1864 68),Z3102,(R Z5209 u22 22)⟩,⟨⟨(R u90 Z908 90),(R Z7168 u52 52),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u121 Z2119 121),Z3456,(R (R Z5515 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6080,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),Z7623,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2423 u43 43),Z3864⟩,⟨⟨Z444,(R Z6456 u28 28),Z444,Z444⟩,Z1712,Z2700,(R Z4878 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6936 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1959,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5271 u22 22) u50 50)⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),Z7258,(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,(R Z2188 u122 122),Z3575,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5727 u38 38),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z7406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2257,Z3644⟩,⟨⟨(R u7 Z317 7),Z6216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R Z7732 u52 52),Z1461,Z1461⟩,Z2502,(R Z4524 u38 38)⟩,⟨⟨Z547,Z6580,Z547,Z547⟩,(R Z1787 u43 43),(R u57 Z2947 57),(R Z4966 u93 93)⟩,⟨⟨Z780,(R Z7036 u52 52),Z780,Z780⟩,(R u71 Z2012 71),Z3375,Z5431⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),(R Z7488 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2285,Z3726⟩,⟨⟨(R u7 Z342 7),Z6292,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1606,Z7777,Z1606,Z1606⟩,(R Z2610 u122 122),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117)⟩,⟨⟨(R Z650 u93 93),Z6688,(R Z650 u93 93),(R Z650 u93 93)⟩,(R u68 Z1848 68),(R u57 Z3033 57),(R (R Z5017 u53 53) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7128 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2069,Z3425,Z5483⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z5864 u53 53) u117 117),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u121 Z1277 121),(R Z7591 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2380 126),Z3764⟩,⟨⟨(R u1 Z398 1),Z6404,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z7844 u52 52),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩,⟨⟨(R Z702 u94 94),Z6896,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1894 u38 38) u53 53),Z3117,(R (R (R Z5224 u22 22) u38 38) u93 93)⟩,⟨⟨Z917,Z7206,Z917,Z917⟩,(R u121 Z2126 121),Z3472,(R (R Z5534 u38 38) u93 93)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z6108,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1373,(R Z7680 u52 52),Z1373,Z1373⟩,(R u107 Z2440 107),Z3880⟩,⟨⟨(R Z464 u26 26),Z6476,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1740,(R (R Z2717 u84 84) u120 120),(R (R (R Z4885 u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6944 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1974 u118 118),(R u126 Z3306 126),(R (R (R Z5288 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z7267,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u107 Z2226 107),Z3593,(R (R Z5628 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5738 u38 38) u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z7435,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2261,Z3651⟩,⟨⟨(R u71 Z322 71),Z6232,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1554,(R Z7737 u28 28),Z1554,Z1554⟩,Z2506,(R Z4736 u76 76)⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z6600,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,(R Z1791 u43 43),(R u121 Z2957 121),(R (R (R Z4975 u53 53) u93 93) u117 117)⟩,⟨⟨Z800,Z7059,Z800,Z800⟩,(R u71 Z2019 71),Z3382,(R Z5437 u50 50)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5818,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z7531,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,(R (R Z2316 u46 46) u61 61),Z3739⟩,⟨⟨(R u71 Z362 71),Z6308,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7788,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2632,(R Z4803 u76 76)⟩,⟨⟨Z654,Z6884,Z654,Z654⟩,(R u68 Z1853 68),(R u121 (R u107 Z3058 107) 121),(R Z5036 u50 50)⟩,⟨⟨(R u65 Z853 65),Z7140,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2079 u120 120),Z3434,(R Z5494 u50 50)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z6044,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z7595 u28 28) u52 52),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u126 Z2388 126),Z3830⟩,⟨⟨(R u65 Z422 65),Z6424,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1694 65),Z2659,(R Z4847 u76 76)⟩,⟨⟨(R u7 Z707 7),Z6900,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1919,(R Z3121 u122 122),(R (R (R Z5243 u22 22) u53 53) u117 117)⟩,⟨⟨Z943,Z7222,Z943,Z943⟩,(R (R Z2159 u46 46) u58 58),Z3505,(R (R (R Z5562 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨Z292,Z6136,Z292,Z292⟩,⟨Z1384,(R Z7693 u28 28),Z1384,Z1384⟩,Z2461,Z3885⟩,⟨⟨(R u90 Z485 90),(R Z6496 u28 28),(R u90 Z485 90),(R u90 Z485 90)⟩,Z1749,(R u63 (R u56 Z2834 56) 63),(R (R (R Z4894 u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z746 71),Z6965,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1981 7),Z3320,(R (R Z5298 u22 22) u50 50)⟩,⟨⟨Z1103,(R Z7285 u52 52),Z1103,Z1103⟩,(R u107 Z2235 107),Z3614,Z5636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5661 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7302,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R u107 Z2240 107),Z3620⟩,⟨⟨Z298,Z6184,Z298,Z298⟩,⟨Z1391,Z7700,Z1391,Z1391⟩,(R (R Z2480 u46 46) u64 64),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z515 u43 43),Z6524,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1755,(R (R Z2876 u120 120) u127 127),(R Z4935 u22 22)⟩,⟨⟨Z765,Z7004,Z765,Z765⟩,(R u7 Z1992 7),Z3328,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5762 u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z7456,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2271 107),Z3689⟩,⟨⟨(R u71 Z331 71),Z6252,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1574,(R (R Z7761 u28 28) u52 52),Z1574,Z1574⟩,(R u121 Z2547 121),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩,⟨⟨Z621,Z6652,Z621,Z621⟩,(R Z1814 u67 67),(R u121 Z2962 121),(R (R Z4987 u53 53) u117 117)⟩,⟨⟨(R Z810 u76 76),Z7077,(R Z810 u76 76),(R Z810 u76 76)⟩,Z2030,Z3412,(R (R Z5458 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5828 u53 53) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7557,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2334,Z3756⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z6332,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1649,(R Z7817 u52 52),Z1649,Z1649⟩,Z2644,(R (R (R Z4809 u53 53) u76 76) u117 117)⟩,⟨⟨Z679,Z6889,Z679,Z679⟩,(R u68 Z1860 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨Z897,(R Z7156 u52 52),Z897,Z897⟩,(R u121 (R u107 Z2112 107) 121),Z3446,(R Z5511 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6064 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,Z7601,Z1358,Z1358⟩,Z2401,Z3861⟩,⟨⟨(R u65 Z431 65),(R Z6444 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1703 65),Z2665,(R Z4863 u76 76)⟩,⟨⟨(R u7 Z719 7),Z6923,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1951,(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7252 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z2185 u122 122),Z3524,(R (R Z5594 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1129,(R Z7357 u28 28),Z1129,Z1129⟩,Z2254,Z3637⟩,⟨⟨(R u7 Z309 7),Z6200,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1427,Z7723,Z1427,Z1427⟩,Z2488,(R (R (R Z4405 u53 53) u93 93) u117 117)⟩,⟨⟨(R u107 Z535 107),(R Z6560 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,Z1761,(R u57 Z2940 57),Z4958⟩,⟨⟨Z776,(R Z7020 u52 52),Z776,Z776⟩,(R u7 Z1997 7),Z3341,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1169 71),(R Z7472 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2279,Z3708⟩,⟨⟨(R u7 Z336 7),Z6280,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7771,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2602,(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R Z646 u93 93),Z6676,(R Z646 u93 93),(R Z646 u93 93)⟩,Z1823,(R u57 Z3022 57),(R (R Z4998 u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),(R Z7097 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2057,Z3420,(R (R Z5469 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5843 u53 53) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z7588 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2344,Z3760⟩,⟨⟨Z387,Z6368,Z387,Z387⟩,⟨(R Z1658 u94 94),(R Z7828 u52 52),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2649,(R Z4830 u76 76)⟩,⟨⟨Z693,Z6893,Z693,Z693⟩,Z1865,Z3106,(R (R Z5216 u22 22) u50 50)⟩,⟨⟨Z909,(R Z7172 u52 52),Z909,Z909⟩,(R u121 (R u107 Z2121 107) 121),Z3469,(R Z5516 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,(R Z7625 u52 52),Z1369,Z1369⟩,(R u107 Z2428 107),Z3866⟩,⟨⟨Z453,Z6460,Z453,Z453⟩,(R Z1734 u38 38),Z2706,(R (R (R Z4879 u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z725 7),Z6937,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1963,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5273 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z1044 u22 22),Z7260,(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u107 Z2220 107),Z3579,(R (R Z5613 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),(R Z7413 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2258,Z3645⟩,⟨⟨(R u71 Z318 71),Z6220,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7733 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2503,(R (R Z4636 u53 53) u117 117)⟩,⟨⟨Z550,Z6584,Z550,Z550⟩,Z1788,(R u121 Z2954 121),(R (R Z4968 u38 38) u93 93)⟩,⟨⟨Z782,Z7044,Z782,Z782⟩,(R u71 Z2013 71),Z3376,Z5433⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5779 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R Z7491 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2294 u76 76),Z3727⟩,⟨⟨(R u7 Z343 7),Z6296,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1614,Z7778,Z1614,Z1614⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4782 u22 22) u76 76)⟩,⟨⟨(R Z651 u93 93),(R Z6696 u52 52),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1850,(R u121 Z3046 121),(R Z5030 u50 50)⟩,⟨⟨(R u65 Z847 65),(R Z7132 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2074,Z3427,(R (R Z5484 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z6032,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u90 Z1316 90),(R Z7592 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u126 Z2382 126),Z3787⟩,⟨⟨(R u65 Z415 65),Z6408,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z7845,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,(R Z4836 u76 76)⟩,⟨⟨(R Z703 u94 94),Z6897,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1897 u53 53),(R Z3118 u122 122),(R (R Z5227 u22 22) u93 93)⟩,⟨⟨(R u20 Z919 20),Z7210,(R u20 Z919 20),(R u20 Z919 20)⟩,(R u121 Z2128 121),Z3475,(R (R (R Z5547 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z6112,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1375,(R Z7683 u52 52),Z1375,Z1375⟩,(R Z2451 u127 127),Z3881⟩,⟨⟨(R u90 Z472 90),Z6480,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1741,(R (R Z2718 u84 84) u120 120),(R Z4887 u76 76)⟩,⟨⟨(R u71 Z740 71),Z6950,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1975 u118 118),(R (R Z3315 u120 120) u127 127),(R (R Z5292 u22 22) u50 50)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z7270 u52 52),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u107 Z2230 107),Z3596,(R Z5632 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),Z7439,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2262,Z3661⟩,⟨⟨(R u71 Z324 71),Z6236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1557 63),(R (R Z7739 u28 28) u52 52),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2507,(R Z4738 u76 76)⟩,⟨⟨Z599,Z6632,Z599,Z599⟩,(R u107 Z1793 107),(R u121 Z2958 121),Z4981⟩,⟨⟨(R Z805 u76 76),Z7063,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u71 Z2021 71),Z3384,Z5438⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5819 u53 53) u117 117),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1210,Z7532,Z1210,Z1210⟩,(R (R Z2318 u46 46) u61 61),Z3741⟩,⟨⟨(R u71 Z363 71),(R Z6312 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1637,(R Z7789 u52 52),Z1637,Z1637⟩,(R Z2635 u52 52),(R Z4805 u76 76)⟩,⟨⟨Z657,Z6885,Z657,Z657⟩,(R u68 Z1854 68),(R u121 Z3059 121),Z5037⟩,⟨⟨(R u65 Z854 65),Z7141,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2081 u120 120),Z3439,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z6048,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7596 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3854⟩,⟨⟨(R u65 Z424 65),Z6428,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1695 65),Z2660,(R (R (R Z4853 u38 38) u50 50) u76 76)⟩,⟨⟨(R u7 Z710 7),Z6908,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1920 u117 117),(R u126 (R u121 Z3156 121) 126),(R Z5245 u22 22)⟩,⟨⟨Z961,Z7239,Z961,Z961⟩,(R (R Z2162 u46 46) u58 58),Z3512,(R (R (R Z5568 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨Z293,Z6160,Z293,Z293⟩,⟨Z1386,(R (R Z7695 u28 28) u52 52),Z1386,Z1386⟩,Z2463,Z3886⟩,⟨⟨(R u90 Z486 90),Z6500,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1750,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4899 u53 53) u76 76) u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z6969 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1984 7),Z3321,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨Z1105,(R Z7288 u52 52),Z1105,Z1105⟩,(R u107 Z2236 107),Z3615,(R Z5638 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7303,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u107 Z2241 107),Z3632⟩,⟨⟨(R u7 Z304 7),Z6188,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1393,Z7701,Z1393,Z1393⟩,Z2482,(R Z4248 u22 22)⟩,⟨⟨(R Z517 u43 43),Z6532,(R Z517 u43 43),(R Z517 u43 43)⟩,Z1757,(R (R Z2877 u117 117) u127 127),(R Z4952 u93 93)⟩,⟨⟨Z770,Z7005,Z770,Z770⟩,(R u7 Z1993 7),Z3333,(R Z5423 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z7457,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2273 107),Z3690⟩,⟨⟨(R u71 Z332 71),(R Z6256 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1600 u93 93),(R Z7765 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2548 121),(R Z4749 u76 76)⟩,⟨⟨Z625,Z6656,Z625,Z625⟩,Z1818,(R u121 Z2963 121),Z4989⟩,⟨⟨Z811,Z7078,Z811,Z811⟩,(R u56 Z2047 56),Z3413,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5833 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z7559 u52 52),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2336,Z3757⟩,⟨⟨(R u71 Z368 71),Z6340,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1653 u94 94),(R Z7821 u52 52),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2645,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z680,Z6890,Z680,Z680⟩,(R u68 Z1862 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u90 Z899 90),Z7163,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u121 Z2115 121),Z3447,(R Z5513 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6068,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R Z7603 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2404 63),Z3862⟩,⟨⟨Z436,Z6448,Z436,Z436⟩,(R u65 Z1704 65),Z2694,(R Z4866 u76 76)⟩,⟨⟨(R u7 Z720 7),Z6927,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1954,(R u63 Z3231 63),(R (R Z5266 u22 22) u38 38)⟩,⟨⟨(R Z969 u67 67),(R (R Z7255 u28 28) u52 52),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z2186 u122 122),Z3525,(R Z5601 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5698 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),Z7366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2255,Z3641⟩,⟨⟨(R u7 Z312 7),Z6208,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u90 Z1433 90),(R Z7725 u52 52),(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2489,(R (R (R Z4408 u53 53) u93 93) u117 117)⟩,⟨⟨(R u107 Z538 107),(R Z6568 u28 28),(R u107 Z538 107),(R u107 Z538 107)⟩,Z1763,(R u57 Z2941 57),Z4959⟩,⟨⟨Z777,(R Z7029 u52 52),Z777,Z777⟩,(R u71 Z2007 71),Z3372,(R (R (R Z5427 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5772,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1171 71),(R Z7481 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2280,Z3713⟩,⟨⟨(R u7 Z337 7),Z6284,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1604 u127 127),Z7772,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4777 u22 22) u76 76)⟩,⟨⟨Z647,Z6680,Z647,Z647⟩,Z1829,(R u63 (R u57 Z3029 57) 63),(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨(R u65 Z840 65),Z7098,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2061,Z3422,Z5481⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5848 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7589 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2346,Z3762⟩,⟨⟨(R u1 Z389 1),Z6384,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,(R Z7832 u52 52),Z1659,Z1659⟩,Z2651,(R (R Z4832 u50 50) u76 76)⟩,⟨⟨(R Z699 u94 94),Z6894,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1871,Z3115,(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨(R u90 Z910 90),(R Z7186 u52 52),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u121 (R u107 Z2123 107) 121),Z3470,(R (R (R Z5517 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6100,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1370,(R Z7647 u28 28),Z1370,Z1370⟩,(R u107 Z2432 107),Z3868⟩,⟨⟨(R Z461 u26 26),Z6468,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R Z1735 u38 38) u50 50),(R (R Z2714 u84 84) u120 120),(R (R Z4883 u50 50) u76 76)⟩,⟨⟨(R u71 Z733 71),Z6941,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1971 u118 118),(R u126 Z3302 126),(R Z5275 u22 22)⟩,⟨⟨(R (R Z1046 u22 22) u53 53),Z7261,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u107 Z2222 107),Z3589,Z5625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5733 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1141 7),Z7418,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2259,Z3647⟩,⟨⟨(R u71 Z320 71),Z6224,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7734 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2504,(R (R Z4716 u53 53) u117 117)⟩,⟨⟨Z553,Z6592,Z553,Z553⟩,(R Z1789 u43 43),(R u121 Z2955 121),(R Z4971 u93 93)⟩,⟨⟨Z783,Z7048,Z783,Z783⟩,(R u71 Z2016 71),Z3378,Z5435⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5784 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R Z7522 u28 28),Z1177,Z1177⟩,Z2295,Z3732⟩,⟨⟨(R u7 Z344 7),Z6300,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7780 u52 52),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z652,Z6708,Z652,Z652⟩,(R u68 Z1851 68),(R u121 (R u107 Z3047 107) 121),Z5031⟩,⟨⟨(R u65 Z849 65),Z7137,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2077 u120 120),Z3428,(R Z5488 u50 50)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z6036,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u90 Z1322 90),(R Z7593 u28 28),(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u126 Z2384 126),Z3789⟩,⟨⟨(R u65 Z418 65),(R Z6412 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),(R Z7848 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2657,(R Z4839 u76 76)⟩,⟨⟨(R Z704 u94 94),Z6898,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1899,(R Z3119 u122 122),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117)⟩,⟨⟨(R u20 Z922 20),(R Z7217 u28 28),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2151,Z3501,(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z6120,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1379,(R Z7688 u28 28),Z1379,Z1379⟩,Z2454,Z3882⟩,⟨⟨(R u90 Z476 90),Z6484,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1744,Z2825,(R (R Z4889 u50 50) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z6961 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1976 u118 118),Z3317,(R (R (R Z5294 u22 22) u53 53) u117 117)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z7276 u52 52),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u107 Z2232 107),Z3610,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5741 u38 38) u50 50),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1148 7),(R Z7442 u52 52),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2264 u43 43),Z3663⟩,⟨⟨(R u71 Z325 71),Z6240,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u63 Z1560 63),(R Z7740 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 Z2535 121),(R Z4744 u76 76)⟩,⟨⟨Z609,Z6636,Z609,Z609⟩,Z1794,(R u121 Z2959 121),Z4983⟩,⟨⟨(R Z806 u76 76),Z7064,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u71 Z2022 71),Z3385,(R (R Z5439 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5823 u50 50),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1222,Z7534,Z1222,Z1222⟩,(R (R Z2320 u46 46) u61 61),Z3752⟩,⟨⟨(R u71 Z364 71),Z6316,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1638,Z7791,Z1638,Z1638⟩,Z2640,(R Z4806 u76 76)⟩,⟨⟨Z663,Z6886,Z663,Z663⟩,(R u68 Z1857 68),(R u121 (R u107 Z3060 107) 121),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z7143 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2082 u120 120),Z3441,(R (R Z5499 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,Z6052,Z194,Z194⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7597,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 Z2391 126),Z3858⟩,⟨⟨(R u65 Z427 65),Z6432,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1698 65),Z2661,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z6915 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1921 u117 117),(R u126 Z3195 126),(R Z5248 u22 22)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7243,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2171,Z3519,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨Z294,Z6168,Z294,Z294⟩,⟨Z1387,(R Z7696 u28 28),Z1387,Z1387⟩,Z2472,Z3898⟩,⟨⟨(R Z488 u76 76),Z6508,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1752,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4927 u22 22)⟩,⟨⟨(R u71 Z749 71),Z6983,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1986 7),Z3322,(R (R (R Z5303 u22 22) u53 53) u117 117)⟩,⟨⟨Z1108,(R Z7292 u52 52),Z1108,Z1108⟩,(R u107 Z2237 107),Z3616,(R (R (R Z5639 u50 50) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21122 ok21122)
