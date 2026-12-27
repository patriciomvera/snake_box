import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s38263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 7674539171474529533974) (lf 57349)) (node (lf 15235080355) (lf 123154631311456) (lf 15235080355) (lf 15235080355)) (node (lf 5436416009) (lf 8412724203990356328502) (lf 5436416009) (lf 5436416009)) (node (lf 1108016365720846502) (lf 1130517865746268182) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 105562444922904) (lf 7969732118148251156512) (lf 106507)) (node (lf 130304007577741) (lf 105560632983576) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 1130525563669954602) (lf 16040902862) (lf 16040902862))) (node (node (lf 5570256915) (lf 864791193073483830) (lf 1071957877524906022) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 9150449837458353291292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 954875278705459276) (lf 16577716375) (lf 16577716375)) (node (lf 2105581) (lf 828744803935240200) (lf 2105581) (lf 2105581))) (node (node (lf 10805813389) (lf 918844284475113544) (lf 972891881070067792) (lf 10805813389)) (node (lf 5033746499) (lf 918828889500385324) (lf 5033746499) (lf 5033746499)) (node (lf 6376087583) (lf 1117018059967430756) (lf 6376087583) (lf 6376087583)) (node (lf 3211559) (lf 8781505937789120135176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1138823) (lf 3506533) (lf 7969741119849947774998) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 126451354222603) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 105559156588602) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584129097) (lf 1130522264061280282) (lf 7584129097) (lf 7584129097))) (node (node (lf 81000834017453136398098442) (lf 7516389387) (lf 6272640672762163413028) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1026937269984591896) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 1035933474257322048) (lf 62128917192783) (lf 62128917192783)) (node (lf 958547) (lf 138002266783818) (lf 958547) (lf 958547))) (node (node (lf 116558702723204) (lf 100064887177270) (lf 8191327237512327004198) (lf 116558702723204)) (node (lf 11584834534455804051498) (lf 9150539909450900865052) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769369) (lf 9150621000632472748108) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 7010483398720960593928) (lf 3219847) (lf 3219847))) (node (node (lf 10805829783) (lf 954875280248963148) (lf 999913472794427462) (lf 10805829783)) (node (lf 55531042086981) (lf 9150593961442522431532) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212113) (lf 138002668888144) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359035) (lf 5682272791614206427148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 7453367393773962166294) (lf 4630814725)) (node (lf 401417) (lf 85767946993688) (lf 401417) (lf 401417)) (node (lf 59928820162635) (lf 1035940071326974010) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1130534359092019232) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 1026906483658555403) (lf 8781442902787499622436) (lf 1302673)) (node (lf 11879678096) (lf 125351842578456) (lf 11879678096) (lf 11879678096)) (node (lf 123709085524113) (lf 1116998268758081600) (lf 123709085524113) (lf 123709085524113)) (node (lf 1859795) (lf 1130517868833275972) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421454856) (lf 9060565050) (lf 882806693846089776) (lf 10330573015638421454856)) (node (lf 34638576148527) (lf 85769424027676) (lf 34638576148527) (lf 34638576148527)) (node (lf 52233044189259) (lf 9150611997831264501844) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178765) (lf 6494001586253917896712) (lf 3178765) (lf 3178765))) (node (node (lf 53328528744465) (lf 1026937272333533268) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377247941) (lf 1026920777309962294) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 1130517864806744072) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 8781343810401557757964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3473791) (lf 7453232287984164061210) (lf 1122439)) (node (lf 26941055131661) (lf 864791188308672536) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 123152416636986) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1130511269750145062) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 900814492534374444) (lf 765703200816054310) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 8486322014807327686684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762974726248130400632900) (lf 8486511190180933402696) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 1130534363252768862) (lf 2023607) (lf 2023607))) (node (node (lf 85772310036618) (lf 105562445135936) (lf 8191327243009885143088) (lf 85772310036618)) (node (lf 1441187618913386528) (lf 94565516656684) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321693) (lf 1117019159478976602) (lf 6510321693) (lf 6510321693)) (node (lf 3424537) (lf 7231916385199915925512) (lf 3424537) (lf 3424537))) (node (node (lf 1008894837821505680) (lf 126452897726554) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 8412616117599299239990) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497681061) (lf 137998105100300) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342667) (lf 8781442889593360089100) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3473755) (lf 6493974572352735019030) (lf 548869)) (node (lf 6778298403) (lf 1117015861950873696) (lf 6778298403) (lf 6778298403)) (node (lf 119310502109321) (lf 8486529194683838267446) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846502) (lf 1130491477735243802) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 116557292929048) (lf 8191102054232423186464) (lf 1155211)) (node (lf 1062946280693907596) (lf 109957203165208) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 918839883140268096) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 855780694075883568) (lf 16040902862) (lf 16040902862))) (node (node (lf 1728659) (lf 954863185621057590) (lf 8191210143922015158310) (lf 1728659)) (node (lf 12953526455) (lf 8412616103305648078876) (lf 12953526455) (lf 12953526455)) (node (lf 135254427451542) (lf 112157300310092) (lf 135254427451542) (lf 135254427451542)) (node (lf 7986864223) (lf 7969669054559328321544) (lf 7986864223) (lf 7986864223))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 7969876249829001691198) (lf 1302559)) (node (lf 13624713411) (lf 8412670155297269645356) (lf 13624713411) (lf 13624713411)) (node (lf 123160269275294) (lf 136347495825514) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 8191237149027105013768) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3506539) (lf 7231916392896497319958) (lf 1204363)) (node (lf 1035927981061849222) (lf 1117019160754192486) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 105560230330426) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 827465) (lf 1130494776672829472) (lf 827465) (lf 827465))) (node (node (lf 6346382602072256233604) (lf 136348770959384) (lf 747687702794911780) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 1117009263874179096) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 8412724209487914467392) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 138004682702958) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 105557411708935) (lf 7453277332776530870314) (lf 84022336846697872777953286)) (node (lf 4362575931) (lf 85769423896604) (lf 4362575931) (lf 4362575931)) (node (lf 103972048137830297449857048) (lf 1008922871206723668) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293443) (lf 8191075019440519381000) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 1008918476045942860) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1035922479409578028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490641) (lf 1130485978969063432) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 7674521151578461880332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 999881586957139990) (lf 13221568645)) (node (lf 58827831861283) (lf 85769020735512) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388872717) (lf 116554273030202) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 138001058660388) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1302663) (lf 85771235967004) (lf 855774093852000292) (lf 1302663)) (node (lf 1499315) (lf 7517061144) (lf 1499315) (lf 1499315)) (node (lf 1008921229322190992) (lf 9150503904843137646664) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 991349) (lf 138002265882694) (lf 991349) (lf 991349))) (node (node (lf 50029859676187) (lf 7516667915) (lf 855780690921766960) (lf 50029859676187)) (node (lf 96111964126363120197550110) (lf 7084369473998944649260) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 1117009263874359380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 747672309632122888) (lf 3293453) (lf 3293453))) (node (node (lf 87046200935750735069642768) (lf 116555346771979) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7822338331541218279556) (lf 1116992771199549494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 1130485979237498892) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 6494001588452941152268) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899020805) (lf 126452897726475) (lf 7674611231267590848538) (lf 4899020805)) (node (lf 26941055082509) (lf 1116992771199516696) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 125351842578490) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 1130522264866586662) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10805715085) (lf 94564040146955) (lf 828759099599880230) (lf 10805715085)) (node (lf 101717107957911) (lf 918820090991296540) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916741) (lf 8486529204579442917448) (lf 14295916741) (lf 14295916741)) (node (lf 140754200477912) (lf 6124949611188743929864) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 51129505521691) (lf 1035933476472012864) (lf 936853188446388286) (lf 51129505521691)) (node (lf 141300197744801) (lf 864785692495446060) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305045) (lf 1026943867457142880) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 8781442887394336833544) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453062800) (lf 7114276875) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416071) (lf 954863182601158710) (lf 5436416071) (lf 5436416071)) (node (lf 129757741858980) (lf 1130534357749841932) (lf 129757741858980) (lf 129757741858980)) (node (lf 3178833) (lf 909828289194442764) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 8191075027137100775446) (lf 548883)) (node (lf 15369281699) (lf 1035953267949748324) (lf 15369281699) (lf 15369281699)) (node (lf 114362699776136) (lf 1035927977370370102) (lf 114362699776136) (lf 114362699776136)) (node (lf 843877) (lf 1130496975293464602) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 123154362794008) (lf 855785095008075808) (lf 1155085)) (node (lf 3288719399) (lf 109958276907032) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 954868680159297600) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 1130514568956166192) (lf 7584211025) (lf 7584211025))) (node (node (lf 14161240211) (lf 100064886997046) (lf 7969876236634862157862) (lf 14161240211)) (node (lf 136352328261814) (lf 918820091930968092) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 1008918473831350348) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652382) (lf 828747002958528520) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 6375612447) (lf 1035937874518523976) (lf 936856480001867844) (lf 6375612447)) (node (lf 15235375299) (lf 1008900880974168108) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 137999447662624) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 999873890375745544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3457393) (lf 8781442895090918227990) (lf 1597587)) (node (lf 2617548809) (lf 136348502524010) (lf 2617548809) (lf 2617548809)) (node (lf 927853687049044106) (lf 1008916274136809530) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991305) (lf 138001058627616) (lf 991305) (lf 991305))) (node (node (lf 7527046286980775231620) (lf 819740903416971292) (lf 6494019616045590200356) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 7516930072) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298487312) (lf 9150593972437638709312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13651122103079349665842) (lf 1130514569895690302) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12282159251) (lf 116557561364538) (lf 1071957877793341482) (lf 12282159251)) (node (lf 4362575901) (lf 1008892085552283676) (lf 4362575901) (lf 4362575901)) (node (lf 15101272265) (lf 1117009263874228308) (lf 15101272265) (lf 15101272265)) (node (lf 3482023) (lf 828752500516749320) (lf 3482023) (lf 3482023))) (node (node (lf 14966841503) (lf 112157300195339) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1116987273641803820) (lf 117111747289283) (lf 117111747289283)) (node (lf 123709890896033) (lf 1130494775062216712) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1351813) (lf 3441021) (lf 7010483408616565243930) (lf 1351813)) (node (lf 90068884532267569981440010) (lf 864785690750451736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 116555749425210) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742821) (lf 1130514568150859812) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 1116978477548142603) (lf 7674728330355460833316) (lf 1187857)) (node (lf 12282388627) (lf 774704903854850076) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 954873079682203720) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 138004682096710) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 136348770959418) (lf 882802288686039088) (lf 50031738740763)) (node (lf 12886466718) (lf 819749697698054188) (lf 12886466718) (lf 12886466718)) (node (lf 12765561280206010400794) (lf 123152416637018) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244303) (lf 8191102041038283653128) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910173) (lf 116557561593940) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670172896167501956) (lf 864791190053584950) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 1130493675819008012) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7453232280287582666764) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4899151881) (lf 94560952975371) (lf 936849887898239002) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 7114014744) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 1117019159478976570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 101166479220778) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 8781442903887011250214) (lf 11879456905)) (node (lf 101717107859607) (lf 1116978477548388380) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 1035937872572366920) (lf 14832804037) (lf 14832804037)) (node (lf 140754200232120) (lf 7010393326728413020168) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10478020867438799962124) (lf 105560230330379) (lf 936856486981271620) (lf 10478020867438799962124)) (node (lf 141300197630113) (lf 864785693971841068) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832803997) (lf 9150621011627589025888) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 936849886690279432) (lf 3473693) (lf 3473693))) (node (node (lf 3422904355) (lf 136348502523994) (lf 3422904355) (lf 3422904355)) (node (lf 4899528713) (lf 954863184077553718) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 1130494776001740822) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7969876222341210996748) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7969732112650693017622) (lf 1138821)) (node (lf 1026915284114751620) (lf 1117018059967332363) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1116992771199991862) (lf 1663051) (lf 1663051)) (node (lf 8121016393) (lf 1130511268944838682) (lf 8121016393) (lf 8121016393))) (node (node (lf 42334217805837) (lf 125353654517784) (lf 972878685319921696) (lf 42334217805837)) (node (lf 4228243499) (lf 1026932871938015256) (lf 4228243499) (lf 4228243499)) (node (lf 1071978771065200842) (lf 954868681635692608) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7583965233) (lf 1130534360165761072) (lf 7583965233) (lf 7583965233))) (node (node (lf 1286277) (lf 1035927979182309430) (lf 999890383050162214) (lf 1286277)) (node (lf 34638576115755) (lf 9150503880653881835548) (lf 34638576115755) (lf 34638576115755)) (node (lf 48933972287513) (lf 1026932872743518284) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018081) (lf 6051252706886319079432) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112407) (lf 109960223391816) (lf 7969930296323065118788) (lf 4228112407)) (node (lf 55531042021443) (lf 1116987273641672748) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944728738600517664) (lf 138000521404464) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 8191291192222633558024) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 936849887629803542) (lf 2483101701)) (node (lf 319497) (lf 136347495825419) (lf 319497) (lf 319497)) (node (lf 113263322349706) (lf 109958679560250) (lf 113263322349706) (lf 113263322349706)) (node (lf 59930565173291) (lf 1130514567882424352) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 647199) (lf 954848888546885643) (lf 792723699068698660) (lf 647199)) (node (lf 91882494649641645491191824) (lf 123152416636952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085573321) (lf 9150611986836148224064) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 1130522266477199422) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 125353654517818) (lf 8781505956480817807402) (lf 48930482233367)) (node (lf 35738356244527) (lf 9150611967044938924060) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930389) (lf 1008922872280514644) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 7453223270889304653832) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 1117004867103031372) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840344261) (lf 918834384642457654) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345375905) (lf 1130507969201946632) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408193) (lf 693631313126834188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 73735) (lf 3359103) (lf 6272640667264605274138) (lf 73735)) (node (lf 11476942986) (lf 1026915279751708696) (lf 11476942986) (lf 11476942986)) (node (lf 114912724082829) (lf 7114276922) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1130496976098770982) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957261) (lf 94561892663303) (lf 7969930278730879074340) (lf 5435957261)) (node (lf 1515685) (lf 7084369465202851627036) (lf 1515685) (lf 1515685)) (node (lf 14295916691) (lf 109958277054536) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 1130534361910591562) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897477251082) (lf 954868683447631936) (lf 999895880608301104) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 94564040261676) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869901) (lf 125351842578522) (lf 6241869901) (lf 6241869901)) (node (lf 3162391) (lf 7010528434717234380808) (lf 3162391) (lf 3162391))) (node (node (lf 123705863938193) (lf 123151745499147) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106405347334) (lf 864791191127326774) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7453250294686092181516) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 100064886702104) (lf 8191210137324945391642) (lf 900799099506311300)) (node (lf 130304007577771) (lf 105559156588568) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465227) (lf 7527172407557188288576) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 138000118366250) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 1116987273641295883) (lf 909828290939273254) (lf 14027202705)) (node (lf 105015642742935) (lf 8412580074508629049372) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716441) (lf 1117002666804592712) (lf 16577716441) (lf 16577716441)) (node (lf 1711431637323710524) (lf 5903633718300100444168) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10478164998020239958028) (lf 1116998269764829248) (lf 118759604551750) (lf 10478164998020239958028)) (node (lf 1153027619828400288) (lf 900814490588217388) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338139) (lf 1035953266137808996) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 855758700689211400) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 1035951068658057312) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1035927976699183158) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 1130507970141470742) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 8781559983183671934988) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 7969687076654419230742) (lf 90117)) (node (lf 12013887651) (lf 123154362925152) (lf 12013887651) (lf 12013887651)) (node (lf 5973286921) (lf 1008906379203444790) (lf 5973286921) (lf 5973286921)) (node (lf 130857387704486) (lf 1130522263792844822) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 221195) (lf 109960223064088) (lf 6494001599448057430048) (lf 221195)) (node (lf 130303739076749) (lf 1116998268757737496) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989323) (lf 8486403099391829803072) (lf 6375989323) (lf 6375989323)) (node (lf 1958118) (lf 1130534359763107882) (lf 1958118) (lf 1958118))) (node (node (lf 1237139) (lf 864791188308672523) (lf 855775193363628070) (lf 1237139)) (node (lf 9076626847213796245654) (lf 7527172387765978988572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830153938) (lf 9150539935839179931724) (lf 135254830153938) (lf 135254830153938)) (node (lf 2105565) (lf 7010438362724686807048) (lf 2105565) (lf 2105565))) (node (node (lf 14832378013) (lf 954873081225707592) (lf 999913478834339920) (lf 14832378013)) (node (lf 5570617411) (lf 9150503889449974857772) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 126451354255462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 882780298453483528) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3359083) (lf 8191102048734865047574) (lf 1204359)) (node (lf 127005875298467) (lf 126453166243942) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979607107) (lf 1008911876090232890) (lf 58829979607107) (lf 58829979607107)) (node (lf 925797) (lf 1130525562596212762) (lf 925797) (lf 925797))) (node (node (lf 95118293082253) (lf 9329049624) (lf 6494001601647080685604) (lf 95118293082253)) (node (lf 1450033) (lf 1035944469373550616) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 105560230543424) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 138002669437008) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 1116992772206690358) (lf 828759099868315690) (lf 1237015)) (node (lf 11584834534455804051482) (lf 1008892084881145884) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426767385) (lf 112157703094348) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 7231844327605877866504) (lf 3227907) (lf 3227907))) (node (node (lf 12819112095) (lf 954875280517398604) (lf 999917870841004102) (lf 12819112095)) (node (lf 46734412128261) (lf 1026915280154820652) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025179345) (lf 138003608412254) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 7010438364923710062604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 7674728322658879438870) (lf 9463472261)) (node (lf 1400875) (lf 1008892084880637976) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 112157300195386) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 1130494776941264932) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1695889) (lf 1026906486276390940) (lf 855785095276511268) (lf 1695889)) (node (lf 12886352016) (lf 1117018059967332376) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322191048) (lf 1116998268758130752) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859763) (lf 1130522266879852612) (lf 1859763) (lf 1859763))) (node (node (lf 1261056276323049480) (lf 7114014731) (lf 101166881488944) (lf 1261056276323049480)) (node (lf 34638576148511) (lf 1116978477548781596) (lf 34638576148511) (lf 34638576148511)) (node (lf 51133398212635) (lf 1035944470044786772) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 828753600028393480) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293657) (lf 1026937272601968724) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 1035927976698921014) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397715736690848) (lf 1130522262853320712) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3506559) (lf 8191102050933888303130) (lf 1237127)) (node (lf 59926672416811) (lf 900819985864507416) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323589) (lf 123152819290170) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 137999849930790) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436088337) (lf 900814492802809900) (lf 7453250308979743342630) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 9150404801462079504412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262711230546) (lf 1008916274808094792) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 5682227753418909384712) (lf 2039929) (lf 2039929))) (node (node (lf 86871821664394) (lf 1008911876090232843) (lf 882809992917844030) (lf 86871821664394)) (node (lf 106115691389105) (lf 1116987273641410604) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 7517061210) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 792708305905909768) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453079196) (lf 126450683035659) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899528773) (lf 8486403093894271664182) (lf 4899528773) (lf 4899528773)) (node (lf 125909316706469) (lf 1130514566540247052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375437) (lf 855785093665898508) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 828750302432985110) (lf 548871)) (node (lf 6778363941) (lf 1117015860944044043) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013001) (lf 1026920778115612726) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584145509) (lf 1130493676758532122) (lf 7584145509) (lf 7584145509))) (node (node (lf 1269899) (lf 116557561364504) (lf 8781397864592202580000) (lf 1269899)) (node (lf 1062944631225090188) (lf 1008916274136809496) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 8265060184905422045248) (lf 7449862223) (lf 7449862223)) (node (lf 16040902862) (lf 1130507971886301232) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 8781505954281794551846) (lf 10403111059)) (node (lf 16711622839) (lf 8486403079600620503068) (lf 16711622839) (lf 16711622839)) (node (lf 135254830153878) (lf 112157702963276) (lf 135254830153878) (lf 135254830153878)) (node (lf 7986864191) (lf 6051225685288554807304) (lf 7986864191) (lf 7986864191))) (node (node (lf 2214846491) (lf 1008916277022687304) (lf 1071961172301365310) (lf 2214846491)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 137997837049864) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 909801896486158344) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3539307) (lf 792716002487304214) (lf 1335435)) (node (lf 126456052375686) (lf 7517061131) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291233317385788735498) (lf 105560632983610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098313) (lf 1130496975696117792) (lf 8121098313) (lf 8121098313))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 7453232293481722200100) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 123151745499160) (lf 4362477613) (lf 4362477613)) (node (lf 53331750363153) (lf 8486511185782886891584) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 1130511271360757822) (lf 811091) (lf 811091))) (node (node (lf 10256524826167014998022) (lf 105557411708939) (lf 855785095679164458) (lf 10256524826167014998022)) (node (lf 4094124077) (lf 1116978477548650524) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 1026937269984641108) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 6125057697579801018376) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1026932874287022156) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 1035922479812231212) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025113761) (lf 1130488177992351752) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 5903651734897633214476) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155205) (lf 3375485) (lf 8781587010278994346006) (lf 1155205)) (node (lf 90067113590792198824411146) (lf 85769423388696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827885064449117683724) (lf 1008922871206674490) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13355938164155175485482) (lf 1130507971080994852) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695879) (lf 85770967580700) (lf 7674701308757696561188) (lf 1695879)) (node (lf 1466531) (lf 136347495776280) (lf 1466531) (lf 1466531)) (node (lf 1008921229322158224) (lf 8265096218100487585864) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958565) (lf 138002668585030) (lf 958565) (lf 958565))) (node (node (lf 32437539397651) (lf 9329049658) (lf 7453340386469849055280) (lf 32437539397651)) (node (lf 106115691372703) (lf 7379517379178834346028) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625001034) (lf 1117009263874408532) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326221) (lf 7453232278088559411208) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919820304) (lf 116557561544788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412634141899923931268) (lf 7379562420672666271798) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 1130488178260787212) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 828753600296828940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677860873) (lf 136348770959367) (lf 8781415875692177211418) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 105557411708952) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 1117018059967332410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 94567328858156) (lf 7010555472807673069606) (lf 11879456909)) (node (lf 105015777091751) (lf 85767947239452) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510599237829) (lf 1026930673317609544) (lf 121510599237829) (lf 121510599237829)) (node (lf 140754200477880) (lf 6272523563778688778248) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 51129237069837) (lf 1035933474257109003) (lf 972881985465417790) (lf 51129237069837)) (node (lf 106115288670369) (lf 8265006130714777223212) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 1026943867859796064) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 855785093397463048) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 9329000538) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 8265096208204882935862) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909249589412) (lf 1130488178931875862) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211601) (lf 7231979437793722482700) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 6272631657866327261206) (lf 548899)) (node (lf 11611185285) (lf 125351439925259) (lf 11611185285) (lf 11611185285)) (node (lf 118760746287240) (lf 9150620988537844842550) (lf 118760746287240) (lf 118760746287240)) (node (lf 8121098343) (lf 1130500273828397082) (lf 8121098343) (lf 8121098343))) (node (node (lf 24740957921293) (lf 123151744958475) (lf 882806692772347936) (lf 24740957921293)) (node (lf 4228259887) (lf 109958679560216) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8265096213702441074752) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 1130517867491098672) (lf 7584210993) (lf 7584210993))) (node (node (lf 1286291) (lf 1008906381149601846) (lf 909818389160575014) (lf 1286291)) (node (lf 34638710399019) (lf 8265060165114212745244) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769429) (lf 1008918474234003532) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652350) (lf 7010456377123196321800) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2080595991) (lf 1035937872303685643) (lf 972885277557702724) (lf 2080595991)) (node (lf 1017928978064244931) (lf 1035922479141044268) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 53332689952801) (lf 137999716098084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 1071931485487415304) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3482023) (lf 855785094336987158) (lf 1597603)) (node (lf 319525) (lf 136347495776267) (lf 319525) (lf 319525)) (node (lf 927853687049044106) (lf 1026930672914726970) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084363) (lf 1130507970812559392) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 253969) (lf 85765799510027) (lf 7010528450110397169700) (lf 253969)) (node (lf 4362477585) (lf 136347495645208) (lf 4362477585) (lf 4362477585)) (node (lf 101553901350691461298454544) (lf 8486529200181396406336) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056439) (lf 936853183950094398) (lf 2056439) (lf 2056439))) (node (node (lf 12282224791) (lf 6040272907) (lf 7231979454286396899370) (lf 12282224791)) (node (lf 4094009373) (lf 1008892085954936860) (lf 4094009373) (lf 4094009373)) (node (lf 16711950553) (lf 8412724220483030745172) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 7010501413119470108680) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140627843104918) (lf 112159515033676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311491) (lf 1116987273641852972) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345441489) (lf 1130496974085505032) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309887) (lf 6493947545257412608012) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1613957) (lf 3473789) (lf 6272631660065350516762) (lf 1613957)) (node (lf 94569476931722) (lf 900814488306286616) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 1117009263874179130) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742797) (lf 1130517866685792292) (lf 7315742797) (lf 7315742797))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 936838887815823396) (lf 1140957193)) (node (lf 12416606373) (lf 8264916049926136627228) (lf 12416606373) (lf 12416606373)) (node (lf 5704933395) (lf 9150539933640156676168) (lf 5704933395) (lf 5704933395)) (node (lf 8121147447) (lf 1130517869235929162) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 900825487650652224) (lf 7969876242132420296752) (lf 50031738707987)) (node (lf 105565935550622) (lf 864785690750566444) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810525) (lf 123152819290202) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 8781397851398063046664) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954589) (lf 1117009264881107028) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027628456416746422278) (lf 8265006136212335362102) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15504007363) (lf 1130494775330652172) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 6494019602851450667020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328481304) (lf 972878684917268506) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 7516667928) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 7517061178) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 138001058709546) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940553) (lf 94567328989228) (lf 855785095410728998) (lf 14026940553)) (node (lf 135802102669479) (lf 7379562406379015110684) (lf 135802102669479) (lf 135802102669479)) (node (lf 990910679573217476) (lf 1035937872975020104) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 630578719320277000) (lf 893021) (lf 893021))) (node (node (lf 10478164998020239958042) (lf 105562445267008) (lf 972885284000301124) (lf 10478164998020239958042)) (node (lf 1153027620231119024) (lf 9150449846254446313516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832738461) (lf 123152819372128) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 972878683709308936) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 136347495645195) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852101) (lf 9150539923744552026166) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130496975025029142) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 909804095509413900) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 6494001593950499291158) (lf 1204357)) (node (lf 3691307043) (lf 1117018061242564708) (lf 3691307043) (lf 3691307043)) (node (lf 50033081294923) (lf 900825483422728250) (lf 50033081294923) (lf 50033081294923)) (node (lf 991335) (lf 137999044624410) (lf 991335) (lf 991335))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 7969849211738563002400) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 112157702848536) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 9150539929242110165056) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 104465953628222) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295474309) (lf 100064887128118) (lf 1071947978161831974) (lf 14295474309)) (node (lf 34638576115739) (lf 954848888949997596) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 9150611993433217990732) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 6125039683181291503624) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596055) (lf 109960491827272) (lf 8191327254005001420868) (lf 6375596055)) (node (lf 46734412161093) (lf 8412724198492798189612) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 138001460928574) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 8781587002582412951560) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 972878684648833046) (lf 4630585349)) (node (lf 3288637449) (lf 136348770959472) (lf 3288637449) (lf 3288637449)) (node (lf 1679437) (lf 1117002666804314170) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 1130517866417356832) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81605370723245044590002182) (lf 85767946993675) (lf 7453277329477995986980) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 123152819290136) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1035933474928508992) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 126450682773515) (lf 7969876238833885413418) (lf 48929945346057)) (node (lf 35738356244511) (lf 1035913683316555804) (lf 35738356244511) (lf 35738356244511)) (node (lf 136903762026697) (lf 9150593983432754987092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 7969732104954111623176) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 116557292978260) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377215173) (lf 954863182198292534) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 1130511267736879112) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440961) (lf 7453178237092054122508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 3383707) (lf 828753601236353050) (lf 188423)) (node (lf 1417261) (lf 94565516541976) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7516930106) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194605) (lf 1130500274633703462) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731785) (lf 94561892663307) (lf 6494019617145101828134) (lf 2214731785)) (node (lf 12349489316) (lf 7379517370382741323804) (lf 12349489316) (lf 12349489316)) (node (lf 1728707) (lf 109958679707720) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 1130525566220091472) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 105559156588551) (lf 8781560002974881234992) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 1008900880973905964) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869853) (lf 1117018059967332442) (lf 6241869853) (lf 6241869853)) (node (lf 3211543) (lf 765686708141637640) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454621) (lf 123154631229530) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 864791191529979958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693637) (lf 138001058463756) (lf 7315693637) (lf 7315693637)) (node (lf 3244363) (lf 8191120057635816423436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960357789828) (lf 9328607256) (lf 6125057710773940551712) (lf 109960357789828)) (node (lf 95119232770189) (lf 1026926274868150296) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 7822320312737077985344) (lf 5436465223) (lf 5436465223)) (node (lf 7449960527) (lf 1130514568553513002) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 936849888703545382) (lf 1204243)) (node (lf 135802505322647) (lf 8486367050803601473564) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967054487) (lf 1117002666804641864) (lf 14967054487) (lf 14967054487)) (node (lf 2105595) (lf 6051207670890045292552) (lf 2105595) (lf 2105595))) (node (node (lf 10805813403) (lf 1116998268757737483) (lf 122058139484230) (lf 10805813403)) (node (lf 1597507) (lf 900814490990870572) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 9150621013826612281444) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 1035951066443415563) (lf 15235063971) (lf 15235063971)) (node (lf 4899512329) (lf 100062672404534) (lf 4899512329) (lf 4899512329)) (node (lf 65428391780423) (lf 1130511268676403222) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178841) (lf 6051225692985136201750) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 8191048005539336503318) (lf 155653)) (node (lf 15235113123) (lf 123152819290123) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013061) (lf 1008906379606097974) (lf 119311039013061) (lf 119311039013061)) (node (lf 135255434215590) (lf 1130525562327777302) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 352267) (lf 109960491499544) (lf 828753601639006240) (lf 352267)) (node (lf 792728653582860428) (lf 918844280247222296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 900825486107148352) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 101166881873968) (lf 16040902862) (lf 16040902862))) (node (node (lf 1269907) (lf 900819990092513334) (lf 7674701309857208188966) (lf 1269907)) (node (lf 9076653869361651826838) (lf 900805693421453340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060287918230) (lf 1008918473160212556) (lf 122060287918230) (lf 122060287918230)) (node (lf 1941725) (lf 675614715594063880) (lf 1941725) (lf 1941725))) (node (node (lf 14832345229) (lf 109960223211592) (lf 1071975470918910040) (lf 14832345229)) (node (lf 5570650179) (lf 954857685043019820) (lf 5570650179) (lf 5570650179)) (node (lf 15101321423) (lf 1117019159479009382) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3391851) (lf 828755799991205910) (lf 1335431)) (node (lf 100066766635142) (lf 1117019160485757030) (lf 100066766635142) (lf 100066766635142)) (node (lf 99739700883462732043010058) (lf 1026926274868150330) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121000009) (lf 1130534358689366042) (lf 8121000009) (lf 8121000009))) (node (node (lf 112710479126669) (lf 136348502523928) (lf 828753601907441700) (lf 112710479126669)) (node (lf 4362477615) (lf 116555346771992) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 105560633196608) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 138003206307928) (lf 974947) (lf 974947))) (node (node (lf 30238247673875) (lf 1116992771199516683) (lf 7010555475006696325162) (lf 30238247673875)) (node (lf 11584834534455803985946) (lf 1026906483659063324) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691792317210304249880) (lf 1117004865827848268) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3252619) (lf 720650711867850760) (lf 3252619) (lf 3252619))) (node (node (lf 14966595743) (lf 112156226453515) (lf 8191327260602071187536) (lf 14966595743)) (node (lf 55531042021381) (lf 1026915280557473836) (lf 55531042021381) (lf 55531042021381)) (node (lf 141302345490649) (lf 138004682154094) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440955) (lf 7231799293808627335180) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122437) (lf 3539321) (lf 7969876227838769135638) (lf 1122437)) (node (lf 58827831877675) (lf 1026906483658555416) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551710789) (lf 112157702848570) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535475754) (lf 1130496975964553252) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302667) (lf 1035913683047514123) (lf 972878685588357156) (lf 1302667)) (node (lf 105564995944592) (lf 126451354222616) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 8265060189303468556360) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 9329000506) (lf 936849889374634032) (lf 1269787)) (node (lf 4228341815) (lf 1116978477548830748) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905995) (lf 9150621005030519259220) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7010510420318724866056) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293649) (lf 1035944471588290644) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182341) (lf 100062672142390) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746396616225063072) (lf 1130525561388253192) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178821) (lf 6493992581253686394892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3539327) (lf 6494019610548032061466) (lf 1368199)) (node (lf 24741897609229) (lf 100061598367768) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1117015860944044090) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 1130514568285077542) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436219409) (lf 918828891312324652) (lf 8191120071929467584550) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 864776894657544220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308438262509879364) (lf 1008916275210747976) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583256) (lf 5903588682303826657288) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286173) (lf 1026926274868150283) (lf 104465953243198) (lf 1286173)) (node (lf 106115691389089) (lf 7379562415175108132908) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241820701) (lf 136347495776346) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 7674638242969750470664) (lf 3195163) (lf 3195163))) (node (node (lf 8265006124671624773776) (lf 126453166162010) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 40136939708425) (lf 900819988549009462) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497435301) (lf 1130517865075179532) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 882806691430170636) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3539291) (lf 7010483406417541988374) (lf 548875)) (node (lf 11611185315) (lf 1117015862219309152) (lf 11611185315) (lf 11611185315)) (node (lf 118761216090308) (lf 9150611981338590085174) (lf 118761216090308) (lf 118761216090308)) (node (lf 8121016421) (lf 1130494776270176282) (lf 8121016421) (lf 8121016421))) (node (node (lf 1400971) (lf 9060433944) (lf 828759099197227040) (lf 1400971)) (node (lf 1062946280693858444) (lf 1026930672914726936) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 8412634137495366893632) (lf 14027448523) (lf 14027448523)) (node (lf 7584211053) (lf 1130511270421233712) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 100064618561590) (lf 882796791127900198) (lf 12013723795)) (node (lf 136902151184567) (lf 900805694897848348) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104726) (lf 1117004865827717196) (lf 135254830104726) (lf 135254830104726)) (node (lf 7986733119) (lf 6125012661583527231496) (lf 7986733119) (lf 7986733119))) (node (node (lf 2214846487) (lf 1026930675263766600) (lf 7969930293024530235454) (lf 2214846487)) (node (lf 15235326147) (lf 954857686519414828) (lf 15235326147) (lf 15235326147)) (node (lf 53332690051105) (lf 137998105485324) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309867) (lf 936823494653034504) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7674638250666331865110) (lf 1597579)) (node (lf 1035927981061849222) (lf 9329049706) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 1116998268757737530) (lf 113813212455107) (lf 113813212455107)) (node (lf 991345) (lf 792721503199559712) (lf 991345) (lf 991345))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 7969741127546529169444) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 125351037190168) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 1008911876761583680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 104461456949310) (lf 811059) (lf 811059))) (node (node (lf 10256632915856673923078) (lf 105562444922938) (lf 909828291207708714) (lf 10256632915856673923078)) (node (lf 4094124061) (lf 8412724189696705167388) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 116555346821204) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1035940071326973963) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 9150620983040286703660) (lf 117111478853827) (lf 117111478853827)) (node (lf 123709890961617) (lf 1130491476527284232) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211583) (lf 6051225687487578062860) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 6493974574551758274586) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1116978477548142616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 1026937269984591930) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130511269615927332) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 85769423388683) (lf 7969849213937586257956) (lf 1695903)) (node (lf 1466515) (lf 136347495825432) (lf 1466515) (lf 1466515)) (node (lf 1008921229187940496) (lf 8412670170690432434248) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958549) (lf 138003205521478) (lf 958549) (lf 958549))) (node (node (lf 50029725442067) (lf 136348502523962) (lf 7674701315354766327856) (lf 50029725442067)) (node (lf 105565935550622) (lf 819749696221659180) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287955625000986) (lf 1026943867054456922) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162383) (lf 7674593206973476683784) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919787536) (lf 116557293158484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670170696942895236) (lf 7527136373262611120182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023779) (lf 720652914045222924) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 7010510422517748121612) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 85770966892568) (lf 828759098794573850) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 6040272920) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 126450951569466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929895) (lf 1130534359494672422) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 792724798580326438) (lf 14026940557)) (node (lf 105015777091735) (lf 1008892084880883740) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836821) (lf 1026930673720262728) (lf 14832836821) (lf 14832836821)) (node (lf 1153058410315055288) (lf 6493884492663606050824) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537319477261) (lf 1035933476740448320) (lf 1071961177267748926) (lf 33537319477261)) (node (lf 141300197695665) (lf 8412580083304722071596) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101304989) (lf 9150612004428334268512) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 882806691161735176) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 7516930059) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 8412670160794827784246) (lf 5973286983) (lf 5973286983)) (node (lf 1062975421309026468) (lf 1130491477466808342) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3244369) (lf 7453340366678639755276) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 125351842578443) (lf 15369347237) (lf 15369347237)) (node (lf 118761216090248) (lf 100063075188790) (lf 118761216090248) (lf 118761216090248)) (node (lf 7584145481) (lf 138001058578458) (lf 7584145481) (lf 7584145481))) (node (node (lf 42333143965709) (lf 123154631229464) (lf 101165807747104) (lf 42333143965709)) (node (lf 7449485359) (lf 1117002666804314136) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 8412670166292385923136) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 1130522265537675312) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295474323) (lf 1008906378532012043) (lf 936839987327451174) (lf 14295474323)) (node (lf 34638710399003) (lf 8412634117704157593628) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 9150593979034708475980) (lf 53332287332377) (lf 53332287332377)) (node (lf 210014640521278) (lf 693629114103578632) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228112411) (lf 1035937874786959432) (lf 999906875724578884) (lf 4228112411)) (node (lf 1613893) (lf 94565114265644) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 137999850315814) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506477) (lf 7969903241739952013320) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3359091) (lf 882806692101259286) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 136348770959466) (lf 3288653833) (lf 3288653833)) (node (lf 113263389532298) (lf 1035937872303685690) (lf 113263389532298) (lf 113263389532298)) (node (lf 61030211084331) (lf 1130511269347491872) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 385041) (lf 864776894657298443) (lf 828759099465662500) (lf 385041)) (node (lf 7583834161) (lf 1026943867054456856) (lf 7583834161) (lf 7583834161)) (node (lf 114912858317001) (lf 1026926275271098432) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 9328869434) (lf 855777392386883626) (lf 819742003734659206)) (node (lf 1564735) (lf 9150593952646429409308) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 8486511196778003169364) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7231862342004387381256) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 112159515082828) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 864791188308705334) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 1130500272620437512) (lf 123709622460577) (lf 123709622460577)) (node (lf 3350935) (lf 828747003226963980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 6493992588950267789338) (lf 13221798021)) (node (lf 11544125578) (lf 954857684640038936) (lf 11544125578) (lf 11544125578)) (node (lf 121510062301387) (lf 123151745499194) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742765) (lf 1130525563267301412) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731789) (lf 819749693805658123) (lf 972867685371658276) (lf 2214731789)) (node (lf 1515699) (lf 774704905331245084) (lf 1515699) (lf 1515699)) (node (lf 1745107) (lf 1026930672914874440) (lf 1745107) (lf 1745107)) (node (lf 974903) (lf 1130522267282505802) (lf 974903) (lf 974903))) (node (node (lf 85231410240267290920763402) (lf 900825483422728203) (lf 936845484885590064) (lf 85231410240267290920763402)) (node (lf 12819284126) (lf 900814488306401324) (lf 12819284126) (lf 12819284126)) (node (lf 6510321755) (lf 1117015860944044122) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454623) (lf 1117009263874179083) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 8412580088802280210486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 828755799320117260) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79174032212100) (lf 100064618266648) (lf 999900282681540634) (lf 79174032212100)) (node (lf 97318390292645) (lf 136347495383064) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 136347495776314) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 1130507971483648042) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 94565516541963) (lf 882806693175001126) (lf 11879587985)) (node (lf 105015642841239) (lf 864776896402423836) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967054547) (lf 9150620998433449492552) (lf 14967054547) (lf 14967054547)) (node (lf 892989) (lf 7969624018563054534664) (lf 892989) (lf 892989))) (node (node (lf 85837127663781805736280076) (lf 105562176880704) (lf 1071964475802632260) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 8265042159511796252716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826911) (lf 1117015860944126048) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1071957875511640072) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 136348770959450) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 1008906378532306998) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 1130500273559961622) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 7674755338759085572108) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 828753600967917590) (lf 1335429)) (node (lf 3691372583) (lf 126450951569419) (lf 3691372583) (lf 3691372583)) (node (lf 50032947060803) (lf 918839882200645690) (lf 50032947060803) (lf 50032947060803)) (node (lf 843849) (lf 1130514567479771162) (lf 843849) (lf 843849))) (node (node (lf 81000833945388945089052676) (lf 126450682494987) (lf 7969876233336327274528) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1117004865827602456) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 1008911876090445888) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 138001461477438) (lf 974965) (lf 974965))) (node (node (lf 1745053) (lf 100064618741814) (lf 8781559997477323096102) (lf 1745053)) (node (lf 34638576050203) (lf 8265096193911231774748) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1035940071595622476) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248821441) (lf 6493974564656153624584) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375858207) (lf 1117002667811340360) (lf 1071967769371164742) (lf 6375858207)) (node (lf 55530505183301) (lf 1008900881645305900) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944727638820388896) (lf 16845283398) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3408183) (lf 8191327221019652587528) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7969849206241004863510) (lf 2483134469)) (node (lf 401445) (lf 774704900767711256) (lf 401445) (lf 401445)) (node (lf 44535388921925) (lf 112156226453562) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801099) (lf 1130522264463933472) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187979) (lf 85771235835932) (lf 7969786163542802956324) (lf 1187979)) (node (lf 105564995944592) (lf 1117015860944044056) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 9150620994035402981440) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 48930482233353) (lf 126453166161978) (lf 1071950177185087530) (lf 48930482233353)) (node (lf 4362592315) (lf 1035913683719208988) (lf 4362592315) (lf 4362592315)) (node (lf 136904298930377) (lf 1026937270387376212) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 8781388844198808289288) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 116557561413716) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111478853765) (lf 100061598400566) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 137997836664840) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473729) (lf 7674539165976971395084) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3408255) (lf 7010510430214329516058) (lf 319495)) (node (lf 26941055131685) (lf 1116987273641295896) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 136347495645242) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 138001058676774) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 828755801064947750) (lf 3288473609)) (node (lf 1499191) (lf 7527091322972686172188) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 1117002666804461640) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 1130534362313244752) (lf 2023655) (lf 2023655))) (node (node (lf 711654513434574986) (lf 105562176700480) (lf 7969930285327948841008) (lf 711654513434574986)) (node (lf 1441187619047702560) (lf 1026915279751823404) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321749) (lf 126450951569498) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 828759097586614280) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 125351037190155) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1130507969470382092) (lf 6778560549) (lf 6778560549)) (node (lf 3260747) (lf 828759097855049740) (lf 3260747) (lf 3260747)))) (node (node (node (lf 109960827576454) (lf 105562176487448) (lf 6493992592248802672672) (lf 109960827576454)) (node (lf 97318390243469) (lf 1035933474257109016) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 900825484630753344) (lf 6376005711) (lf 6376005711)) (node (lf 7449927759) (lf 1130517867088445482) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 100059450884107) (lf 972878685722574886) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 864776897476165660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667223) (lf 954875277229064268) (lf 16577667223) (lf 16577667223)) (node (lf 2056429) (lf 6124994647185017716744) (lf 2056429) (lf 2056429))) (node (node (lf 88521223397517) (lf 1116998270033264704) (lf 130854232637510) (lf 88521223397517)) (node (lf 4765294659) (lf 918828888023990316) (lf 4765294659) (lf 4765294659)) (node (lf 6510338127) (lf 125351842627684) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 7674701293364533772296) (lf 3277089) (lf 3277089))) (node (node (lf 11476983971) (lf 1035951068926492768) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 100063075057718) (lf 5973352521) (lf 5973352521)) (node (lf 61029808136231) (lf 137998776188950) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 828747003898052630) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 6125039690877872898070) (lf 286725)) (node (lf 1351717) (lf 123154631360608) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 9150593966940080570422) (lf 114912455598217) (lf 114912455598217)) (node (lf 135255904018598) (lf 1130534358420930582) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 614411) (lf 112159514787864) (lf 7969741125347505913888) (lf 614411)) (node (lf 1062946280693907620) (lf 954873077803057176) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989319) (lf 9150485886046581620800) (lf 6375989319) (lf 6375989319)) (node (lf 1958094) (lf 138001058758704) (lf 1958094) (lf 1958094))) (node (node (lf 1466515) (lf 918834388870463542) (lf 7969849215037097885734) (lf 1466515)) (node (lf 9076653868811560468630) (lf 8265042150715703230492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621060246) (lf 1026932871938129996) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 140754267504860) (lf 7453160220494521352200) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 990879889489084556) (lf 109960491647048) (lf 7674728344649111994430) (lf 990879889489084556)) (node (lf 6644392003) (lf 8265096202707324796972) (lf 6644392003) (lf 6644392003)) (node (lf 15101321375) (lf 1117019159479058534) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 7969876220142187741192) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3457387) (lf 7010555464011580047382) (lf 1597575)) (node (lf 126455045701766) (lf 1117019159478976523) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291179273090748661770) (lf 1035933474257109050) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991333) (lf 1130493677161185312) (lf 991333) (lf 991333))) (node (node (lf 112711552966797) (lf 136347495104523) (lf 7010510435711887654948) (lf 112711552966797)) (node (lf 7583703087) (lf 116555749425176) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 1116998268757950528) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 138003608961118) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 792726997603581994) (lf 30238650343447)) (node (lf 11584825526706189451290) (lf 1035913683048022044) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987383320) (lf 1117004865827897420) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3285391) (lf 7969714090555602108424) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 112159514902604) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 9150611975841031946284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025179297) (lf 1130480481410842632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473723) (lf 7453160222693544607756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 936831191234428950) (lf 11074084997)) (node (lf 58827831894059) (lf 1035913683047514136) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1117004865827602490) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 1130500274499485732) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1695883) (lf 85769020735499) (lf 7231979450987862016036) (lf 1695883)) (node (lf 3959873587) (lf 1117019159478976536) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 918844282663174216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1126035161941164210) (lf 1130534361507938372) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 32437673631771) (lf 7516667911) (lf 7231979457584931782704) (lf 32437673631771)) (node (lf 4228341807) (lf 819749694074175532) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 116555749605460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7231871349203642138632) (lf 3260685) (lf 3260685))) (node (node (lf 87045020344130017658339344) (lf 1035944469373550603) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167502018) (lf 100063074795574) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1859683) (lf 1130534357481406472) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 7010501415318493364236) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 94567060045835) (lf 828755800259641370) (lf 1122313)) (node (lf 59926403964941) (lf 100062672109592) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 125351439925306) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 1130517866820010022) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 8781415882289246978086) (lf 9731940489)) (node (lf 11437512784544503480342) (lf 900805692213379100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12544308438262711230532) (lf 9150593976835685220424) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 141303956054201) (lf 6051162634893771505672) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888236557) (lf 1026926277485690944) (lf 909831590682116158) (lf 18143888236557)) (node (lf 106115691323553) (lf 7822284272944942678060) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241755165) (lf 136347495825498) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 7969786148149640167432) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453079184) (lf 7114276871) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852103) (lf 9150485880549023481910) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757741859012) (lf 1130525561656688652) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539277) (lf 101164465569804) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 7674566193072293806102) (lf 286739)) (node (lf 125905692565667) (lf 1035953265466703883) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211803272) (lf 1035927976967716918) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 6913040457) (lf 765696606900404250) (lf 6913040457) (lf 6913040457))) (node (node (lf 1663115) (lf 9328869400) (lf 7010555469509138186272) (lf 1663115)) (node (lf 3288719403) (lf 1035937872303685656) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 9150503900445091135552) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946225) (lf 138000521019440) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 100061598367755) (lf 7674728331454972461094) (lf 12013756563)) (node (lf 16711688377) (lf 9150485866255372320796) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 7449862207) (lf 6272586614173472079880) (lf 7449862207) (lf 7449862207))) (node (node (lf 4228128799) (lf 1026930675532202056) (lf 8191327250706466537534) (lf 4228128799)) (node (lf 14161633475) (lf 9150539918246993887276) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 137998776573974) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 972852292208869384) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3408241) (lf 7969786155846221561878) (lf 1335443)) (node (lf 3288653861) (lf 136347495776263) (lf 3288653861) (lf 3288653861)) (node (lf 113263389532354) (lf 109957203165242) (lf 113263389532354) (lf 113263389532354)) (node (lf 925769) (lf 1130500274231050272) (lf 925769) (lf 925769))) (node (node (lf 7527046286980976582794) (lf 819740897712504843) (lf 8781397866791225835556) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 7114276888) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 1008911877164236864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 138001460543550) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 112159514787898) (lf 972878685991010346) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 8486511165991677591580) (lf 4362575917) (lf 4362575917)) (node (lf 16711885013) (lf 116555749474388) (lf 16711885013) (lf 16711885013)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 14966579351) (lf 1035940073810214988) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 94565517049900) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890961569) (lf 1130493675550572552) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244351) (lf 6125012663782550487052) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 828750302701420570) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 819749693805658136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 116555346772026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 137999715713060) (lf 7584194667) (lf 7584194667))) (node (node (lf 927828394321723526) (lf 85771236016156) (lf 882795691616272420) (lf 927828394321723526)) (node (lf 12282388643) (lf 7084324429206577840156) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 8486457146985404858440) (lf 1728595) (lf 1728595)) (node (lf 991351) (lf 138003608223814) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 136347495383051) (lf 7969849220534656024624) (lf 50031738724379)) (node (lf 12886466742) (lf 8264961094718503436332) (lf 12886466742) (lf 12886466742)) (node (lf 12765570287955624935450) (lf 1035951066443415642) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211535) (lf 7969741112153366380552) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972785569808) (lf 116555749425163) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8412670172895966150788) (lf 7822284278442500816950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 1130491476795719692) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 747674508655378444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899086345) (lf 85771235328024) (lf 909828290133966874) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 125351036928024) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 126451354222650) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211051) (lf 1130500274902138922) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805715081) (lf 1008900883859898412) (lf 7969786164642314584102) (lf 10805715081)) (node (lf 135802505339063) (lf 85769020981276) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564368581) (lf 9150611991234194735176) (lf 14564368581) (lf 14564368581)) (node (lf 136905708208312) (lf 828739306377019400) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 51129505521677) (lf 105562176831552) (lf 107764488126532) (lf 51129505521677)) (node (lf 141300197695649) (lf 864785693569187884) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832804045) (lf 1035951067114553440) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 101164197134344) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 9329049690) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 954863183674900534) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741613220) (lf 1130493676490096662) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342673) (lf 7969849200743446724620) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7010501420816051503126) (lf 1106053)) (node (lf 15369281669) (lf 125353654616164) (lf 15369281669) (lf 15369281669)) (node (lf 972891882211803272) (lf 1116992771199942710) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 925799) (lf 1130507970409906202) (lf 925799) (lf 925799))) (node (node (lf 42333143932933) (lf 125353386082328) (lf 936849888300892192) (lf 42333143932933)) (node (lf 3154468903) (lf 1008918473160097816) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 954868681233039424) (lf 16040845519) (lf 16040845519)) (node (lf 7584194641) (lf 1130525564072607792) (lf 7584194641) (lf 7584194641))) (node (node (lf 1745043) (lf 1008906381418037302) (lf 972868784883286054) (lf 1745043)) (node (lf 33539064422427) (lf 918820093407363100) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 1026932872340865100) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014103650366) (lf 7969687068957837836296) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375596059) (lf 109960491778120) (lf 7969903274725300846660) (lf 6375596059)) (node (lf 46734412128323) (lf 94565516918828) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738600517712) (lf 138000118751274) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 7969930263337716285448) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3391859) (lf 909828289865531414) (lf 872488965)) (node (lf 401447) (lf 136348502524016) (lf 401447) (lf 401447)) (node (lf 112163810721930) (lf 109958276907066) (lf 112163810721930) (lf 112163810721930)) (node (lf 59930565173323) (lf 137999447277600) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 647185) (lf 900805696441352220) (lf 7010555471708161441828) (lf 647185)) (node (lf 62126769446929) (lf 1035951066443415576) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573325) (lf 1026926275673751616) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 972881980969123902) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 123151745236999) (lf 7674701312056231444522) (lf 18143619768329)) (node (lf 35738356244535) (lf 1026906484464451612) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622493385) (lf 1008922871877861460) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 738665110377365512) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 1117004866834595916) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747322053) (lf 900819985864540214) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345441441) (lf 138001058430984) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 7010456379322219577356) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7010501423015074758682) (lf 1105927)) (node (lf 94569476931722) (lf 1008900880973791256) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323595) (lf 126450683035706) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194661) (lf 1130534359360454692) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 999889283538534436) (lf 3288473613)) (node (lf 1466533) (lf 9150359765465805717532) (lf 1466533) (lf 1466533)) (node (lf 14295916739) (lf 1035937872303833160) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 1130525565817438282) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 954868679756480523) (lf 972874282441424944) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 918828887084318764) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 1035953265466703962) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 828755799051681800) (lf 3326223) (lf 3326223))) (node (node (lf 106113677893777) (lf 1117009265149542484) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736542807803314182) (lf 8486367065097252634678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1035953273856082082) (lf 792710508083281932) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 7010528436916257636364) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 100059182202891) (lf 7453340374375221149722) (lf 900799099506311300)) (node (lf 97318390292621) (lf 900825483422728216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 136347495825466) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1130511270018580522) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027071633) (lf 94567329038380) (lf 101166210400294) (lf 14027071633)) (node (lf 100617327796375) (lf 8265006121918684200988) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352151) (lf 109958679838792) (lf 14564352151) (lf 14564352151)) (node (lf 761917) (lf 5682272789415183171592) (lf 761917) (lf 761917))) (node (node (lf 10478164998020038606860) (lf 105560632983563) (lf 114361557975110) (lf 10478164998020038606860)) (node (lf 1153027620231053472) (lf 8486403088396713525292) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690034767) (lf 1117015860944175200) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 7231979435594699227144) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 1026943869671735392) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1026920777310224438) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 138001058545686) (lf 6912794663) (lf 6912794663)) (node (lf 3490133) (lf 8191264172823892541452) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 7010510428015306260502) (lf 1597573)) (node (lf 6912663591) (lf 126453166194790) (lf 6912663591) (lf 6912663591)) (node (lf 58829979623499) (lf 954868679756480570) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098341) (lf 1130517866014703642) (lf 8121098341) (lf 8121098341))) (node (node (lf 81000834017446539126980612) (lf 9060614168) (lf 999887084515278880) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1008922871206674456) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 1026926274868363328) (lf 53331750412361) (lf 53331750412361)) (node (lf 958563) (lf 16845832262) (lf 958563) (lf 958563))) (node (node (lf 1745029) (lf 100063074762763) (lf 7969930279830390702118) (lf 1745029)) (node (lf 32439015923739) (lf 954848890426392604) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287234073) (lf 1035940071998275660) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 828750301493461000) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 1117002668079775816) (lf 972891874627551302) (lf 10805829787)) (node (lf 55531042054213) (lf 1008900882047959084) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212121) (lf 138002266234954) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424567) (lf 8781623031379431981064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 8191210135125922136086) (lf 4630618117)) (node (lf 303113) (lf 900805692213133336) (lf 303113) (lf 303113)) (node (lf 51132727140427) (lf 1008918473160097850) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 1130525562998865952) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1008892084880637963) (lf 8191147092427720228900) (lf 1187975)) (node (lf 12886352044) (lf 1035953265466703896) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556881) (lf 105560633327680) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 138001863196740) (lf 2056371) (lf 2056371))) (node (node (lf 1261056276323049494) (lf 7114014727) (lf 855785096081817648) (lf 1261056276323049494)) (node (lf 4362592311) (lf 9150620974244193681436) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454554312) (lf 1026937270790029396) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326217) (lf 6272640657369000624136) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 1008922874092453972) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1008906378532044854) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005191840) (lf 1130514566271811592) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506497) (lf 8191048000041778364428) (lf 3506497) (lf 3506497)))) (node (node (node (lf 581639) (lf 3441023) (lf 747682205236772890) (lf 581639)) (node (lf 33538393350187) (lf 100059450884120) (lf 33538393350187) (lf 33538393350187)) (node (lf 112713566560397) (lf 1026943867054456890) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 1130507971215212582) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957257) (lf 864785695783780396) (lf 7010528451209908797478) (lf 5435957257)) (node (lf 34638307581975) (lf 819740900128636956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 8412724213885960978504) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1130534362850115672) (lf 16577781943) (lf 16577781943))) (node (node (lf 86871888846986) (lf 105559156588555) (lf 8781587024572645507120) (lf 86871888846986)) (node (lf 1441187619047604256) (lf 94565114003500) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321741) (lf 126451354222682) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7010555456314998652936) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745649808) (lf 125353654517850) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 8265042165009354391606) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 1130511268005314572) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293515) (lf 7010555458514021908492) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 105557411430411) (lf 7010501426313609642016) (lf 1138699)) (node (lf 130304007577765) (lf 105560230330392) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449747535) (lf 8265042170506912530496) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 1130522265135022122) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422773267) (lf 100064886734902) (lf 999900283486847014) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 864776897878818844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005335) (lf 8265096220299510841420) (lf 14967005335) (lf 14967005335)) (node (lf 2056413) (lf 6493929528659879837704) (lf 2056413) (lf 2056413))) (node (node (lf 10537361549) (lf 918844284206678088) (lf 936859785516154954) (lf 10537361549)) (node (lf 5033730115) (lf 918828889097732140) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 1117018059967381604) (lf 6376087631) (lf 6376087631)) (node (lf 3326241) (lf 7969849198544423469064) (lf 3326241) (lf 3326241))) (node (node (lf 12013854883) (lf 123152416636939) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 1116992771199811638) (lf 48933703852041) (lf 48933703852041)) (node (lf 135255904018658) (lf 1130514567211335702) (lf 135255904018658) (lf 135255904018658)) (node (lf 3277145) (lf 7010456384819777716246) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p38263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1c70841dda5061c9c39080650df6021496581dd06f20d3c1a882dd05f203040c481b1035237dc95f925483bb4b2c94187270e424a9c0d1835106aa0b7417c81dd1bb51cae072847f0e550ae615c80ba83bb37dc0329273032603f40ee47998f3211fc6e041dd80b6035c130829b010a4b340ee80cf08ee4b120eec0c301ee077475185890d2a3a9c5cb8579173d4b3604788f30c7e3a82939d2731c294b2e94187270e423a1a95fc04500e94aee047848d019d1c86953928100ca1bfc175929124c20d5411280c5019a06240d881a9003a00cc0f581f5030e10e495d87211c5e384c6ec8e471cde3a5c74881670a8e0994568472180b64b2c95f872104ba09846e852bf80b64afc72852cb8dfe061c6ea8e451c2238ac73d8e8104d2059c2a38ad0a57706b40629281257637ca964c8390eb94b1e65f8679197549566db805b052a03747188e1524aa04dc07e8753240204a2393c72703ea019411386bb0d6617fa962c0bb0ea21c943ae812e8f330a5495c8dc10e5702ec34a82b98eaa0ae43958798a587064c0cb8e04a57b020c0428e10a573039406e8dc0a56f02240c09268a52f211c3ac47278e4e019435f92b904494a3e02d928ea4ab37dc753805b091602ea393c6fd01124ad41439283003a00bc019928724aa030406681890362068c05680a9087210ec0b28727035a4ada393c02f250e07ac00e86fd256a0a1c032808505364af402d8727257e384c74b8e9101fa122c2a3863f08524a5c0ab52c1905a1da295fc23b04ba1c8403a8dbe8e430a6c04284850c7e2e5412687890e421d3c05d80e11c12151c71f47279c8e382c7138e551ca203f40708726a4ab01941aa82eb24aa01d47248e87047636da95ec6fd256a0a1c95d835505d60be46fb52bb805e4a1c01980cd036206b421c8df51bde37ac6ff8e0504ba18fc2a38b94a56f4adc6f952b985d60b6a92ac6fb018203a492a4e4d9c9a36bc1f28e4ea56f38ac7378e111d0239ec0708295010603f4393c48b0a8e1c9a95ac1fd04b14ace2f883daa5634a843bb52af86c60bac1a752ad86ae0b741a7417d82fa057a955c2351d3148460289210a55321243b252a78dfa0a2414692a3811a4a8a952c28d254707dc12c51e38876117c22c8ed11d8e3b7402f847b06fa0f7c94f8ee1092616242c591e2a543211c3e6529f88f6017c0cb929d81761d4439287d107a54a6e3b287dd90921d3a393c1570eca1da439087270e9e1f7405d800b08494a660d1836706a14a5e3b4882d0fb94a563bb81c8a51b03f402d928ca4af1bec92b526d817649b43bb415f8116057a935d26b02ce02246f452658d7e1acc031806506064992949c0c105794a460d1836506a14a3e07e80bb251b1d44945c7250eba04aa944c2351cd94a1e0d4924aa50b040c09a5283a4fa4a0c754830906a94a0e93e8350a503023412a527f88b210d28ffc08f23fd49f635e86b3036206b4286527b808601d293cc84f104949de1768134a4eb03ac1605273811605ec0af52718812496a937c08b0216058a936c8470e9949ae0b281671bd249a602580a8a4cf121c768526581920d52931d25d1cad49860608354a4bf019492ec1f50449496e030807aa4b30c2c375483180ca07d411347318e6220c292bc0f124ab0de41a8525380924742928c6ff0d7a4932927c0ef00e949361dd84f2a497022c0b15249876e491e2b784f2840314bc37641ff83fe080436341d78ae6075a399c4e30fee1b943998842a48b15840dd8598814b029423a5243829e05ca920c6cf0e2948fe36d830b0dd948f636d871b061a1bb291dc7bf06b948e60e18a58a46f07e401a47358e6a1eda91ac7b724671cd442c922ca4630ad45d2522f83ee013410c522d8daa1c52915c7b70f37216c3cd52298fe6213c40b52278d921b92912c76f0feb21043fa48039006216c3b55223901620743d4522190b6200a90fc1db0b891cbe397879f05c9075e0eb80a5030d48762b78663078211aa90dc7190dd120662cb84cd907e210440c44c38986030c26652198bce485e38284f2a42b1b5419f82e2a427006c01883c884a702340fb8252a42301840788074a41f1c0c2b481e303c2068c1b9520d8c3631ba905d20b1f2e0fa47c7520b87fa0fb47c652098182030c2c45207818603340f0520580c203bc03b400180120014000847b07ce0f4c09592038fa64806416875e83f7031c065803483f307e40fd86c6a3ff124c21c51fd8db21ba28fdc497019d47e62b584708de31c6c37851f78dae1bba8fac0ef23e7018403a51f1820604820f4c56b08e9078e0f480c103c547be29e86f0a3db199c38351eb8b5647a624784caa3cf03d48f2c36b0585478e1e991e1895a477e3e691dd908e1fa2285c50b0d6e14128edc5b90b621c1a8ecc5a90b421c1a8ebcdbf0a8e3712218c08f071210c28eac1a50b56474e2478588a3a30184079840700ed10c6229848d0861473e26d84dd0d8a472c16d51cd8df20d6c426884f0f71472e10b82110069472636985210dc93e8e7d181391fdd471e2b98706a38b156420f86532387152c37c88032383216c42551bf8ca6107c32351bd84da46ee37c87931066214a8dcc667236f15ac38351b58aaa15328d9c4b90982033a8d8c83b235f216c42c51ad8d921b4c37244d989ae136401a51ab858e0cdc8d4c3290641469e25284a91a29) (ReplayFast.packedGroup 6 0x1bfc37d8061008a01d498a80f3030e4d3470f8e250d2a2b245a081b9197e0de49978376a7334e646d593a780c24e7e022924ea7334dac709823b273d4dae9b5937b80c24dea9b5cdab27324dac9cc87a10d7e1acc9d3830906014e9e9cc87a10d7e1acc9d7830905fd4e663d0939927524ebc35f86b3274d4ebe3d082f11c294ea69cc93a91bd604dc70493ad81ea0b0a9d5c7ef274b1ed43a55399a73201643d082dd253238241a893a501b606240d68deb026e01cc39b88470eb204b29ccc7a100e24ea470a82eb27314ea69ca8e16a74f0bfc9ccce0d04624e623a4c78d10261d229d2c0370072372c9d1ce0b274303ac162539fa732385297bc08901d609f497b539d847238329cdd3870f750b1613e82c4a72b29c419e8a7e8e531e3400a88130e5138f637c883d109e21323d0c7a124de041492581ab26ad388641687529c07380c6f6813d1b51380e09d81391b59299e7018e3d026e370a3d0ce210f422f649b883350df64e546f58a67273636ac030804500ea03c40778376a73704dc70a8e0906d6384c11d939985b2382a533c34514cd4e5e06080c9257d4e563d08063020604d406681af1c464e4e38786871c4938863d08c59128238849c98deb020604d40d081af1c461c3c2bc8e2518c21bfc37d935d0b814e4e9378e210f42041492580cd0356381438793778d0e381a710c7a1178a1b544a28c5917b24dc419a86fb14e24ddc1ba830f18ea1ccc627811d022e2bbc0b08e09027206ec710852b18c11cce36484d10a36155c3995377928a4ddc9c1c19f271913362668598a6ef1e840918bd926e21acc35e8e1506d64ddc9bed3550a191e863d0937ca6230d8c1a747a18f4225044a282d927060d3c9888a708f434df416c87a092e71c9472d47a18f421afc16d897327064d141b193919c1608f470953839c2e392c045810502c2492c08c80c9018201d411f8db892e70c44187834f12e625bc53f93831c2d4e3e42e8805909e2012988d3831c2e0d9493093111c1204dc95f8daaa70704149a2816124964e0c0bd8119018238cc03a81371b714df69be8e9ca7170ad41ad47a1a7160d5c1a78329058e0c8c3d288410f3e3a743d09215045e0b6472553898aea1acc35e8aaf0af24e2455c538b86ae0d3c74e8e1701164e0c091831127163aec0d5938d820a058a9c5cbfb0d661af42ba857918064e262998506a70f210441f53858eaa02ea9c1ce1724de37e2988d31127034d146f5537fa4de38523f9c84f0fe54df69a28e14a6f703c495f537988723ac29b4c2591ce92f661ab8bd926d14dde7128e130e1e388c8ea8e1f26eb1a54639537396be0cf45b7537197b230a29b7ce2526db1c3c711536b86c638525ecc345067a2f623d0c32926be1cd61ad87350f414da619f8bc4a6cf076c1bb5365a6123ac29b1d2b706f149be0d3926ea6c3022c082817f02c14d7e163834506454ade07492b6a6bb124434353339c2218fc70e527d854649f40ee9333046e397292bc0c101de495a93ed33324fa397411782351c9236dc9adc0472685475e8eb8daaa4fb49f41aa82f926b34d549abc6bd0d6614329aac4970d0d4d4e24880cea6a30a3c1488e58a69f125c2c4525580b63a0492a819b025d4d360229342a6974cf41aa5349890e398a9a3c23b1c854d160829286a4d303040629268a687018403a934181861a1a93bc063035a49da99fc4770d0d4cce99b9333267b03343435333a6660d52981d3031bd6062c6f6533b831238ac0c5818d1c2249bc6f9533980ba1d4c3c280bb0cfa088299bc2a3265d4cd6126932381761f743c44787908e1e1a980d32326023752999c30906a14cc6244847f08ee4c24972532f846e1c92996c435261210ec995c03701394ca60f785fd04414c9e07e92c4a64b08bc11a8daea64709a41308e44a64308bc713531f8ef61cee41c873aa50b018c94247258e4a4c760319311835a0bb4942472583ba4c649888df10e4a06349488e28a63301fc04180851c1a39640d492caa623034406e8db100c24c42392c1dd1be24c2c02d928326260a5405d87510e4a1d743e893191c520d941a7931b85ba4b1298cc05b26264c6409b81391b6239a4030804500f610247318e6106fa17cc1ed5319a6164c5e02d812aa62b039c03a53138912398a962c05b25894c4606e80d71b6249ec6e9530b81f603f4985530f81ca02ea986c85b0f414c2e9438e0ca613023c21a8de108b23b2a983c5f31b054c1607080dd1b594c0e0c681931c114c0612e8dd0a40b011490252ff8d7e1acc0d1929106060d5297ece650bfa3b223a1c8490e854bee70685fd1c35470607080e51c52475473348358d621be48e08834a5f3216438a52418d92490442cc6f92382216297bc04d01514bd64248788a5e7076c1bc52f18316059c05d809d25df1d344238740a5db022402180a8a5d719bc63652e99abe31bc0a78b3ca5cf018c0228076a4ff123493f52e5890a1224764472d8faa02ec3968756a5c71c94970c75101754b7e05d83d50ea24b7641c87d0a5b7017402f8e62a5b307ac12c52d79d1e4b562fe92cea4ff022493f52d38302077a968c6fb0d7e1acc1818379069d4b3e1c083daa59b17f41ea52cba49600bc12c52a789123a3a393c63f0702151c2154721958a19e456441dd8e4e4a9c94092830e42077473952738eba04a292ac0fb01fa)) (q (ReplayFast.packedGroup 6 0x1a1c71292fb0c122fee3378c108ce3062409b80db053a08c40da80cd00b21bec04180fd025229c43af875d105a20e4a0587530f5e0ddc05d83490d0e0c740a7940517f619c45fe53d79c9a500c1528137031201647068e5f01fa04a49eb8a710eba374c0b288390f5e49a4a038e5905324f1e18e83489c9b500c15280db00b239347068e5f27ae374ca07816524d2501c9e38e5d0dfa0b641435407a79209eca03540fa7ae374ca018e0d026e0624062805925160c7472c8259279207dca03d3471cb54f5ea018e0d01060a9409b80db0312031402c8167038e4a2c3be831d105a39643a3825504b600dc04d53c78106062406693c925ee39647218299063a07b4934825b04961a1c3c48e6d10924c4c9e0528b81fa020c3b381549c9b500c09b80db0312016416f8e1701fa39340b2928b038d393616f812327ad0a960918357054a0b741a78e4d05be4f1c9ebd32b27ae00dc01c8ddd1c964bdc11a93daa7af500c70b80fd026e036c0c4805900e61cdc423875902554da606281eb03de4da2995c3dd27ae3ad49958eab07ca3aba9ebc3eb1d5d4caea018e1701fa020c09b80db03120334060805902561d6442387410eee4f5c0e4858b098a10ec232932b1bb94f5e06080c502ce377402593cd88ca02aa9e3d40305ba0d3c16f8e1701fa04dc06d818900b205949e381c925174a2c3bd53c78dfe06d4a01818705ba0d3c16f8e1701fa04dc0c480cd018201642c5812b0eb2211c39b93c707ba3abc1f283eb1d563ad423284c4a78f1bfc0da9403030e059416e834f05be385c09181b30aea04dc06d805900e600e411a93d727b51d9e94587669c9b0d5c15282dd069e0cfc72f42a586ae04dc06d94030312030402c8e4d2816383404181290eb21d7c423882d0e821d4c9e380bb054a390c01c823b1cb6397415e93cd04b6501c6e942a5a8063834041835701b603041528e5b25ee0af46e9825b281b00dca03540ba806030411a940b0586384aa05c189046a04dc06d8059010604a43af882d0ea61e149f2823127b150262f8868aa80f059c04d54059d06380c72b53d9831203349c981ef052e02ec11092a70be24e8e3458e989c9b0d5c0da94030dfe061ca0293a301061bfc0da9403030e016409b8189274604a411882350eba20e43b380fd02ca39340ab81550a8e4f5c9c98e97048606c49dd53d7a7924e8472a8e4503624f6472553a3a80608d411893a29c9b04dc0c480591c9a20b43af812c9c9b1bfc0da9403030e059409b80db0246062402c873d280e08d411893a31c9a03f49eb53a3a746384aa03c7530dfe06d4a01818701b6062406680c500b200eca03843524fe117c0538ebf1d82095423d8e77052e02eaa03c0391ca208d4a034e4d8dfe500c0c3805900ce01cc11a82311c9a3944a03d3a11d21393606680c5086a117c72680a72742095416c92d12775501637f81b52806061c0b2813701b6048c0c480cd018a0164706808301fa04a43ac875f0eba211c41688390e6e1d4c3b3815502ae5014732843524fe117c7318e671cc20fac01d8072a80b020c0c486bf0d66151c73581b1060e397c5ec8339084202eaa01c1ab24de4d5aa00c299051e3a2a9ffc05900760fec03953fd85423a0a959d3b927f63912116c0cd0192031475884391d5e00cc1bd92b304594fee064925ca4c70b740649262a7f308fc72753f787ca0f529fac5f1044d4fce2c984b2a7e30d5c16153ef8916499a9f6c33d17794fae3878e82a7d338ac7018e26a7cf030406d80d31c4e373c13e82c0a7cb030416153e3868a24aa9f0c35704b60af29efc4871bf94f7624180baa7b73a2c16f8df4858b034406d80d31c12372c1b582c4a7b303f40c98085063a0b7c9ebc15502524b243b3481397b230a23eec01501761f7438f47558eaa092c3c6c8130f194e4e72392a31cdd1ece0f787b306920c749c947b38f5e1ecc41c88130f061d5411080bb0be2122c3449266a7a74f4c7124e0383ee380a9eac4391ca14f4e18e8e82a7a310e474847c990721f229e7c7b50fa94f3607593c91cb20a6472f93cb86c60b0a9e4c08904ee09529e3c47726264f163438e6ca5df4bbc05d53c390924f063a780baa5370c7405d929b02a94efe05d84b323ba1d329dec18902be4c0a9ddce6f063a3a2a9dcc08d25694ede9cd8360a76b03ac15e53b382ca059c97b8dda9c07023413a825694cf380c53353b1863a05529d7c73b0e8904a607e8128a7530c741255399810a092a710ce2101754e5615e80c1107d1a8e3518ac92707022c9c15389865e0aac1b0538186520cf41ad46e58dfa096414546a38f421a8c18486e4a6d721743d1c84f0f4529c602c80db031a071c09492c90ef520fe082924a8dcb2b2493787a10d7e1acc9a283008d472b2493787a10d7e1acc351830103520d42351cac90f424dac9ca8a7114fe0ca4351824106b51a8e5578a71159249bc37f86fb0f721eec3e0884f10821f0c3d1883f10ca0c8c35186a90e2a15d49c4857915962ae4372850f0b7d4dae937808b0d7e1acc37e8b41273204dc9c0936b1be94e66937808b0d7e1acc37e8e2f268a4dae9b08105060e058c06092b5057a4cbe16c828a968308ec5a082d91c4d2d0609b82d91bdd2b263d086fb26d6384c9cc8e09159236ac11a8e151c1a0bac1788e1706ee37ac09b939495934e64704936b1c26) (q (ReplayFast.packedGroup 6 0x4ee495e818900b24cb605d823b0ea2392c996883927f637e43ae82dd272704dc09452e5a5ca3b442408ed8a6ef3aec0d78df8a6d31d3405d5349a4fe3ac299cc359063a2d4a996ce4b1d3a0bc49fd4d8fa8020a4c73a4069819a1a1c0344ad9863a3152036c4871d5d01a603681ad00d21c96392829f0542397a392ce6d053a3af2034cad900da06840d68725018a01a47368e411d7a3b846c78e8304b207dc1188e569b1f500c71280830312016493380bb0e9e21243c48765019a0304062831d03de092c12d926b02aa056400880050a8e3b6421a84391da210ec1c492f11d8e37a41f2927f253e3b72034cad900da06b4392940300d239ac75d8e231b1e3a0418e932d09123b3a996cd8f1d0207bca018e230106062406680c500b202ec3a78751109220e43c487d104a218fc76b84391d9e0dec1c485fd25f74fdc7624d8f818a0964338c1f704623952034c06d035a363c0348671046a4b46118939280d3363ca018069259b383411a8e129b1f122c56c94030312033406280591b1e1a8c70692cd257a4ccc05d84390ea24bec70d837b071220e470c87d127ed4b36a018e499c0608c47054d8f80da06840d68d8f0e1e38ca6c7c48b15b2062402c8083017601a43a688470e8201b40d6870f0106031473a82552792096ca068ddc82d31c3c73a406989162b640c48059010602ec3a888390fa21d3c42487d90f121d943a688470e8201b40d081ad019a03140b48435087210ec1bd8d8f0712126c93f8e49259a01a46f0816726594b360418e611ba600ec0b3809c80d3020c02c85fd07aa01a41f292f11bbd392602c8e291c6e38d42fe93f69b1f0314066806d035a0684245818900b2020c05d874f10921d943c487d902d210e41bd875110721f446c78e291c7638dc1f592cc9b1f01b40d080c5019a06b4245818900b2020c05d874f10921d943c487d902d210d421d874d108e1fa43878eb51d5e164c1f584ac82d3020c2458189054a1c3c72f93691b363ac42a3863f18b20934214842b062e0c7c3848168854b0a947194ad980da06840d687252806036c06e80d301be38247198e3f1c8238bc6e78e3b279249fc71582a59c720c7431f854718b101b603680c51be20a946f9825903ee08c46f742a580da03349bb806d1be20a5c3928e0527be0a94a018deb0106363c0c4805915b237fc2a3863f18b21c243878317063e37e497f8ded01b602ec3a788490eca1e243ec824d085210ac0b4c66100220e141c3883502d2055a56cd4031bd6020c0c480cd018a016421a84391bfa10ec018801f06f60e242fe8dfb00760f941ea87cd0fa2211c41c87c50ea20e9c05d84df01b6034c6f68dc903020482392c06d28061afc35981b1035e0c1c6fc8deb1be208d41188df51bde380c6f9831d267a381c392821f0cf22f12392c06d035e37c411a8df5267a500c6f581b11bf208c46f78e031be60c7439288378d761acc3048c6c8e4b06bc0368df1046a37d499e8e07280637ac0d88df9046237bc7018df3063a1c943378c6e8e4b1aec3598608854b03140f581ef04b237ca036c6bf0d66048c152872525a220dc19a830700d91ece2448e36858b096c12a406d85be0a74a018189019a016411a823100da38249858e151c26382c1b58e03058a240c3d98e1080db08c411a82df053a06240668059010601b471793e727d207bc18e83490f5e1ec441c882d0f064ce411094091c8101b6118823505be0a740d2806d26923a9c1b58e9680db01b418e93931c920dac3ac814f0af22b640e98bd29c9339cc7018e4880db01b45de48378e4a0a949d98e33046a3a74745836b106d4f1631f8e74a767048c152872525fe030411a8e31279638ba988c1a5036238ca41bc0c105863a2a358c84f106e1ac2968c3570e4a0a9496893112693030411a82c31d2d4cae0f7831d2633096c1255311834a030411a82c31c5d4c2e71181a51c114b46091928d8d661af42ba850c80db03f404185750246062435986bd0afe15e49628bbf0a0e14c452f806d176d1e1619f93ec8e4b033439293c48eb32f441a28c208e4b0a9471481a51cd6048c97f86718e1e397a152c2a50ce21d64392878505ba4c4472e47858e4a0a943388759036239ac9a4930b2632500c706813701b606240668059025229c43af8167105a374c3a993c90176396414d93c48e4b19c41528759036a048c0668e5b25a21a1c39247598362036ca018189019a031402c87590f0a4a343bd877d107220b4391875d0ea64cac11a821d0436384c74b808301fa02ec00a848306f64f42995c13703120164002812aa51b1e143ac813701b606240e6928d0ebe20b43a981b101b6500c0c48059046a08747098e970106164c05d8e93254e4d7474c528d831204dc3c2940300b208d470980fd0255393612d92688f0b1d6416e81b126223a9c3c282311c911e16a018e15010604dc06d8189019a031402c8e03276639cc0e3928d052e1df405d882d08fa120c2438747265a3a823acd403046a1d647098e1506c6502a3acc189046a04dc06d8059010603f40948a710ebe05940b3882d28161d4c3c2823127b20d8c6ed92f71c9119c6152813701b6500c0c480591c9a4f5c11a86711c2e3a2c07e812914e21d640b28167108e4cac6ee873700e64bdc01c8e4a8ce34f5c72681230d7e1acc18382a52806033435d86710d46) (ReplayFast.packedGroup 6 0x2ac6f185471bcd377e03493b9267a498c72a806d28064af40c480c10192014c0258dd52746377a651c06927724cf493183351caa01b4a0192bd0312033406080c9018a39047158e3f27460a9471a838908710d2603493b924c6062406080c903ea0d22104d40300d24ee495e8e550312016499e926301761d4441c875d0e9a211c3bb8ca3265a4f347418e7b1d5238ac939820924cf499c65f420987021d3c42487d90e3e1d3442387c51caa01b4a01806927724af406080c500b2059497b8e45009600e494580ab1cee10ec1f28425075205341048014a79b4cf4651932d280601a49dc92bd1caa062402c926301761d3c4248789063a4f44125825b27994f4699e8ca3265a0c74a01806927724af472a818900b2498c05d8753105a1ec403680c1019207ac9dc92630693089416e93f106914f3603693cb81820b029dfd40300d24ee495e8e550312016499e926301761d4c41687b10ea220e43e8806d018203241ea85f1276708ac15e82dd06ae0d229d1c05901761d4c41687b10ea220e43e8874f10921e241f2837d07aa17c4113822b03d60b7412593e106914de60f981f10cc220d2996c0692772500c97dc6a325e34ccc71252b38c7e10aa945c0c1018a4f32933d40300d24ee4708818900b2499a939c069277238aca018e11031201646ea81670e1e3a04933c1af1be604dc094928b066e071a931c29927f9328e72a933d280601a49dc92bd0312033406480c500b2106421a843908a649fc21d8ca31d0639dc1508deb0175328e1bd801f006200cc72a933d280601a49dc92bd0312032402c82990176328c6f5870f1d8d37ae3a888390fa20dec019805907ca4fd41ea4ca3a80601a49dc92bd1caa062402c829901761d4441c87d1019237ac0d293f5194537aea01806927724af472a818900b20a6405d874d108e1f1437f81871bd638d401d83e5074e137c0904deb85323954a01806927724af402c8deb035e388c76292671bcd37ae14c8e55280601a49dc92bd00b2498c6fd8dc91bd6499e01d92f0a4c7500c03493b9257a39540c48059053202ec3a888390eba1d344238737019204dc9318e1900760f94039526382520b741124e55a67a01a49dc940303120164244848708f64b947128e8325063b8476e927f1d7a06940d78de9063a390470381671beb04dc9454b41887239ea573c593277d1ece9578ea68f5f4abc6fb43858e761fb2036c06928060624066805900da384c1c28e8b034606b40d881dd1c5e37d474b868b026e03f42f88e8f07e2121c095920307b10e1603680cd070a4a9c3438e988e13059c573438580da0e147474423866620d21c3c299063a0044009815b084609421c2d40300d24ee495e806d1cde0a640c4805901761d4441c87d1019a03141f8838507aa0dec1c093d0870b03342f885f327450c7e21c80330449098e3878e9680db0334343806c845b1cb41ec406d8f5e500c03493b9257a062402c81dd1b1e01b49888e331c2e366c75e8e751d7606843d98df9017603f43a7822d109218fc2a387650f121f640ad8157085210ac18f83170ace1c240098387070a098c126406d80da01a49dc81dd1b1e1ebca0192bd0312016437d8b410f6602ec72a87511c1238ac1bb8839063a30a43e8863f256539560d287af00d207749dc8d8f00da2d04a0192bd0312016405d8753105a1ec4387930b1d020c741a482dd27f608ec72a4b41a80601a49dc92bd0312016472093d3034a3b8493380bb0ea620b43d883490476498a036c069277207746c787af28064af40c480cd018a01640368b411c4a39049e981a1034a381c77080fd24ce02ec3a78751109220e43b287d102b6151c76c84391da20dec1c483d307ca3b1a5a0c059280601a43d781dd2772363c03692bd03122d04939863f0f6602ec3a888390fa24ace3d980cd018a016438786791946069471c84391c6e0dec1c483d507ca38d2651c0cd018a016476b84391d9e0dec1c492fa8f671ecc2458ca296834af45648b4124e738ac754c1a5197f1c3c7404b4183120c743878b410f1221243a780bb0f66328e24481a51d9d2d06155824e80db4ee495e8189262238cc70b8d9b1d7a39d475d81a100da37e405d80fd0e9e21243b287890fb208b431f854708560e140ab84290026056c1c383310ace1c24126831f04c7098c41a422d831201b405d875110721f4498d822c95ab01a49dc8e7528064af406680c500b200e40f68015049a0dec31f93788f5f2b5415a8069019a1a1c0ee86fb036a0ddc56a82af2772363ca0186fd197e2d047128e8326720a1c0fa80692772500c9e98e250312032402c82251d520b7417883491c0e1ebc09b80fd107249ca5a0c069019a0324062823b168208949599371006607d431f93d49683500c03493b9257a062402c867501761d4c41687b10e9a211c3bb81b505ba0d243378ac919460c740a78e73038e0bc45a04cbfa80601a49dc92bd0312016470b8ebd0cea4cb256ac6fb036a01a4066868703ba0ddc9dc940315aa0aac6528c2b197e09147418e111cea1c3c0a9814f068a3a040d78df326cb04dc5384ad580d24ee4066868703ba363c37d81b506ee500c0c480590dfe1bf49d9835926ca385c0488167030e0a2456a53b3a57a0ae46158cbf0cf64f4c75e5365819a0d6475e93b308fe12142449364a7670d64a018e1700d2)))) (q (q (ReplayFast.packedGroup 6 0x54c9888b411c0a01a498c8ebb06aa0d4416e835726ca38fc9488ea6a6934bbc04d5273804e033a5a0d2ad1682151c9888153029e01a46518eb106aa0d4416e835726ca38e49488ea09683151c18e9273004a008401380cb04b22d02988d31126323aec996d31d1d4d4c6618e8e81011a19c695a82590ce239aa988c06324e6151c94592ad892a1a1a945ceb1263a3a82939c547063a49cc73c808d256a09640fb928b253f023412c8033092a10e2945c06d1cc949ce18e935d1d53151c03486ff0dfa38d40478495086a10e4019837b071211d40488ea924e6096405a52738106037c1f5929e9d530a4c067825901d639ba71ace7b1c4f023495a82591cca07dc036c2311ca101a6066940300da034c06f80691b96387c93f86872659377e3438ed080d33aa403447299bce49fc76d42a59bd249fc76e42099d763ad46ee8547269102d67408dd51cfa151c93f8e7a80d301b406e80db00d238bc05a92af1c6102d603680db01a6373c06f8e3b24fe38e403493b91c564cf4720863f1c6602d418e837f18b238d420e8465188502d603680db01a6373c06f8e3b24fe38e403493b91c564cf4720863f016a500c95e80c90d7e1acc71982a5063a38fc0d78ded01fa08246ef8e268413016401c81ed0e520942036d403041201b470d526b863a056a933ced11c6e4b9423f8167261139569578e729c9b4ee47394e4b9c823af4935831d04b6056c007824a9c8b391473a47278eae02ea036c20900da068c0d287269bf71c3c76b4df58ab60c7431f85470a920e1c1278251084e368c385833326f1328e70285471bfd1d9e76881b38e1e3b3a036c1b300da06bc0d88209280601a49dc92bd0312016471b8dfd194603f409b8766994737f473c8eaf01fa4ec256ac8390e451ebe93192ac80db0594104806d1c6e059c6f092f727f106ce3d7806d00d2500c0d992af04123a7a3d7c209035a1c9e99e8ecf1d5e1c3c7684209a80601a49dc92bd0312016499e8e55041238947088ca3053602ea104c209267a01a49dc8dfb0f5e2b5462c8727036239d475e92730c7e3ac2393cdfb0f5e2b5462c8727267a500c0d992831bd719bc62d4ad59bf61ebc39382090312016456a8deb03624c446fa8df89bd737ec3938e55267a500c03493b9257a062402c81b3250637ac05d829b251603f46f94deb95aa37ec6f54ad59bf61c9c72a933d029a2b540d8928b1c9537ee3938e4c8f5f499c39382091caa4cf4a01806927724af40c480591bf61ebc05d931926ad1ebe393820900da500c03493b9257a06243a788490eca055c07e87af1bf137ee93387270412395499e940300d24ee495e818900b2054c6fd80bb25164c660d892ad9cea0a6c75e528b80d24ee4a018189019a031402c81b325060a6c7158df31d02151c0958e7b0ebe10e4416837b07121f4c1e983e51ced37ee10481890ea220e43ae8deb0aea06c4988812b26ed37ae3a888390eba1d3442387770e4e01b40349403031201640d992af1c6237ac09b81c7255a04a26f5c7271caa01a406680c9018a38142a38dff087237ac1c48dfa8e4f082472a933d280601a49dc92bd0312016409181ad26ee39d475e829b01761d3c42487d924e61c9c7585273a80601a49dc92bd1caa062402c8209267a3af473a829b0176033406480c524d310e46f583891d55499e35986bd0296499c0d081a50a19499e56a81b115aa06b49ab4e4b95aa06b40368069255e3954a0193b9257a062402c80bb0ea220e43ae8e31025637da56ac1650412395499e806d280601a49dc92bd0312016473a8ebd1c660a6c0b380bb1bba1d3c97b92691092392c12d871f0f122b52104c069267a500c9dc92bd1caa062402c92630176328c1048ea9834239360d293569c8b32fc7414ddfa4ba0b641804ca39caa4cf40349403019a0324062932d087237ac1c48e188413500c03493b9257a39540c48059267a498c05d875110721d743a688470eee08246518e8324ce38aa651c209280601a49dc92bd1caa062402c933d24c602ec3a788490f121d9403680c1063a0554007824b04b60b021a4c4ef0a7d0c7e21d843484130c7c0b28209280601a49dc92bd1caa062402c933d24c602ec3a9882d0f621d3c42487890eca01b406080c51c8a0c741a4815b194600440078ddf0496096c05493bf07d63792722c1650412500c03493b9257a39540c48059267a498c05d874d108e1fa439b806d0182031473e8e2b07d6059c6ea92f7009602ac722843b007212b40dd8072863f0594a01806927724af472a818900b24cf493180bb0ea620b43d8874f10921e24036814f0692328c18f8007007239146e88e4d04950c7e03493b928064af499e92631caa062402c80bb0e9e21243c4814f00da1d4441c8753105a1ec41a48ca3029a05943ae831f035e500c03493b9257a0624939812b1b9e38ac7548e26a4e737cc6e48def1d5349a40f693188257016409b812a9947059c7158e2703da0994125431f80da4cf472a940300d24ee495e818900b2498c05d8753105a1ec4104814f069205340b2874f10921e2438f8335019a032406286ff0dfa1af40d98ca302ce040c6ef831f1d5247c427983b1087200d423881eb24d2005412d8381049639ea18fc20900d2033406480c50dfe1afc37e81031bbe048416d84ef1d520bc418f846a9d53033406080c5086a) (ReplayFast.packedGroup 6 0x11e49ae8eca9d8b120423d8e7fa6ba3b4a730c293053a396a3afce7d0b4639fa338c0fd083b0b7c96240b58ebe02d420e86710e523aec3d9ce610f651ca63948083032a0c74762472981a6037c3944ec59d8a090474b540b8d2a19e46394ec59d8a3b8476784890536016405d874d108e1d4441c87d1281601943a788490f121fa403492731db6503c99685f1044e07ac33c8250a81f0a6c047837b002610dc128843b0cde12baa05cee11d9e122402c8e6b0bfa0f62338c0b5083a19c47404ec59d9e0f941f58ec508623b6a338c08f0ce1107605a841d01b6037471f940b1d2d50362f98c6ca817479c75354098ce631ca9fbce6b1dc21aec3598ecf27c31824971c5fd18d910763af80b51dae107475d92e30f6739ac3d981dca5c702d4730ce611beb01a49f08350883b1d7c05a8ee1090a020c02c8195054202ec3a788490eca1e243ec841d27723a0431f831d1bea09440078154883b1d7c05a8ee1090a020c0ca8059054202ec3a788490f1239ac20e8e810c7e0c740f78250883b02d4735875f1dc21214041819500b20a8405d841d1cc308d474b4e278c7a20d220ec08d0e9e212438f874d108e1d0405a808300b24f2412a82591bce096c0f5803704134fd404d841d029b053400a40b58ebe01a471380b51cc24fdc97180db01a6037c10493ed03b94b8e05a875f1c4e39849fb8ebd0536023c9f781970106016405d874d0ea2211c41c87410fd21f44a0481dd1d163abc9718eb5281a0822a04c75f27de020c0cb80b51c4e39849fb8ebd0536016405d875110721f443a688470fd201a493994091d6a4abc75153f7832e020c9fb829928161c3c9f7829900b202ec3a888390fa21d3442387e90e823b4474c92e3011e0a9476e940d84c2123418f93f4a8171c3c034927327de016405d875110721f443a688470fd23b449718edca807030c16153f781a6037c38782a4a5d30f941e94e619c4e01a49748e6101b6037406980df04124fdc9f6d273253238ea730c0b50ebe4ba475e829b1c4e4fbc0cb808300b202ec3a68751108e20e43f494031cc24a2a4b9c9731cb939863c187d1011e01a42bc92e327da10c424684350872009c1bd80cf1cc212fc33c86731ae5500e3af93ef0106065c05a92e91d7a0a6c02c80bb0ea220e43c187d10e9a211c3f48e2700d249cca01940980d24b8ca03ceaf06a20d8c74f5403a7da3b2a9fec0691677397c59d8350a7f30b741aa5273811e49ca9f6c29b00d201647338eb503de17f41aa82dd04414ba63af8e27016a065c041870f25d14fa61c480eb08e94ba697480d301be0a92974c29927de016405d874d0ea2211c41c87e90fa24fac768808f27de01a49718edd24e7123407c927308714b8e02c83eb011e15e41e984ad06f610ec21b40b580d21acc35e93e9016a4ee473a925586aa0be428644b19cbe08d474540b5a4aa1d7c9f48ebd1c4e01a405a84b10e4a0a5414f83511cb62cee1b18e5c8963023c12c8033086e10ec21c848d03ee095412d86b30d7618249f781970106016405d874d108e1d043f493f527da029c2bc8b3b25d212c473385fd1d952cee337867325d6053c59d4ebda5063af292ad3e91c4e1d7c9f78197010601647418e591cea0a7c05a92e30eba01a41aa82dd24aa37cc98e8e72a7ef3a3493f8e92a7d74aac73653e99c4e1d7c05a93e927724faa05ac08f00d2034406e80d301be02d412c8025019e123474993c91bc94fa63af83350e4a389c9f781970106016405d874d108e1d0438793e8a7eb00dc04f53ed9ba608c46e853e9811e020c0348e8304aa096412d803303ee10dc72b843b23c600e404f8de89c4f1d7c2a38ed91c4e39ec14d93ef032e020c02c93e90176036c06e8e391d224a649f653f186d63a829f4c75f0a8e065c03480590ea220e43ae93df1d620d541a882dd27ce39949f481dc9c4f151c71353ed8e1e3ac29f4c2f92532328c9c98e38a7cf08d475083631d214f7e3878ed88ebf4ab49ae875ea7af3a5c11a8e6a8ebf1d7c3434b4188f201641c08b40a65b01645a0c3eb07a91d7e5a08ed71db6031c76793df1d7619c4740875f265a4b0a3afc06906aa0fac5a08ed7070211e402c875f27ad4f861b18ea68ebf0b7476b847901be020c02c87d10fa620e441687510ebe02ec14782971d2e39ac94c82f91c7e4e4c65153df96823b3c1f58381018e11e406f808300b206543388e8105324f6605d875110721f449ebc3d527ab17c43414e8d81ba034c6ec4e6180b21f441ea83e51cc208d474653d19cde08d472c53cd84be20d29bcc7e9095d4c4673382351d254a2e73182351d1d3aa674882351cc92d063438b410a8e1acc35e8495251614325a0d35d255a3aa414c93790a8e065c5a0808300b2328c76980fd01be11f405d874d0e9e1d44423884910721fa43b287890fa205543438ed308fa037c06380cb01863b241f593192622092a754c5471c6a3aa40478495004e10e29bcd35d26f14efe6f182892763098499c537980c62d047548299255a1a1c04185471da6037c0cb805908fa02ec3a888390fa21d3c42487890eca1d3442387e900c6031c0618ec907d64c64125931102aa4dde00883d2a63301640f5801303de0f549fa8e64a623059437f86fd04b64c4405480af009e11aa988ced308fa378c04c857909593aa62a38e35253e3aa473c4b41829e)) (q (ReplayFast.packedGroup 6 0x1bc75e814d0536124c23b808300b21aec35986091d5218fc93180bb02a24d92931c75110721f4472ac3eb00b2395259dc06f016a124c59d92631d624abc7505263a4c601bc05a84971d7a053414d80c3010618fc99d9365a81231b299dc5f116821f3c160884904b61e241275263967602d4249806f00d2053c0a992631d620d541a8929905ba0be41ab8e3926ca37fa931c477010601bc05a84971d7a053414d805902a202ec3a888390fa20fac72ac38107a52cee03780b5029a124c0348e5516763ac41a883631d412cee05a84970d661aec304806f1d7a01a431f8c6d0bfa2cea72ac06f016a125c75e814d0536124c23b808300d201640a880bb0ea220e43e8878327fa07bc2fe8b4104424fe4758414d816a125c037814d1caa4ee40ee8e749cab02d424b814d00de3af424984770d761acc30493d104120544a0e8c438bfa502c72d42098412310614a829f1cb50536037814d2772395473a414d80de02d424b8ebd0926123c23b808300b21aec359860924c6507c620814d279239d472c9299053e504c99d872c829b01bc6ee814d2532062c6e74c418dfe1bf4048844308e2310c33c8c40a4c701bc23b808300d205440a7926304be05349e48e7506a20d8c739414d80de02d424b8ebd092611dc6ea814d1ba5498e03780b5092e3af424984771cf639940a6c29f0299097e01b8381088602743a288390fa2498a037c0b504be036c06f806f1d96475471b541785be30d631f8bc4854b123c765406f816a097c06d80d301be4c6404480dd238a470c18e80d100d2019c35d86b300de16249f0868726120a94304927f086a38ec733845f0b4e17f4761840f18694f8603280ce80df02d4249806ea63337948ea8dcea6131aec35986870c12478c8ea8e391c8238a431f92e2a3c73b4c76e863f0835471671791d51d25470e3af91d51c564f246e7475f9bca4f2473e47099d064f246f4406f84be037c06980dd016e02d402c848f25563b4c7498de507024f2473e831d0c7e07cc42487cf00de50241ea41f38eca1e243ec81f288371aec35993e11ccd097e05a80690ebe0c7412f84930b12106c38489411bbe1a1c8e1867b1da1377e23f8dde8e13106c05a825f0ebe0c7414c848908f61c2424986869d870fbc1f28ec28e13023c05a849308720e240348589086a020c0a286ff1d8e478c1528edd07ca475425d8e41030e1c2220dc0b500d2097c24985890b16023c21c838906f610d421d875f05320654041805901761d343a8884710721d043f487d108363afc01d89411d1e39fc9848261013d39fe1fb84ac9283023c21c8389004e10d437e9273019e03ac0f4441b80b2498c1e983ef07ca3b0c2d18ec084bf097c73f8ec9016a1d7c12f806908ee162418e848508f2106c2108c43128225143438edd097e033a8e1c3350df63b2c74791d51c6e0ddc76ac359185139fe240847b1cfe4b926cfd31f0399097e3af8299032a020c02c80bb0e9e21243b287890fb2097c6cf81f31d91367e12f80b50706377a338c195010619c26cac2df11fd0e0e24b8ed084bf1d7c14c8083032a016405d875110721f443a788490fb21e243b2831d016a15d4034941703e6367c12f85890c6a0e0c1e9463587de0fac76a85a31da50e0e3c4876501060044009838302aa0944125855b066618d48e1425f8ebe0a64041819500b202ec3a788490eca1e243ec941703e6367c6ca80650ea220e43e8874d108e1fa418e80b50aea123c76983eb26320944125825b1b263a44a05825f0d2a0f5425783832389364e06182c083e70c7414c8195010615242a183870c7e109c1288945049e10ec330800f03da07cc0f8825b0e1605540b28333013220d46c68d93009a02c26cad4170cd61d7c14c8083032a016405d874f10921f643c48765063a1aec35986091b2a507e97e941da5d631ba6cac66b0d661aec304831d0532065404185490a860e1c31f842704a231b41278661001e07bc0f981f10bf605546ca8422904b2094427941b90ba1c42a0bc0b5282e4d5476c54178ebe0a64041819500b202ec3a888390fa21d3c42487890eca02d41c3926328213b7e1f78edea82301a402c92ab0b120f4c1ed83ef0be21a2c76e85a31dbd4aae24784971db9498e02c94168ebf065405a80832556023c249843900661d7c12c8e7909124ab4741475f8926023c21c803304b2124c047843906f6016473c875f0fa220e43a880bb255a498a955c0b526aa4b9495582a1032a02d4041805901761d4441c87d128224ee473d8e7928334ee41c094190ebf01a402c858907a60fbc1f5875ea8330e049dc8059091e39f4a0bc3eb07a5504695582a1032a50540a6928b05420654104cea901060824a088e5a9cd339a42d18e66a823023412c81f7268d08261c0805901761d4441c87d128210536046808300b202ec70193c904aa096412d81eb029a08247644dd181ea1712104c74f10921c7c3a688470e82020c02c8e4f1bc200e4104414d8106016405d874f10921c7c3a688470e82374401c82311cca374c1c0814c9ba31d3c424871f0e9a211c3a0808300b239446e88381006e05360a6809aa82b0a84041819500b202ec3a888390fa239ec72c8e792827016496a54118bfa0f6a955c0b526aa3a0c04692b51cda5014955540f891e168c2c454059d06023495a8e6d04625012762cec51d92) (q (ReplayFast.packedGroup 6 0x1b47648c3715b21092036c083032a016405d875110721f443a788490eca01bc036831d264f4ddc0ad406d8106065402c80bb0ea220e43e89405282a17f47018b4100d905260a482391cbd38d623e8ece829338d40a486870ecd4c6607a81e09c6b052471a8eaea6234acc2128e7508864f246ee4e35829201640378e350ecd4bae735928b8e1e39b271ac19508ee031c04184951d92398c14e80bb0e9a1d3c42388490e821d943c487d9186e109400483871ba339e49e482551bc2096c04f4c37853a030c0638083087610f42218ebf1bc24f240278e79265602b256cc19501060e1c73c82311c06393a0a4c08300b211ec1f581490d0e1c9461b8ebb032e2b6261bc1490d0e1c941f5847b010601640ca8ad981761d4441c87d10459299e72c93c91ba510be24d86fb0dfe17040378ee11c8250142c98ad8845b0f4c1ec837b07024d9497e8ed882930fac23d808300b2052475d8e5f032e10bc75e87250bfa08b2217c47b00de020c02c84951d620e0421787d5a7aa2d02217c7cf0fa2212441c87d90ea2109405d8443052e05366ee93c91ce9052623d849b010601640ca81490e4a126405d875110721f443a788490eca1d3442387e90e6e065406180c707d611ec037808300d201641e983d906f60024008843700e6056c0ab843b063a059425694050b1606ec2fe81e11c51052624a8195018e0fac23d808300b2052405d8299053a38d472c8381279209541e98dd304b61f5422193a527e9052602c874f0ea2212441c87650fa20f4c05ac19500de020c008838102b60c7471a406f80d202d4037814901a2036c06e80d301be30dc8e2931925320d440448e3b06c6123c7344149816a4a2c0a4842f26aa07720a4d28b1ba2052405a8069029a1624037814500ce1bfc20d842f06aa0be476585a301f2299c9f0808910f6061c0a7886ea51737440a480b500d205342c4842f25164c442d186b30d7a142498e8e9ea51710bc6e88149016a01a40a6858900de051437f841b1886168c07c835106c6499406780891c6e3b346f08187027a059c4374ec18d0e3af26e8c14d1ba21a1c76081dd085d3b06037814d00d205246e886871d7a11fc9dc8083085e0d5494c82dd05f24c0c73c8dfd05364c9a6e8c49b029202d4034814d085e4a2c621c5890dfe1afc35986fb25320d441aa85c506c613ec181442f829201bc7574149816a01a40a6858900de020c02c8149085e310c3438ebd03ba12247458dd1186e0a541f7818b027a3ae605d874d0ea2211c41c87370fa201cc00483d2988710bc0a4814d00de02d4041805918863af42448d9b18821f4441c87510176062c0a891c51d72475411a8e289d731acc35d86091cce17f4a0e4dd19d6a168c75c4c43829a1a1a61bceb523aa38ca217c149016a01a40a685890b1601bc041805908f60fac21793b90d0e3af40ee8e751d160a6c34a84b30fda1fbc41c87b50fa21d5c1ec80bb02a2502a217c3eb08f6052405a8069029a16242c5806f010601643438ebd188230dc0a880bb24c610ba61bc6b30d76182462192ea829302d4034814d0b1201bc04180590d661af40a48941186e106c3438ebd25ca477c14d930301763b047588dd11da53b0631f8ec0a60705140c593031c664c2617c83549d830e04032806900b21bfc37d874f0ea2212441c87d90fa2109c1e983db08760f741f285f1044e0074015803327c203e42e28ec10a560f228efd3b90b121acc35e8e7d1cea37462d1835505f2142261bc14900d202d40a6858912824ee4037808308f61a1c75e8c371d6239ec94c8355053638e416e82f903164c9c6ff4c3780de01640a680b500d216242c5814907d61a1c75e847b0936020c37f86fb07020f4c3e687d1108e20e43f48751096612b420f8677017605444a28c3727c214c46e84b3b81d64f82577c5f123bd05260a6806f016a020c03480590d0e3af42448b3b2676366c3e888390ea202ec0c58149083638e49f68e328837475494c8eb4829301bc0a686871d7a1224041806916764cec02c80b51b361f4441c8751017605240a8818b0f9a211c3a081450dfe106498491c3012200dc04e841f08362bbc8ea81869b371224034858900b2366c1bd838126ca4bf431a83d8a6cb023c21c533b85360a7c39283511cb2399c1b1808d01f239a693280ce9b371224034858900b20f4c1ed83ef0bfa39a259dc06f029a1a1c75e8489016a01a42c4858b010601641f58d9b085e2cec2fe933b1cbe0a6c94c80bb031638a259dc059029a02d403485890b1601bc3438ebd07d6366c21784890d661aec304808316764baa99dd2fd0bfa023c21c8e5900660962975c48925d6477e1ec91df096510be244874d0ea2211c41c87e90fa212b41e983d908760dec21792fc9b370fac037814d0d0e3af424486b30d76182405a80690b12162c041805907020f4c3e687d1108e20e43f4875109660c5c59dc15101760a7c9fe43178ce650720a6c06f016a125c0a68eaf062e3a3c0ee85fb846a398a18bc06900de501c0a6c06f016a125c247814d1d6a0c5c74981dd046a399a18bc06900de02d4247814d1d6a0d441b18ea2829b01bc05a84971d7a124c23b8575010601641f5814d05362cec99d81dd1d62366c74585430c7e1a546398151062e02ec3a68751108e20e43f487d1095e2d0422085fb25f14cee05a84971676) (ReplayFast.packedGroup 6 0x39d475e8e4d1d62023c934442f82d601b49dc806500de0514034842f01ea033c49a870f27a510be2ba870f085d37de0b58686985f15d40a48ae682d701b40b592af185e3a7a6f5cdfd272638da094c08300b239cc14d80bb0ea220e43ae8df7025204dc7184c2f82d601b4034835505f20b7419a92992606020c02c83eb185e4a0c94687b3092637ac14d80bb0ea220e43e8875d1bf139361c092b29bf30f4c0088381025e37fa6f5c06d255e3932617c6bd02d601b4034835505f21acc24cc4970a1905ae24c8eaf00da4ee40b5849900de3b4473c831d0fb737ac62c449982d601b4037808300b20fac24c819503260d1c75e8df909263ac41c093110fb620e43e88c2e893301b49dc816b0f5e01bc0418059017612643a788490fb2393c75d8ebd09263ac41c093109c9f01b49dc816b0f5e020c02c80bb0ea620b43d8875110721f443a788490f121d9424c80c300ca01bc6fa831d02b60044007932d049617c412d93b29beb4ee4740849318871d4441c87d12772506473d449987d605ac036808300b202ec3a888390fa212649468c2f98863a7224cc08300b202ec3a788490eca126c2ba849907d6030c063806d00ca01bc6ed831d274630bc0ac815b0e1e3b1c0b280fb071210dc02983b70241376e387940498870194178822b0be20f620b5c06d277201bc0418059092e12541a3816b1d5e367473c8ecf1d920c7414c8c59017618ec320870d0e9e21243b287890fb205640ad8387084710942b3800f020203fc211824a868f06540cb8eba82d7020c02c8347017605ac62182991d39310e03693b902d639ca0a4c49b0dfe1bec0da85930b8205221a3c495016905ae24a8497018601b49dc808300b205ac05a80bb23ca38cc14c8e2a82d7126c03693b900de020c02c86ff0df606d42e080b5017605242c98ebb05323a020a4cc551aa2091c1a38e74816b4f543a888390fa21d3c424876516824cb405a8eb080db01a4036814908ee05ac343928309123b2c93992e482d711dc24d847b188638d20a4c06d00d20d441b1926500de05240b58ddb1cce03e49398687019e3994941808d13d618fc72c4ddb80da01a41a883631d3e05ac0a4806d00d20d441b1926500de1aec3598687250618242fe8ea313ca03e4067416b829201b4034929900de1bfc37d849b188617040b58e291cd6164c6a886871aa619bc941416ba53205ac19a8ddb1d810526036806906a20d8c74f806d00d20d441b18e5d0d66052435d860900da4a0c03785f89bb7392c24d806906a20d5c94c86ff0df617046ed8df49c9701a41a88363253238c26edc08300b20a7c05d874d108e1fa43bb806f0b2635440e6866f00e24fca0a4c06900da0d441b184911d4601b494c849702d601a41a8836302923a7a0b5c197031638fa0a4c06d00d20d441b18e5d00da1254034835106c6020c0a4829727aa3a841c08b4100d20d441b1806f01061f3c42487d9084a110c73993c91bb50526034835505ba016405d875110721f443c193d5265a004c110406d829201bc036868702d63aba116ceb1045a033a6f0c567106908b604693c513d505ae75e8e5f0d761acc0b5406d80da052475a8e5f00de1aec35984911d5e18242fc8ebc829301b40a48477045a1a1c6f08b0588ee01a42c4806f028a1bfc9728ecb011e10d493f843123aa168c25d81871d7e499c76683f916093786034848925ca49cc76e422da67e4fbc77084890ecd05260ca806d010601640a48e4b0d0e1c9405d875110721f441168d9b1cc605240368e4b032a020c02c80690d0e1c9405d875110721f441168d9b0e9a211c3bb85890b163b2c8ea85a31c6e3b3409e81c9046205940b38e4f25ee3782116c0690b12016476e8ed10b463b7c1164e4b80de1aec359848f092e4aac1528e6702d718242fc414982921a1c9758195010601640a486870e4a02ec392806d00de1aec35986090ece05ac2fcc5fd1aba19bc6af416b8e9e21243c48765032a01bc0418ee11b4a3b74a0280f9063a07bc62c815902b6092c62b870d1c96040407f825b066619542fc883502d64b6695b8de8829301b40a487250ece1aec359860925d60654041805901761d4441c8783018e01bc99d85fd18ae0c741a2870f1d024b64110533b832a020c02c80bb0e9e21243ec87890eca01bc7708da51dba501424693df063a07bc1c38c5902b2056c125932b884a18ec320870d0ace040407f842282930654036808300b212542488ed31cce3b2c1c0829d01761d4441c87d127aa0f6a036cad900da397c0a4806f00d24cac2c486870b163af475786bb0d660fac1c185fd0c121f346ae88470cde1fa4259532b80de020c24b84931d5e3af475885fd07022d049888e558f9e377e42487d880db01b456cc47708f6377a036c14900da1a1c3928ad89ba302340674ad980d21a1c041819500b202ec3a888390fa20e0c3a788490fb21e243b2874d108e1fa42c4858b1cc63b443388dfd09f63b341ff84ad08762b647648c37811e10d256cc06f01062b6422192b31bc24f2473c438380b20fac116406d832a05240418059092e124c39280bb0ea220e43e8806d1cc63954732406d8106065402c80bb0e9e21243ec87890e9a211c3a08493018e01bc03683eb07063b2461b8429084a18fc0048dd080db020c0ca805901761d3c42487d90f121d9424b849300de))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc152869518b60c7473c42a584120c7c9dc87af0106016405a82f91d5e065405d874f10921e243b281451d064f4c15242f980da02d47474209816a01a4104835505f20bac74f4209816a01b4037808300b2082418f93b90d0e363c24b8495068e36747648ecf1d5e39e405d831d0e9e3164424863b0c821c343b287890fb20e1c0ad8425001e040407f843f279a092a18fc0b505f317ec104c06d1d1d05ae11c8e5a816b01b403786bb0d6605ac05a81dd2506182421782f91cb617f43378d5c816b01b40b580b507d601bc034805907064ee4104831f032a0d1c75e85890d2a10bc2c58aee863f05ac1c193b90f5e01bc0368209016a0fac041805901761d343a7884710921fa43ec84b11d7a39d434a8e4d13de12bc18f8eb0896305ac1c193b90f5e020c02c80bb0e9e21243c487650e9a211c3f4806f00da082405a83eb00d212c418e82a489633a0c34a84b30e1e162c2c48e80870701b40b580b500de020c02c86bb0d661c9430483830176065475e842f1d150e0e3a888390fa20e0a217c69505f1108e745826384c63a620b5c0b50d0d04a6041805900da500405d875110721f443a788490eca090c03793bb264d02d6036806f02d64ee405a81dd041204a40ca83471d7a39d424986951d6218fc6b1412980de01b40b593b9016a077410487af07d6020c02c80bb0e9e1d4442488390eca1e243e88129054a0c7475e86951ac619e41ec42a580de020c0ad8c5b001e0abc1254209a7761f6c74c41299cea39bc74186951ac61c3c33c8e811682124c73d40b582d601a424b80b5068e4c2496140b5892e05ac03486b30d7a495424a806d01060164094849502d64ee4036808300b239d47378293016905ae036806f0d761acc0b58609041206540cb8ebd05f21a5472d8e97054a17f42498d5d0c7e3aa217ccd630cf2357a104c06d02d60be4041806900b202ec104875110721e0c211835525060b749948972884701b40b582f90412090c041805901761acc35d860900de108c21782351cd6397c7368493063a498ca0f442f8d661aec3048e5b27763a642fe8c56884701b420d82352516397a20dce8b0e1e3a6217cc72518824a0a104c06d018e05ac9e882590066020c02c80bb0e9a211c3f482a505f2082494442f987d610dc21d84af0d2a4faa0b5c06d092e05ac0cb93d682d701b417c824302d64d4414b8e5a82d701a40b58351092a106c9f38e648837020c02c80bb0ea220e43e887d485f3031c036808327a209640fb82f908360a449a3441b80da0a9217cc49500b202ec3a888390fa20a9434185f1046a2d0473242a5a5a2396a0b5c49500da12c4036808300b2398405a4129a80202d605a80ba80db01a40368477025205ac34393ef045b2c14767416b825211dc240848702d249cc34392e482d33b6c76989410b1104a623b847b08f238d42c489411d9101b60368069025205a40ca93032532106c1a34169825201b49dc806500de020c0a2806900b21bfc0b5816925320d441aa835705ba0be415286872506108c14d80bb0ea220e43ae822d01f249cc067808913d6061c31f88bd1c72059c6f1442380d239f47158df301f204dc07e80cf14e202240b38dd4854b020c02c8e7908460a6c05d875110721d746f5422d80b238ec9c98e0082d305ac094806d277201940378069054a1a1c1168df7085e05a2116ceb51d7a03e4939822c82d305a474142a5854a108c0d98eae88473b442488eca82d704a4036808300d205ac19a835505ba0be421186872506310c07e928d0f66477c14d92c4884705ac036806906aa0be409493b900de020c02c842325064a343d9848f092639f4769829b0c69126624c80ba988705ac036806906aa0be409493b900de020c02c8e011be649cc14d8dff0c6b02ec72684999bbe1d3a211c6b30d7a12620b5c12900da4ee4037808300d201640b586870f5e02ec3a78751109220e43ec87d10846368471887290b122504621863507023934a084da180da04a40b5868700ca01bc0348ddb085f0c7449a870f019e03e476e416b825201b49dc808300b205ac12f87af017610bc75a848f1d7510be3a788490fb204a412f806d277201bc0418df50e52123c24992ab1c9a3b4a12fc49709223b6a0b5c12900da4ee4037808300d201640b587af01761d3c42487d904be108e73a8eb51d7a49cc7268eb084bf020c02c80bb0e9e21243ec87890eca030c094806d00ca01bc6ed831d18b24e8c0ad81590e1e1c347638011001e040407f8da51dba10c412593df066619543208de1084905ae041849509223b4c75a8da11cfa0e0414c831d017631643a7863b0c821c3442487650f121f640ad842302b104a6036806500de020c034816b02520654981929901ea033c044808f126a3abc6ee8eb1028e097a094c42f00da01a41aa82f905ba4abc94c833502d64ee40948ec0885f05ac0368df9085e1a1c7578df7a77201bc0348ecf0b123b444a08e79063a316431f8ec8885f37e46fb842f1d5d37e60b5806d277201bc041806900b20fac6fc86870f5e02ec3a788490fb238c473a8ebd1d7639342c489411d6138c63a888390fa21d3c42487d90eca01b49dc806f010601a402c87290b1225041e98c43002249aa394c06f01063b8474087291c9a3b5a6fcc16b00da4ee4032806f010601646fb87af01761d3c42487d9085e) (ReplayFast.packedGroup 6 0x2e495e80b510921d3c3e7880f01764e7c07f41018036493a07fc54725b611dc9ae80691b8236f41c0841d0b0502d62a3849708ee4d7403187d9025202d475a8eaf07021094221822d1bb902d623b849702521f643c487650a8e03d49ae831d070e02d40d98c5902b60564212825b0caa1c34320810101fe05942b3833308864bb46c6883482531f643c487650a8e01a46d88db91b1607bc18e838704a206cc0ad932b02b101b69ae80b90252387c70480e300da1a1a094c68726ba077405c92bd08ee125c03681bd086a04a471f80e304bd10d676980e31c7104a618e92db0df61bfc2e085470252315442487cf14da070471b8e3b0702107625583d2837b3ad40718e3282531f643c487650a8e0c741c3812904963154128815b02b2109438686550c82040407f8567066606f46c88834870701a46d680e31b81077603180b9257a01a46d98e7b1cb201740ee8e83090a10d41c1841d1cf50e0e05d8e4523aa0e0c73e44359cf6077474184851cb201740348db301e2018c05c92bd1c56107405d80d524f6375220ece83090a396402e875110721f4473c838108460f6a0eec0630d0e39ec9ae8e7d08f2396402e80691b6602e495e849703ba02ec1c1c0d91baa08b6021931483bb39ec73c83811c223a042a3847900d236cc95e874f10921f64212843d088639dc6ea8049262902e605c8299052e397a05cc3831ce901b696d849708ee4d7495e80bb0ea21d4c41c882d0f061ec403680b9280506ce1258129801e07bc0ad8e650a8e39aa05cc0b905ba4a1205cc35725b604a49e380b91c1904a696d8e5f017307bc9ea822080db1d4c416881108ee39ec7088e7d1d0238ac035c5470b26160a034c06d268a01b405c806906aa0bac0358e1481731a8c20e806d00d601a435f86b306a20d541b1937f060501b6035806900da0772059c4811d5d01b6094806b00d20164036808f09624ee40be92ad036602cc05c818f00de124c2c49365086a17ec1bd8389087649bc27d8e131c3638947048ec30b560f4c70f87cd23ba15120d9c08f00d601a41168ed11c36058c0188439092606ca116c08f00d24e34116454587d61a54257422d80d6016470992bd1c4a037424480bb0ea220e43e8822d26ca0dec1c492e91c3112c6094806d011e01a420e8163006212c421c422d892608b2036c06d0a8a4ee43518634887f10fc70347099d2239bc31f8e988a8b04a4034883f083915062a28541106917ee03580690d661af40cc818f00de37b42c485f98b4e1422036c06d0d0d107603592cc80db04a403480c7271a01b20bed4011b1e39ba036c06b092e01bc248817d08ee384c70e8e1f1c360a4c036412980d601a40ee812900d21bfc37e841d0bf24ee441f85fb0c6a126c047843508724fa49f045f9883a01ac03485f9011e10e4018924b273917e60348129107e17e2351c069107d18d603592fa8bf701ac35180691c3e389493993328bf301ac3518e251c1a3924999441d818e04a4034938d083912c60638069271910fe31f8df288473a0c2fe8e58883b01ac3518e25083a4ee4211441d80d638943518e0d083a108e999849326d910760358e48845b01ac9b7412980d601a409481dd907e385a094c68726ba01ac35986bd092e0774094816b1c3d077603580c700d24e3470d412980d6125c24a86b30d7a04a470e816ba4de1432094c0c700d24e3409493b900d6125c037847726ba05f4708829900d904a6035849700de125423b80c726ba05f403481dd1cca04a470e829d010a05aa0eec06b092e01bc23b80c700d207740b1802f04b208b414c8383853a3962116d35d02fa01b20eec06b092e01bc23b935d02fa383414e806c82fb01ac03480db01a6037c71d8de502fa387a0b5d26f02c637fc07d841c82d34a8439b414d81164b2a094c06b00d238749658e7a80df06640ce8e0524de388a036d3d500b2021c3968b4080d701a403680d101b6037406f806b00de3a347178e93011205ac24892911cd101be035806d01b6392a035c06d01be037406d81dd045a01bc036814d03ba04a475e80df00d20374069816924e63ac431f806b155d0a9672f8ebd0d761acc3048eaf0bfa3572094c129029b01b406e80df03ba036c0a6822da38a108a0a6c06d01a6037c0ee80db0e12470c0a6822d277232fa116c06d01a6299c06d80df23860774384806f03ba1aec35986090bf21d9a0b4ce931d6a3b743af831d0e1e316476d863f1da6124c0b441dda6ba01b406f80d301ba3a4c75a875f02530c74036806f00d629b205ad1e71d4501b60368129016a0a9494181dd05f208d498940b5825201b403786fb045a0a949f782f9070602d418e8c590cf63b848ea83771c820c7e1ac8c20816b04a415293ef016a3af418f8eba885f09845ac441b8f0a1d62116c129016a01b415293ef05f2106c244822c88373a0c04692b525110e0e09493ef016a3b7476d831f89122c1217cd2a71d310a9699f8129848201b4094816b02520cd405a806d1d2619ac2488ec0825301b4747806d1d1606540418059054a3a6415080bb0ea220e43e8874f10921f6405a8e9300d20be49dc8e6f0252106c1f78729281e3a5217cce991d26108c2478d9a854b01b405a935d1d2502d656c80b484130c7416f8bbc816b01b410480b503ba0be411a897282d707740b540b5816a01bc17c831f2772)) (q (ReplayFast.packedGroup 6 0x1bfc37e8359267230a4980841f008e30748e88472906f01a46d693b11b4d20d60348db500c203cc95f480f832a020c7378dd51c56059c06b835903962bf457a877d084238823edc753017510e637d806d06ee05543af831f8dfe1bf41448187063e0c7421c85450a8e38fc9d88de68a8b30845ac835904c2373a21cce2f1bb23a5c0b3854715d50c7e7378dd51c563a040b383590a8e2bd20aac0691b6636d46d691d7063a0c7a037c06d00de055472c831d08721d9c72d8e591cce1bfc37e828908e2374c221826116ad10e60aa8e59063a01b472d806f00c21bfc37d8377087238a4073804306b230842a385451cd50556036806f02aa4d543ae47d588f24c3a340c6050d011f3620f8b568f670f7403b475d8eba1d9e02191f48ebf010c03093148ebb1bfc37e828908e21d7418e87590ebe3a4c76d82610a8e2d623acc6fd051237646f385470eb22d623afc44316ae30f413085471d2d1d7637e82891cde37547408e7d0a8e110c5be8759a6021ca602391f482ab01b403780611cc21bfc37d83770872039c02181550a8b125c2c485c502b314c403b415581ce01740ca80830a820c740f787250e9e21243b287890496096c976854502ca05640aa80fd19451c963868e931c763b6c07093dc8e1b11e405d80e501c638ba2a2c04301ce022437f86b30dfa1af405692e708d6102428145418df61bfc2e08e6f1c563a0473e83590a8e164c64e44398df601b41bb86ff0d7e1acc37e8471030e10e424b80ff8b12171427d830701fd10e637e82890dfe1bec2e08541063a10e42a38aeb187a31546108b59013206fc6e745418df61bfc2e08e6f1baa38ac7408e7d08860d642c98c8a80df39840ca808300d236c46e08db31b6a01740728479063a07bc05d874f0ea6212441687890f62092c12d82611b4e4adc18e819500d21bfc37d8dad06320d6424b8589278e171416f84fb1b5101b603680c5031201bc70b8e1d1c1a021c02e829d267a097c7128e032792095412c84851c16372c12d801d007a15040d980d50e1e4c2a2a0c0691b56111c2218e1923a2387a20ec66f178d04062a3870f020103fe37f86fd08e2061c2a0831d01fe151416f8e671c5210746e945459bda380420e8dc88a8339f47158e591baa37cc221816705be2b7221ccde71c7e3b6c20ec16708862ba218cc6fb0dfe170403491d71b8a37046d6859318a903fe5e28bbd083e2ee2037c06d00de01a49cb8db880df1acc03680cd0d0e1aec30486bf0a8a01b406686870d661aec30492db0106031437f86bf00de0c1c07f81a50e1a0c641218e032792095412c818704b607ac20e84391cc637c47148a671c860e0407e8167007a035400a8541013510e616f82331bdd107621c841d0bea10e65e18bf9029e2b8218cc6b30d76182418c84391cc6396418e863f28191c3635986bb0c121bfc7368e071da20b7c2fb8bc317f24f4c0a793c9030e2b822a2ce651db24bf42a283071bfe0b7c5fd8c0e8a8b06bc6fd443985be151418e8df286330c640eec31d186903fe9ab806f80da033434380c5035e17ec07f81dd1c8901b6037806900da36aa037c06f00d236e4036c06d011a077621c825880df01b40468259004a380c9e4825504b601bc041819503ba03c4152431586360c54385883483bb4b9496d80691b7e07742fd86a381f218d624780ce887303c421c45fb80d2371c258c70f1b8901be036808d04b201a434380c300de10e46d5406f80da1a1c061808d04b201a403784391b7101be041806f26ba01b4046825504b64f2470192db1d8a12c434380c3011a10e412c454195aa1d12258c06903ba36fa21cc025054b007403a41dd80d236c46e08daf1b4e0a7401e844301b206ce977809e80db1aec359806d00de097c0ca8eb11cbe39d475e863f0c123abc15285fd02a231b2037c1b31c2e4d5403741b3a6aa0d1a036c06900da02e69bd8db880db1acc0ee86bb0c1210e412f86bf00da0c1c18e80b91cca37fc76c92fd05be2f0a05cc43903ba097c18e86bf0d6601b418380b9257a4d5c2588541091e06ca2a0c0f100c21acc35e85890a1214c403e41b3863a06cc2a086b30d7618242a28e6d0c7e2f6472e836b1851151616f8dfd1c0e10fc97141b3863a06cc62c8bbd0c7e151473641b3863a4b9496d85410a8a39b473381b31c51151616f8dfd1c0e10fc2fe88368a831acc35d8609178a2f0c31f8e6d0bee3b42258c0691b6236a4a0b8dc68873077412f86bf0d6601b41838e751cf639646f982df0631108e021807886333a0c6cb86bb0d6639e4304842317862fe4607831386360c542a485430e1618f4319883484131c3418983190a8107760369358816b1afc359830700d236c46d48db923ae0822036c1dd00da02d412f41019dc21bfc37d8100816b02d4078843580c64afa20ec5f31cc503fe18e80ff0c7e1c3c9fb40ff8d661aec3048ed11dc2151c07f41018b82040476e425fa5e22b220d9c0e3278607ca080c31d0e1e31542c98e4081ff0c743878c570bee39b205ac0690d761acc6d88db91b7e371c18e863f0c124b8c6de406d8d0e01b407a806300d21afc35986bd092e02d46d5850301fe0dac17f8101026902d624b806d01ea01a435986bd036602d46e2850301fe0dac75341b381ea01a435986bd1b7e140c9f880ff83ce14c497340b5a5b611dc03681dd00c6) (q (ReplayFast.packedGroup 6 0x92c03482b91b8d092e0418e8327a607bc125825b04c24b62116d1d5032a020c1ab82c50626098c18b8061045a1ca40778061011a1bf41524317811a01a46d8805d0f32096c12b81f726490c4e73082c50dfa475418983150e520a1c18b8e591c86399c18e825d0d2a2d8218bd1d5062a1ca40308357032a020c116805d26021caa18ac0691b66370418e863f26e90c4e35d86b30e124eec6398609062d0ae60778061011a1ca415c8074858b01a46e382c51d31077607f806d00d207746df8e651d220956394868083bb01b407f806f03ba095418d42a5851a0a9412b42f980d212c2162c7290625098e04680691b6a03bc39482630573007402186e504ad098e03491f31b69077603780ff03ba09563b385fa83bb01b407f81dd00de1d5472241dd80d236d473789290eb903fe037806d1cc2065404186bf0d661bec1bb80ff018a07747328e911db238e402e835901c24f7c76b81af060e37fc9b882df176a0c7433d866f1cf60b1415c41dd81fe031437d806d06ee01bc13181af03ba095418d827b05f238a49908e2e85f3096c35f86b3060e106c730819501060be41ac80e126e21084189841d1be2016c18a441da6e2017418ac66f05710c4e21c8e6c85f31afc35983071cb6366474c93db05f22f6419e841c85f3106c2a18549062a4dc20eec6bf0d660c1c37d83771cc20be41898e291c5639046f682df03b90c4e20d819501060d640709371084210fc02d80bb0ea620b43d883130c7e19c472c4313832a39b474182df278d0be638493bb1025098e036806f0626098a0accc211852151c31f8ee081ff1bec036806f1cc2065404180690dfe03fc6df8e651d223b6471c805d06b2038417c808d27be3b5c18d80910086039c3c0858902b21714385877d105a1d4c99880ba85f33a4471c83591db21bec1bb8e7b063a30a4156c66f185503fe37d806d06ee01bc07f82f906260c6c15680690ebe36b218ac63d0c660c545da42ad811a39840ca808300d21bfc37d835901c215147368db12626010c07382ad0b1205642e2870b0efa20b43a992db01750ab673686bb0d66123c7338609055915160708359011a065404186ff0df601742a2848501761d3442387770e1a010c07387810b121c2c0ac85c48f030174046848f04aa096c13d872b8e5608bc729470d832a020c070805d090a02ec3a888390fa201a496a8dbc8e17162c073804300c2072c0b28a6d01551516046825504f610e61178e56862701b403783130ebe17ea189c6fb06ee1bfc0c383131c821c3c71f431386b210e43878da31bce059c57a8ae506262bf221ccee11bd2151c0b38af485f3398472d8e2f05f23a644a0805d032a020c6ec80d501761d4441c87d125ad0c6e04686fd254a095207fc6fb00da0ddc0378e61032a020c35d86b30eb210e43b4806101fe022407380cf08ee123c96d860906360c743c087d50e9e21243b287890a8a003c0f7815b03e639b22a2c2510c7e39041ac869918550c6e7418e2b1cfa0d64156c695258d03fe036806f0df60ddc3ac86ff0dfa0a240c3831b055a10e437d806d06ee398407f848f0b12162c41a40ff80da01bc37d83770eb21bfc0c3831b063a1bf4144854508721afc35980ff03de017418e8e61032a020c23b870b10921d3c3868781a3c63b2a385c31d01061e240f9824b04c237a218dc6fd051239847418d971cb238ac6ea805d06b2059c4078af5159e2b9457e85550a921954195831b0e16389a3b4c0691b8e36cc6d6863f063a3b523acce610e12396c73793bb05f23a6449f8c5918520cfc0f988490f024ca4747406f8dfa01b4037808d04aa09640fb828d004a00743ac9315011a09640fb84228eb301a498a8db48d0308bc728442380d24c946d842b380d21bfc37d8db51c5e3a5c0738547019e12442e08e930b26327419e8c5480df4cf403742ad9c524ec46e9406f80da39840ca808300d201bc6df8e651cf601740f7831d055a1d9c73d8e910dfa0a246f1826101ae2d64125878910921d3c05d857f1dae4754769847b1d910ab673d831d00d236fc74886fb06ee38e41ac80b501ce010c09484970d761acc340415980c20562094cc2100d236fc03086ff0df63b5c2bc8c2302b216fa05ace7b1d221bf49df406f80da01bc21191d5106e24a43aa8767063a47540368e61032a020c0348db1016a475c6e2805d03de120c09488490e9e1eb405d82ad05663082156c063063a06540418357278e0b7409a80fb02b61da4416878b055a092a3aac31d00da39840ca80830dfa0a24217875904c2035c5ac88d916be151c2108e6b017607bc3aa442f80d2475c2178da692530c748ea80690dfa36d474b85470e520a1c7238b5904ca4adc6ec483780d24e9c6d9442380de12440368e61032a020c03486fb06ee20dc6d88e591cb638a403080f3063a0d6407089291852308420f84210a8e307405d8e6b0e9a1624423858b09761ddc0e581670846374a41bc6fb00da0ddc03784911cc210e42c4858b106a20dc18e89730ebe299a536c4bb00f1299e2d180691b5a370c1ac8c291842107c60e8465097636ec60d83e11b7925ce036806f0872398437d8377092216242c58835128301a43af8db4906f01a43af8db2906b01740ca80830dfe1bf41448187101e0c740f788350a8a20dc6e7826101ae2d7c1258421264520de41b831d0a8a) (ReplayFast.packedGroup 6 0x22405540a9811202a2057c089015d01e6030807882bb022c0ae41618116058212cc08d04b10c5e0348dc6862b01a46e2431380d2370a17cc0691b810b160348dbe857301a46de42b380d236ea156c0691b69098e0348db284bf01a46d8425580d236ba125c0691b5908b60348da8844301a46d3420980d236aa0f9c0691b7107be09e81c883d7068494241dd90661e4a0dec46923b505f60748089015602a40f0814903bd058e38e91b682b3199c14341558a6a47f20a4c71d237103fe0d285a703c102ee87c82df206d02d63da87e0816701b402e836300f74f941a8406b908e1d8a02ec06b00ba01ec03640758102035c134803d01350176035938300d601a405a806b00d202cc02e807527721bec1bb806b00f601a46da8dad06b201a46d98db51b161bf49b081051b4e0a24925826126e62da40d58b530c7619041048dc4816b01ec6dc40b380f636fa03ac06b00ba01d403dc105272e492a03ac0691b6236d416c932480bb0174032806b24de022c35f86b300ea067c0b1802f044a479c180407580ba07cc02e93b900ca01ac93781450d7e1acc37d86fd00ea0dd418093950f424974112828b01fe01ea03ac05d00ca01ac0a280b30f42089400e802f2496030403a807b80ba4ee403580691b7e36cc03d863f1b8d02ce02e80b301e202d205cc031079d02ce02e806500d601a46df807b1b8e02cc258808b03561a8a059c069277236cc31f8485053249bc6d4805b1b5a063c0438dc1070602ec3a788490f121f64184939504b6093400981ed084e36bc22193a11b4d01ee0348dad031e021c9dc806501164d740a485f10d16089c066802f02c50176035938300b901b60348db680bb017403480b880bb01ac93786bf0d660c1c9bd81450f4249bc04580691b6236fc6d68da9053a063c16f805d1b8e18fc6d98259005e492c0d584b080bb021c02e806926ba37041c1847901761d4441c878327aa08840f581ef04b236ca035c06d277201ac12f807b00d236ac9ad939080f701ac70e806d2772097c70d83810902385c708829900d236ac95e806501e24d7470f83e900f602cc704407b80be063c07193d880d701ec036806b00d236e407780b480f701ac03d80ef00da02d603292be80f702d418e807b00d601b49dc80690dfa36d40be8155037a30841558b591b6e0a1c0fa8158837b01a49aa91d682ab01b437d837302b200740aa417d80d236d46df8dc705f2475418a4155a7720554074808900d236d403286fd02b207d46d7828704ba02a45ac81d123f6475a0acc0650d661af411282f126f905560348db51b7e1bfc37e82891b4e10bc13091d516be2d6423887cc816b01ac03693b900ca01a49cf8db280f701ac03693b900ca1bf407a80b500f60774094c0f5058102d607a806f058502ce93d80f527721bf412a807b80ca011c927406f80d20dac6db406b80da4ee495e806f00f63ac473a806b1d7a18fc75e8e8b0d761acc2ff8eaf0d264c1a035d35d016638cc0c58e8b01c24ee40be8eaf00be02ec3a9882d10223ad4343849700d63aea03dc6fb00de0ddc03693b900d201ec6df8e911c7239ec05a8359063a010c0738c2902524d541568ed880f701b403786fb06ee055403d804500ca08b2080c1f5043101ee036806f0df60ddc0aa93b9037a0114080806500ea1bfc37d80c1018616242e2853100f504062a08101063a3a5c71f835902b106f69ae81bc845b03cc03a41bd80da01bc37d837702aa06549dc817d257a019434380c70186033424b831f0a82092c15980430e4a1d3c3a8884910721d943c487d1070e1a0c9dc824b032a01942f887b3037a0f547678ecb1c6e151c0728699185d05569dc80691b6a05549aa876880df01bc03681f380d208b46dc406f80de01a46df822d00d901be03693b9257a01bc116819527721ebc0348dc71b6636b4242863f063a316449f81f310921d3c05d80d101aa369c03493b91b660c7431f8c730d761bf4160862304fa17a4633406fa6aa01ba0dec48108f23b2a0a4c0691b660e0c6e08dbd053211e402f838107d24b7a037c06d27724af40328069068e01bc6dc8eb11cea38cc75d80f10906151c0a48ebd0f5e18fc4f38eaf1c9a1f64424874f0176035493d8ddc82933aec24180691b7203c471993b900ca4d7475a81bd1d5e052402f838101761d3c42487d9084a10f4755804900e901be036806f045a17ea12ac28b058101be03693b926ba08b4037424b8df61bfc2e0805f1cf23b3c7658e37063a164c49b422da42203c49dc80650dfa0b040eed27b051501be0348db3063a0c62036c06d00de383411b8e1280df01bc0368e5f046e3a2a07fc01d262901be03680ff00de3994748806904aa36fa03bcc2b068a2f6a037c06d00de03fc0ee81a523aa08b412582c504c612147308195010601a415c83131b624704733806101de1a540f380450b1601dc1ee84b30fde1ed43ab87d5067a251a189c083032a01b4730806f01fe07748ea822d04960b1413182b9274e017424291d500d24ae46e080bb0d2a1d4441c87d1062603a403491d51b82017424281a51b7a079c1c085fd07aa169c1f38dc2862701a46e086ff0dfa369c2388443067a311215cc2b9062d0b16036806f01fe0774116875923aa092c9d38314854b018495f424b9cc206540418e991cda3b7402e847901ca02ec3a788490f12)))) (q (q (ReplayFast.packedGroup 6 0x1ba2478c30f10d31b64376444b93262274513886900fe32fc22588f11b1e0ccc19788c512d6076c18785c50b7e0de43ea83748897264c65f83d10896283c332870714da1af427989c68897264c65f808701023114383864d0cce26b45108a1d073a112a6c7c08701020214510865b055e09bc3c785491b1d32fe2b48ad9138d311644e8a270d661ba21e8c3d114da271c1e08a0f1b56264a620c6331b2129b64f18083010e31044f3444f9b46139a1e8c9ad07a2113c2b38c44889712945368c670895113e1ca8081010e26b465f844f0fc6152404380851b210f464d68395010e02044e3856307a232fc22743d18106021c3f192211b350f1e1e3801f07a136ae3108a209b5303b40564da7809e117c1c483c89b4b1b0c2f64da38c7a10ba6d0c7190e0d310651088090c66021c0428d8e95b3154c62089fb15b215ac40389ad13c61fd41cd8d9d89a21392620c083010e31046cdc9e713c531064f18805102e14442a985791882165a6ccc5790aaa16626cbc65114d936465108d8f943a328e3278ca29b1b0cf419246478caa10742a486469b171b842864cbf8cb22882617c33f05c92f6620d86330c912b762a4878e913b22744f1493b878217b244ec89d0ab6155c65f489d8106020444e86f5127605dc5ec493b8ed6020c4f18087244215444f389c7099e30bc4fd8ad915ba288244ecd8b113a2314196893a9b17278c3648083010e020420e842f244218ec4f38177197d2f66462889d93c604744e3889d0a362f6265fc8c5023a271a651c66f0c8d322e3fa87a498e71c740ed837498db18ec2174c678a921f8a62cc8170b2d30be61785211139315e1dd9218988b04744624c2f985e278a621c993188312a45104c358ba200d2617c6cf0106021c2bc8aaf0a9d30a62bc854e981f2f644f14bfb8c7a210c9134bd98106021c4f384d1100e2f163fa84e2977b1b3c9134bb5a70e138c353922696fb129c32c844c96bf17442e78034959315845644b578a9210725a0c49b0b2d2c1628984e293cf155c4f341d9a7360d720e9c1d903a6033a577d38723592b96158826e95c319343834add8c56187c4c98a0f0a6e493256cc083010e154c2b489e313ce271a56ad30d0ed529b6043808514d909c610582709593020c0408331037e05d2557c80714e34e1c9134a6d8b921922533c71d0e0d279e268855092e7021c242870a928f15cc0eb80cf0112061a4a0c04f015524fe61b9365071207a249bc93f032624da49fc93f1ffe066c83c493f833206540ce9004926f065c0ca903e92531d0c3e74635834a03dc31a412f80b61d4c901812e91b300ec1f283d510b705a4039485790aa455c1fc915090ab0f941f7915290a73fe42fe8ff290a3010c055484f89221a122e1c66708e516f62e187030b7921360d381349097067c424c17b02b9211e06c803f0892027a420c1a106ce079a41cc5b30e0d20de0d181e68817102c03e483581f20b02419c5d70d8d20b625d807890474adc0c0804b0502208a413c08505324a6a411c18523b620740f140bb8176459a40ec3710e0d206e26a84f28f130a043c4481386da1c1a408c2c905b5203e07c82c2901711f4385480181d60b0a3ffc5ab03cd1ff601b83f708921fde03987efa75e02723f2c1af02691f86915835a8fb300648f947d78ade1c1a3eac1b10d451f460d891fa8f9b048408382da8f9714b426a92488f8f165425647c386fa0f4a3e0c76707991ed62b184328ee700dc06987728f67112404e47b181e647ca3d7c59503911eb694b93168f5703041a8446785061c1a0c2c0ed030a119c05547a1a61a10723cfc03307951e660fc82188f2f1c2c94a47938e164de23c8c04723e51e2e1be83d4837b02ac0de81e48f1311a40564783835a4a123c0c6f908651df632b84208eeb03b423280ac8ee7026c3a4824c8edb10cc3b4c6f906b91d9e1c6838b0d8d1d960cb870a8ec710bc33d85968ec303f4097417d809606040be43058dc20bfa17ec2fd0d720c123aec197251d06ce04081b28eb302149d4475781be39fa3aac47d27e519c614e86708ea7120c96747518ae2483a095c18d02551d3e04093f48e9b01a48eb407380b201ca2efc6cb0bbd027e040809e849b021412641578106055a0adc08302b50f5e02f83d687ab017c1ea409b8102026a213c087084d0f4e02f83d287b7017c1ed43d980be0f62097c05b025d04b602d812c884b021c2124429810e10a204ec0810139028604080a089cf1b3427344e58d9a1392271c6cd09c5094604282508857021c21544e18d9a1382127c085049d1cae420879e8e4b21043b04421909e1082391c84f0f211c7e427876c802b20e400a470d90721ff2385c84726d11c2642387d68df31f0c3e046e58f861eaa349c7c30f2d1a063e187748cf7207440d4641903a202a31ec81d0fed18ee40e87728c6720cc41345fb90661f922a4c85b104515163da88008a871ed43f745418f6a1f2a258c82d102110fe41687fe887320b43be435990920d6221bc8490f8d10ce42b86f8885f215437c4421909a1be220ec84b0df1106e42986f8870f214437c40158e4600521acc71f0029080636c8200868f03dc8f540b1811202c2056c089015908960328224863f023c2194319811e10da114c0650451089e0328226845701941154257811a095a09ac063026901f6030807c8157) (q (ReplayFast.packedGroup 6 0x23221a0c32b0d92376c458811d12161574217863d10f21574703891081270dbc0498911029e05942c580c5017a022c2a98878812737241b786370d621b242b0832b0126197c210883d239210cc37282c7068a0c8c0a7888e81271b4c2b0858b06561b24047808900fe02340458873085e108433d883d2392489c28e88ad058e15841228dbf20ce40947ea912d06860d040498167251e11e4241859a915b143c0b28089011628044cb84d513ee49244d98fb490e7023c044864d0cc219547098873139615bc1e0847290e7162c06380c50116277c2c4814f0af241d2358c6370a26158419586c90d6218b449046b1a35a20f46f084208c730cac3648843085e46b46ed463786de379446b887311ce23ac4568565065a0b1c369863711de1c7431c88e711ca38a4718463991de1594196856b15c238aa31bc6c9011e02342899227107a108471786b111e618dc31c912c91d71b4c48388ef1c5e144c2ae9227107a238e3f984e290e70dbc6e488eb011e02240458873023a22b40a78fb520de3ff426a8e1f0a56231483985230276238c7889249080e239422190709c3f22b443980c5017a022c477855383c206ec827436f861e154c1b78e1f0c5a23da718c32d0aca38ae475814f0d9238aa717c4d111d538ae21986e526bd38a632988f29c3f18b470f4e27811202346f5c6651bd5387e044808d1c3e19949974e238c5a387a710c53709e5387e3138a1686df0c3c2a9836f1c2d241e044808b120d386636e85089c2f18b44a54e05a24a09a47eb49b3813226ca3ecc0bd0fb129c65388386976b099412e8fde86df3724187855306de2ed4702814f0c5a27ba702c62d119d2ed670c8bb51c2e0b647024e1984b602f4044808d01163ec416c905304d20b048324e178112022c132825d1f65382e7e38261216d3796062808f06aa01725dac25b1b8d27de6f288c886df0224045836f120f15b40ed818686df02f400c91f30056089419580c7018a0084047808b120e221c2b9894705b20dac1b2836f023a0174383864d0cc6382c4d48917176a27da705c02b044a242c4e18bb58416382a4d4c55d13512bbe1c393871779241e483866106561b2408e888b1352225448b851b15de0e1a4d4c6c90a2610bc1c3863d1769222e364888b121626fc71e91c8920f158c2af811d137d221e19586c9110e241c4d491c9270e384c1c3855d023a268a709c6551365382e0468e0a9c1f107c3214e0b9c0a382c18e90a71e6608d485b4e0ba166404c16f90a09c13107c2a54e078a2a37ce26884e28aa737244a88df30aa6234c700c14f13e9371601480190241154e16c8e0111f637142a985710ae615b44eb89b913ea28343668e0709a2138c28a88a89c0f19841958da29b8b380447d832b011e0224045818706ca0dbc0ed88a900ba283408e870713ae1934366855d0a2a37144fa4e05811202340458fad20a6098482a4e0181120234045828505160dac6fdc705030d37ce16c8df31bf600ac11280bd01120064046808b115247cc7008fad20ae3fec8298f0b04c20d8c1b2813720993806046808b146a0914787823120b137ee49388fb068a02f40448019011a022c4548dfb1bff0a243328dfd9436188c51d4dfb86c60dac7ff91f320a204dc7894df982460b926fbc08d01160c9c70787a09beb18cc3d34df3868a249a6f8c099134d37be1a289109bdb0a2405e82c29bd708541454de9848a2d5e5ab86449bcf21643894dbf865636fa6f2c14f13d537866f08a2d0cb623ca6f0c64f0caa23da397c72f10bd377639787a49bb7195448d4dd9899611c26e9c5790a99373e01b8073275e1d3a500c9cb0a2628026e5c08d011641cc897831d22d5372601480c50269371e05e82c09b8b13445e2cbc5070d370e6d184e09b8307f41134dbf8caa091420e930d0641081610182050d8d10ae240838107b639542154dbd81ea0dac15e4dbb81ae03847724db981d609dc0564db7835205726dac1a3019d36ce07a8db1834a033a6d7c6250c3e33ca6d6c6130c3218346764dab865e0d724d5c0630a15177e2e485de92ff01543e0439b873625fc1cf89aa87370e841cd898c9b2336441884d9b865e0ac48e64d918346364242dc85b07a5364636c81e712e714cc90d45458a4e0b9e2a2873e85c30b8435482e684a300dc221809c8027151c212400b890a18fc14d80d9088602743a087870e12109c214800b002625cc0a882509b1f19ec2174d8d88d236a2087c10f249532fe02a8034988b174c621c6df0d8d310624485f307a9303e3208863101218cc337864315b31a943884a6d8a5614c41e44a2781d602b2510c2450cde44e250ec37503061c1a4fdc9fb06f1283e24b868893f71f542e249e38b32271e33d8862935b1fd442f49938e361c1a4b5c56914cd23162b484f2913b1b3c39945fb8cde1c4a1e8c8c513f6227451387190bf605541e848c593c6020c04380850aaa30a46208808903713cc36085e68bf7278c2fd89fb0af2143c2aa8087010630a440288170b2e22745138535188517ee44e8533144d11361948d8c889703b426443d1913a289c225871913f60f444e3855d1326144460743d188961c0c1e8881a8897264c04180870102112c4fd896b0aa62b644e3856f0ae226b446289e3094630a4404880d0bf61a0422686f502ed25ae1e8889d144e29b44e384f30d6e) (ReplayFast.packedGroup 6 0x224479281e103ce0d947bc867102f63c52448c3dd0de20fa40308f8f0a7e12a444881bb023a232a480c667014e11d2431c381084920567288f6e8de3391c378850f10c6395c29a852f1ca6240472c89891c5e260c72d8815235e38dc9164e598802396472fc06107d23dba72cc2d900ca01841f48f3704663d22480c0c9017e079c48289010802396272dc55d0b31396603083e91e49395e37888630a6a224444141278aaa4be2092c127024a1f72728c3eb07ee45ba494c92901390c3636d830d0681393e33287069c8f1b64187834091e308c411a8e4706d642f2378ce1f11e21bc40328239224123c637880611c3e3e72448c8910952227a378c6f110fb1c6c47846f190fa1bc411a886307fe126c0308e4f1ca204ec20a88829ca71b6c1858de49ca3032405f81e700c60b0c8044e4f8b2a04f444846f190c6126c06480bf00c601840f386f11e0a3be41f384151c5d1bc643180c9017e01840f386f11122165470f8f288de3032405f81e710fa0184378813905b23c6411782c31e3921f643180c9017e0194031806103ce21f47278efd02723c6a727c06500c604ec09e900690fb02fc16180c903ce019443e8891113e165415a90829c9b0ad41b048d986fa2362725c06500c20f9c1ff8f489c9308bc1188f669c8f018c03090191e7604dc8404e4580ca018c0308f4f204204dc8434e4380c613542844e41938a087c4844e3f901e458271ec80f22b1218e4318e399c3e26aa378c0c9017e018c71c8e3d027604f4378900a9c7b38e406480bf00c640ec09b86f1213138e606480bf1c721bc637881e69c7338e403180611c773dcc09c8f0090c7387c4314e3980c23c7a70fc0cb01921622431c5351c7214d44318061019602fc71d8e1f09963e6270fc30f1c7a04dc70f4e3d80c6412480883f11c5d38ee06480bf061e079a71ccdcb230538de19f89529c6b032c03286d71c271a1c30348639c6a38dc46b88751122143c43e833f245a218c297867b1c26222271bc0c900ca018c17e86db06820d4271ac8910a1e38d418588749c6b0c3c43e833f245a218c33d85971c6a0ad444f4e358dee38cc187887c9c670cfc9168e3186b6244e37c88649203244c0e189009c5f262444181c312a538ae05f82c29c5338a478d82331e3138a611c82412105387e0328061211208e47944e138aba165a6fbc235046242d26d2c665042a369416d4df18046005c3318def8e0e15cc0904de580ca018c16483029bb717343024dcb819602fc2654dc58e7a1f4c1f583d3001201ca4e5c37d07c20f4a021c043139536ae02492709b47033406181e69b1f117c570c389063d28860ff82249403151c0ad476183261d824fbc4db07221b1a4edc05307960f3c27784149397039c03c49bf8a6216ec4d591b283a7074c48d49b38c662022401c80302e9265626a89478dc21b1a490c04524b5246e2b685c0904b193c2bc891b0d561a9c4128642923715e43278c0f11dd245e0c3804b0159242e2e685e691e71b8428148ef8aaa15e42a548eb8cce029c14448e7875e0efc01a40b9803602e2472c33f1b55235e36c8340917b3d0c87a83e521ed222e86e90f90c7e440205dc36f0176222c1a088bd0c5a232630b8a28917b288c30d8a3a911702ec4458a230c361b6451d488b8c5a02ec31786171452265438d81548177222c1b78dc9018e031445e86d706aa02ec3168927068a28d4343866f22d902ee0158225018e023c046892101760d148958a2d0d0e18fc8b648bd81260dbc1a088bd1476189c7138a16917b18b41b78341012622c63118e271435222e1b7894b0c2e18b449e89510c731b5c1a0c71b0dd5024e049888b1c2e2542049c36f11621c7413383410126031c062808d11f628ec1aa86870c7228d2458c09311160d0416388b1141a28d44fa855511f6195412289f5065637dc0a7811d11a522c6049888b11f628341a089d7146a166e2ae86cd0b3522b62f486c305b5222e38d836f018a02f41aa82c106e521e629a886890e721cc7d4843d1f4921ce2218447208514ce06380bd09950d0e01582248683024c1b78927068224441a188b1023a14ca31bcd8f0b3114ce46b890b122e21e436685551bb60cac6d18e0686871c6c014801902ca080409043418126249c38d836f04cf14cc434409386de18dc049834104ce22c4488814f011a022c83382451235099e6e48de506de18dc049834110e60d0c445826712d6276a133c6c901120234015808b0ab6053c163832b20ce3ed47fe826708661b9419182df044a416a445c63701260dbc1a08343058e0cac364808901161934380888b0ab6053c2198df71f6a1b94130832320da0cd4447c12906e9222e1b78637012621cc1a0834313b6223c2958089110e372c291898709aa37bc9248df11fc5221e062835490e7024c1a08dc48b370b1c2cd486f8976171231cc3451441166e1a28dbe8aa71b0c10c82da8683047448389bf112a245c369873313b5024e31b80930682154c19586c9023a22f44378555239220f421086551191154e1a085530b3615742aa89bc8b37162c195859b10e6144c31c4873911619544e54639836a0cac364808f011218e433d859d093646b441e84210c9a198470986b18ae611c22cdc58b0656031c06280210116251c44386611352222a2a9c3410687031c062808d06aa1a1c46783451442))) (q (ReplayFast.packedGroup 6 0x181a1edc29710ae13ac24f80611ede3db478f83df0b6a3dc214bca0910ae13ac24f806907ba01840c8829700da3dbc7b6848707be0df47b885ad07b636ec7158eee9b771d2c06580bf00c2015c011808101aa00fc393829d098e3dac21d809d02ca059c6db8f1087b701847b7848701964f3c1ed85f10bfa1a247ba42979412215c275849f00d201846dd8df1052e3e0a715c5b31c550a5e03082b907ba0fd47c685b3052e3bcc715ce2b0e0d0a5e03083f51f1a16cc15c819107ba035401f8707019602fc0308057004a131c21d866708ae095c7c58f5b09060a5c0d9826105823d8a715c0cb017e11a42634df19412215c275806105b20f8c1198f349bdf01946e5c6dd0c0936ee01180170ad215b4090460787d2181a1cec3dd0739282642b84eb00ca01847a483e31e8d215e1fd8856938309a404f48678802464242bc4eb07e2019411c910c89d713ac24f80690aea0f74013801709de27041e682d90bd2215603188398d821ad428644eb90aa0f74275806100da127c06580bf0996372c41c485580c2215442b83f11ee1215e42a83eb1cbd21568bb80610b5310047b744eb87ba127c030806d09d61c0c6dd45a18d8a1ae4286459f8b3e3dbc1fc916e8b3f0fbc1f08f6c893f01a42ba89aa80d30f74504859f093e16a442b83eb07ca0fbc2d0885500d246048f385c480d30f741f583e507de16842d48069019602fc72b84c68b43219c8cd85a12331215624f88571412167c2d48def07de0f9403483dd019602fc032806300ae00943838dcb2336411488888550b56392c06e8291213a131c8cb818d0876199c234848104ae3fc471e913a9bdf0fbc1f58065223e08d48ae48578b3e127c4b9849f0b3e215c032911722f208c46f84dcb819602fc6f74857893e0fe4504859f1b9616842d4806907ba032c05f84c71c5638fc42b8e57a3da0b0271fc065046a443271ec0371cb138ae05f83dd0196131c504859f093e372c2d085a908c601a43834dcb8b5201a41ee80cb017e468c1fc83ff232a46847308e568b531c746e58e3f1c5616a471e4e2b9c5645541ff91569c7f1c741f583ef1c7e16a4715915c9c7f38fc8d24dcb80ca372c1f583ef046a44842d4911e9b97019411a91190b52372a6f8c2d921a9127e2cf8061093e482a6ddc027002e37c2433c027002e13c42b583c8893f167c030849f1ede0fb47b9449f87ba032c05f84c71412167c4d5849f05b210ec2d585a90b42219c1ee80bf00c6018402b80251b763e3c7848f271e763e1c0c680410e0e392c33384691f2a0b0412b8ef509023d9c73580d51cca06ca6ddc2d90b5216844338dbb23b2018479b80651e9202fc33382c1045e3d8a6ddc0bf00ca01841f08f471e6a1c1c33382c1045e3d82433c0630d7a1acc284449f88c61194229843b1412167c4d585ab093e0b64731886723b2268603089a10559219e1ab82a3051a399c0308dbb00c6015c012825710ce39a47358e6f1e6e3bec79d8f191e720634736848124d939be032806300c200f404f8747087208bc7a78f1b1dfa39b609c818d039939ae032806105220a3c79f4e6980c20194773822f1dd1399e030802504b6095c7328ee704ba3baa731c46308a628242cf89ab1cc64762732c26104d23cb2731c0c906a20172730c027002e118427883c89caf1c1c6f7c463098d167e50483dd00c2009c00b859f1bde168c2d983151f220f8c72b8f889cb309840d94def9412167c6f78e60938313bc72c49a181960184013936501650e761cd89a1073a27026f7c3dd00c2009c00b83e907c63e1417c8f9909de0f2472c85a51bdd39862cf8a0907ba0184013801705723e347c885a507ea395c7c149898aae37ca2cfca090b3e14ac4c44e4b819602fc22b84c693130f941fb839500d20f7406580bf00c626242d185b50b5a16cc824909f026e2224383839f098e198c44b498980ca262488a82d90462434a2cfca091c9616942d1806907ba009c00b859f1cae39448b8459f9412392c2d185a50b3e14ac03483dd00ca0b643838e591cc20fac8868231219d3986032910f0462434272cc027002e0f3433183c89caf13bc6f8c3cd1be20f22725c06507e245ec88c82d90462435a504c49f0de228243158a029b97019488b8e4b222925ce2008403233d12ae36c8972893f162c255849f07ba032c05f80611b96132c7c64dcb89560f7406580bf0996372a721c5cd0bd138de36086b50a1137be01180171bdd372e24f86f1019601940308f4d1b963e5c28e8e37144a17f43448f9a9b97018424f83dd0de20d24303c3e31f0912ae24f83dd0956181c6e583e50de20d2406580bf00ca132c118910e9b97032c05f8065099608c488a460787ba372c24f860707ca0b6406580bf0996434a303c4ab07ba1bc41a4849f0c0e0b646e54607819602fc26590d0895712ac1f78dcb093e0f7406580bf00ca132c88f82d904624362255c6f10956127c1ee80cb017e181a71bc51d0a22274c717c6dd1c85181e265919e8c07181c35a86029b97127c6e5849f07ba032c05f8e2f093e0f7406580bf07de132c8bb4dcb87ba1bc429f84ef1b962622717c4cb230126268bb88cb87ca45c224fc3dd0de201841f4849f1ede0ffc728834922f1127e200849e91231b3c388449f8de2127c255c51d0a3e229224fc3e900c201947a480631e0a127c25580c9017e) (q (ReplayFast.packedGroup 6 0x38ca83ac70106f1419e210941aa0af124c18f50538b9a392a828c5cd0bd5413e221869a9e73070c1b04cfd9e7233f2694c2b106c1206640c922699ff007401983c899fb33fc2af855519f933fe67f85591a51310e2e68c42955f107c5574dd389a2374a826d04d206d145e28985170a362a2a826c5150a32339a824c1eb0a0935562ae85571aa94116155835aa07f15742ab8c9ca06f2af454a851115513766044808f017a031c6ec488380ae220a812c5551a6119b62e5866d0c8929c63648a70a043079c0c34edd986e3b742864ee59dca11ca448c66f1121404e20f8824975f2ebc32986550c9e2e02808d0111ac619545cb50118c9e196c5ca4d2d9a5a19543278bb2a01340243298655170540265d886611a4938c67188712a00f193c32a8b9e9d93198c76450059da20cfc7184ffb8cde190c35287129fe71084767c7b906c134b66c4865b1761348e2ae85551a592ebe7678d230cc22eba7f8c38906313b3e32c865b16fd35f626a8ece974735f432d8657174535f66be865f175d02a602580a89a13157c2aa8d089d9f14bc7674fb397fe0cfc6534fad9f5a35542ad8b349f5b15542b08b2a899b13349134fa5996215845804aef8d922bba7cdc6dd0d8d3cde3288f369f3318ec91d4f899f122c642af8b349f13159c2b08d149eeb48d41ae4f63867e47325c2c2ab239907de0fb8256963b2e142aa8b8696372c6c2aa855b16392c6e694856116353b5e76b85029ec3197c2104f478aca3d1a052c57301493b7e1978ede83ef17440fb4f4d8aae15746a84f478aae15745914dc389a2370a79cc5570ac615746824f378caa2db277ecefd10413cd62b1841a986b17bc2f483c318693ca67188ed09e4f1b7c1814f258df24e226e1c6cd1b853c8e36e85029e3b19ac7684f0f81f20af2785c1bf0ed93c0619f835c9dfb18f427345d78722175a77cc40d009210523b4c76910c93bd61b591f300d93a06740850a9de712342654ab5837e06e455a46098dba1822772d365091a11d274cce9915f129260df8a489dc3015c4ce495380ae254a76fc33f03b13b7606681349d9b033476645ad8b5a0d8276dc145030d3b6625e80ce9daf1b042ff4ed589b600d2769d3b7244d3b4636a833f0e252c1641e87f316093b3e36c850297b3488c4f349b38c7a2082355c6ab0d3e1a8432489b30aa11aae20e8bd924421aaa766c25900664d92557c6cf0a262abc4774ecb8d821ad42814ec98772242a763c3011d8b069c085815c9d8703dc2654ec18b9a3af275fc6d90a6a140a75ec6d70bfd3aee337867919e53ae633786791add23be26888ee9d6b13743634d8b89ba04c46c54eb19aea15e46b24eaf8ca232a25fdcbfb09cd3aae15d828c8c97172c33c864a83ef07dc2f64ea999e233da753c4bb0a7a16ea751c3b90bd93a8631988610e2507660ec91ac9d3f195c2194e9d8c9e360274cc1bb14f522de02b88b69d2f015c4c14e258d96389274ac1bf19853a4e0cf81e49cdf193c3288d6a9ccf0d149af936b0e25389632885c917b138866c486571afd209e0ca88269c17037c7374df1890e37c26e2c0df1b892ed65da8e0a83df036c0f7412f833604ba2efc6510bbd38761968e66908303d442049c1807a2702703c5571c0d209633788249403065c5004c0f8c9e303a6d7c60d1b5d1ece06c87b29853155461447fd81b21ff23acc2990eb11d5607187548ea7017c3a94e1b8ad23882708c1ab1cb138360d5815c920315cc48049a1867e48b2426c10b10991e2607687888e9f034c3a745fd8e3247ba162c083010e387470d80851c224ee4706929f1c4a1aec35985fc85230584018815f019a4d940d4805c804b009412c80230192492c95e806300c208b410480fd0572009c0659365058a12044d0806504be0a440c9805d25fe4c1498d83549d231b248e44e8f83560442133c71904cd061602581848d571aac2a845fd8bfa18241e84e8d8106021c267855113b1246e0ed891a9d0746ec1374e8191e607aa73fc52d09e50036391826e80073ae4001800d10b539f60fa82289cf71b141814d9186ca364268bc4950d15177e1d085de8c43188473d86590cae345a73dc6211afa197469146218c9e194c3288d188c2b188430a862b1af533c6339866f19e139e636f85cd0bfd33d6316861719e925ce4b9920a9cef03c4161497387e225ca73ac62f0c5a33ba6d6c60b0c42187c67a4ce999de36b46744e6f87fe1654259485181ce2142735c04523e139a60d5815e9ccf156c9214e658baa00d2731c1fd04ad0446088924a9cc3068407492d29cbf01041fa85dd0751396624985889caf0b244fb42e982060ba409a4e4b8dba17fa71fc1ad06a538f61f98449007e036423d837d13961f3c96e84370fda0e9c28a84ac9c57020c07e81930fb937c6041805f032e1cb44e54dbb86fa11ec423874525ba0f4a504c0cb0d0d13862ab84d109c1219e38891b1244d215e28486c10c09181e1b0859d0b5b19ec3df44eb8b6616b4383449f83364c5a1edc2b1065e0d8214bc3fb10cd06ce3a1809a82fb111c04e405787ba032c05f8057099613ac42b806100d3181c7c183f51f19015e42b84eb093e01a4064806300c2015c0128a09052e0f6c6dd82b91f063c9478285b503363e340be847d1de600fc06c844923ce3d8c14881b304b6098412b8f5a9b7701841f18f230b6a) (ReplayFast.packedGroup 6 0x1712978c2c706452bee0da871d0ad2012457d80f30b8a14dc92d52ed810a020c7d84afb836a1c742b48afaa5d7494c2e24afb8092494c03c84090b89102e079840a948f2cbc52381c315f5474e0d791d28f5f038c3d752e983fa0892973c103272e04d2972c05102014b8ea0186888f8f0f9c3e345978712415a245c48b08fe165a96dc51b0aca29c296cc5610c6d3ce636c8f38a3ff1be41af4b818aca139a52acb830c5a2e023efc3311e011cbe3978a570a2629523c3cb8f1742145452e472f8a42146c5c3472789ba142231ac32d084115361848810890b47fc281444b80aa49ca214c4590895093e911854c849b019c8f540b58daa1cbc91640a18c6a140a005c3810902017c04381930e4e4f0405a92f50e8610949cc814f0141001e31f8295090a110c00582610012001c213824d0f1a1f7a005c44304c218fc14a80e5090a002c04f87410f0e1c24127814f08514b5e0bf815ca5ab121c4e5520f89020e041e947f787f2111c3fb41ef8b2206440f74e0d821638321b4c3690e0d406609b9018a273183444b41c781b6071c7a3d31f00e513362ae85130999379603280630d861ad41814a098dbe37924fcca0913f1280e2e68065241d27e64fc80650c0527e6501861713f13a9e2b58ea69b8b11ec6e245c3814e170a58dc6512271246e38e891a93833d1c58d493b8cc624ea3aec0d71381083e332820e824b016c09241bd81da06f2237c0830eb911b6237870508d9216e1fb803b00e504ae09b8dc507d648040958011000a216a7b0c6cb1ec1271e2cb89c70e294b4e15d80cea5a315641c352cf80a6484c09052cd856a47321e4c053079148962ad84d109c6489470e52cba596362432c8d24a597193c3298d269d5715e491640a381463aaa810c08b01124082963c33d1c614b16044808f08e54b0e0988508a57f04c418152bd8906151c431523b859e48ea95cc5cf076a179a4d3c5570ac6269a6e1c5571b85297e19e8a5ea56f06c41a844c5891a131295ac6df0c0943461a881a30352061a107c5d1041e17a2844c6e121a123be84488eea557061c08992aa84db0914136527da4fa0ab2959c243028a0c9261ecc3d18aa156461f4c3d8aaa157c61e4eb58dba3ad2955c08b00694a9e0d187ab03cd345668a8d3b0abe340a68ac55d0ac63452952cbb5224a3f5c13490b2a04302f40629020a4e7023c9394b47867e0cf45a3529b867a0c8a94ac2ad24fa0172948c0bd05794a3e07a81e6a51b20fc0c3528b848a0c82944c04924b5445e0609116a50f1d0c3d9c03f0f654a0e9108c28a4f700940c3808b24e204149a2805300ba49ce1c48034a4e300cc017924b250e0334936d36500b90e3e1c7831ea4d7251c888d23b222141161979044a4d30ca419e835ca4cf0b24182526586524d7a4a3c2c9128d498e195935ea4bb044c8e552338dbe0b3c3634bdda4662f725dbc33d176d49563308272a18b1be40e193889bef43147988df72149493664d833d18a516a61f485a8a4771b8475a504d8bd2173c2e88775822600d2166c2cb059a00d2167c2cf2099013e0278774a23f13f427b86c6a18b493491d504d85a200d2665c48f09892a1e8268a870a42332a826c51b0a262a2a433c6cf10cd2f76616834517b908c687e90c504623dca81bd04d206e447c69d524f867a0ca438a936b0649493611d822f1e85492610a828c8d63029c35848f391e6490e37086c505fd46a619e91a8a47743a46fb8f5c8007017c001521b80a6486c1e45235983e0d145e75233867e0cf45e4521b85921d9a42fc72b10bd36862b68da0820f041c75a520f8dae18128f5d1eb21d208e47ae45c38ae6170a905ccf519e6186c67d51fd867a44fa8fbc2c7043e4852719c2b51c6504360868508a3df158c8e651eb846e479e1208f42927f15b4533442da3f224fc21691fea3cb14243f285029df3105477c91f2a3c7015c47051df88c617128eec0c106a5183e3078d86a3af14c420951d18a6210321cfc3a1073d21be298886ea3930cbc36a833f0cde0ac471851c586220b6a56ecadd04dd470e1878374a383244c38947698dee0cfc3b48ed0a3631b5c8d2c7190a7a1ba28d1d1a30aae156468151a39a62158c686439f873e332225fc4bf096e033a8d0c62d1ad5466e2e586449dbb434c76e4d118ab234428cbc6dd0d8e39962e98e64a32b4d3c2ff5079865e41e276cced906b545ee3118d88a2e3136c2e98f9aa2df188c6b34efd87423bf42ef516d89b631128b3c65f0ca22ec28b0d2330fe145663378d4aa2af188c6a55155a75612b2794c7090e8126ce4d985de8b070cfc3378f2889631f6c2588582a2a70c2c8fb4b85865e2e124f1c9e30e292b6656c864491cb0cbc3c088e4a2a3188c6524f398a6a1bba694c32f1e712e9621087b91a512e8e5d1864f0caa19445d2513b8aba2c72750cea122731724322512d8aba1554697512b8aba15546954ed98f721c8c13644b5896a3b62890c7670795447e28f8cd2a22f0334262511189b6472a887c0cd0991443615a8b64a1b31ee49c450d789b60e4a62cc61b1a85238e4718c58900f201c3fa8e069e4b0cbc0e18f250865435636c830b0ddd434e2498c36a1a3136c36350cf891a30da84fc62d19a1238e26888e2a13b48842a65089900e1fd4270469b894e1a6a843c66f1da142061df85ea9a27158c68950798556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12041c0819301fa002c3ed87dd083e4b0404b815682bb04bc3ec8753005618fc49e822912da24b449c85f702ba3d1231fc12f0fb224f448c80c70d1600ac114863f26212466063868b1446246450f866f067e3e0249ec0c70d0e3b0249cc08d01163d6c4f58f148c7f17dc31f4753811202340498665051104be3ec812e82bb02340458f3f063a3c32097c12f14221d4c097815d0bee1844062802b143624e4186835112ce0cf41138f448ea704bc0ae863f0bee287c06283550ea518fe06386890c7d23fe18e892d067e23fa31fc02b0452023c7a5808d0c7e3d4c2f98a1e8ea737240158229018e02343458753140218fc2fb8919068a24f231fcf3f0c7e3d4a500cf590c7e3e023a9c02b0452023c7bd8f071e9638ec16f89188aa7135429585088857059c0e4442589de0f32097c12f1bf90d0e06380c509561622097c5530dae031c1a18e12812b064c07e83810902151c097875308561f3c3e992a91bbe48045008157084a4c5c1238249012a025c09245538dae031c05e808900320234015830d06161bac380868705863af41448552945b1c04144494b91ee28b4122894a869b3bac79682691ea9057698a815d069a28d24f5c31d1ef10d360468f5b011e3e2c31f930f1f2505760458f15011a3d6c0478f8b018e031436b834d0dd61c6434385891f2605744f5434d86160dbc01582251e92022c78a808d1eb603140148135069a3c147bc831d1b294c5650886110c2e285a989c41f13e927ae31f89eaa6233e4c2fa8f48942328443118a22a61f031c3434c358cc630d26a8c6b905b5344633185e695db157c2b38aec9a1334246888d50a6170a2c07580aaa3830cf48e09268a61348441bc5307a5421fea0b4c169241d4c160ed85bea6074a843e25301a3c2483a97ec465128124a606c920f088624a242dc0df10b52a8e69a852115454bd6289851b156d4906289851b157548ee19b91ab86524732086c10d23c909b6195826c8f3f00743cf40b1809602c288ec22524be446e16582daa22b0afc889c665042a390a876c6650bd140be2b783c109e5406691d80349f9f125c6d94007a22a446c87680071f9d400e15a8b8c9fff164c0e54f9580b2037414787da9b5301346d44f91a4da0e2402e4f478ad214ac78bc05309e539fe1a282c70641309e337864497af198c2f7486189aa39fa42cd1650bee43ca389cc27068a2f5a321c64f0e2618cc3218ffb0d3e2162389c86108361a743894735a3560cdc39a4eff9dfe08f411990e89dff42d411b90a49df716ec07b85be9def1b342b284209c7738ec88985f3223938ee2fb85f523392bee57d861b0c4e18b46bc4afb8fca360430b8d7a8fcb18442fec6231b0d14a63148d80825b0d0c0674039807201ca002c11d15f613bc2fe80051b6e04b41ab858b0fca096c29480d5007a026c3a38439039606240c5815f1e2d36de71d813d026e40ea3f2c4ef036a1c742b485c5106a00142fe84ef15f60bbc3f2823d039d1f960da871d0ef30b641bc452985b2073a177c2ef027a04dc81742ef85de3bfa0e7c1cf027a4062177c1391ecd073e79d81391df500162fe81b5025a035457d83570b16073c3bd877925921d0c3f28529023a0bbc00292951b6d0bce115822705e607fa6dbc2ef12d5001638e856909de171407c85bf091e131c21d809d000a1c1c9de931704590bbe29485fd036a15a438e84ef0b7e171424786fd02da0ddc1bc84e905dd230e01b809a85df06c41aa82ef0a11225e07e93168a531f941ab858b025a03540e7877b0e7613bc57d809107ba0eec97f858b06ae073c3bd870d036a15a496e871d0b7e17144618907030e06ac294889f236514a648384df0b160f740da871d0ad217142948897236514a630f860b0a523e3c9808f94918729143118a4a8fcb15a438e81b509de10c42e246a381fa055a2fec5690e3a06d427785bf025a2bec2fe810306121f922fec71d0ad213bc2e28ef70b7e06bc031871d0ad213bc2e285bf091e1c1c1bc84630d4636dc48388cf077617f4461861f11a53bde218805d263a02cc1bc4d9f840a09620aecf910a8e3e2a096c5690e3a06d427785bf02ca39a497a815d07ba035457d816705ce367c247816d06ae162c1bc931d1e2e3bdc0c681cd0ef64b240d893f902593bde80184031ded3c5e97e8f17026e400a6cfc1b50e3a15a46cf84ef0b7d367e0b2871d036a15a497a815d07ba2bec0b382e7091e05b41bb42e7852208220b6c70708c636da0aec16702ca2bec0da871d06ae15a42c584df09de16fc08b815d06ea0c2473487e5260603547a393051dee3ffc97f818f1b3d057608b92f5260e118c2b4871d036a13bc2df848f02ce2bec2c5815d02da36dc1bc816f05cd36de07c84c685cf0d5c187931d26062a520b7c1651b6d05762b4871d036a13bc2df81b1022e4bd4983846302ca2bec26f815d036a1c742df816701aa0d5c2c5816d02de3d1c9828ef7027a4bfc173852882df06c438e806324ee04d42fe83790a9a1f5413f89b9013223ea0b6c71d036a16fc19a864d0aea05b40b79240a60b035409c9304a60f15a438e81b509de16fc0b3816515f639a41048706a60b39b43bd870d0a494c0e97e8f46a6030e0424083d4a5ff00dc03952fd827a04e477b4f4781aa3c5c8018037031a04dc7a381cca5f7030406684c6a5eb06d438e85690a56) (ReplayFast.packedGroup 6 0x496a50dcb5f0bd518e631c8f53047e42ba50bc5cd21012846028854c941b1a9c4fe488f8612223c1b94a0787124d92500c33106522baa4fec565178927be5d98ba1094e2e0a4f5d2f51545279604784931b6107a625d81e893bf3e747cf870f1efd0fde29183f71f1d275e20f8c0f0a9d2746032896c910336dc44049c389aa40ba336c64f0cd926f633285ec936b0914163834506560c824d7c32f1ec126b66aa90251a751ac633386b0833b11f40ce870a9353117c7f849a7820a4b5a31fc63f067e0d14535480b81c6202a4d1cce91b5e36b467d496d83ea233a4b3d2dd0f15258626389450996199c53349598a9a08aa0ffc1ff044d252e02491f291ff125447f478b88f60f7c3c54945898e15ac265493d87e2310249cc0f926a524460c88910926f11fc15092e0926b036c09e80729263150c256492d87be1f0a39ac3290e69249e13a82c0923311ec3f692dd1395244623e8ae691ff018407880ce91ef063c149870a91bf021414c92e0919f1d9c65f48c981ca1a6425943d989120f62458c27d009d17e62fc850c8a47148c7c383eb2331148e1ef83e51f2d145e81b8a870a2e148c28e8a9e91470b6c44ec0510241226644c8bd5068a309244cc33f067a2f02389c713067e0cf45e14887968e2d241a28b529103426443dcf1f0276402a3c3cbd3068a308a22dc45b10251cbe397878690d735d428a8d488fb70df462047d981a6373a3c9c2990f25181e19885610c0d1d4e00883d28d371a6c11c82331e611a6e852823f1e851a2e3458eed046e3ba2345c23904823f2231fca5f14c118e611982391e7916b62d6907b04723c622d6c23f04663c6a228c33d067e2efa0a3c5ad028e11442d681471e5d18ae19f8bb68b5b08f411f82331e81114611b8f2a8677070c2d68598857b26b4270429781e201f2126c579130900b619e91aa803313547cd4007805a093414b8007011200a400c808b057a27bc3158613130e279472190511bf60eec090402d805a385c003402d849a0a5c0038021011200b400c802b067611444678e27255604746f088f70ada274419589a9140d11463168006857b093471382d905790cee1268007005200640b281211c4e097431688f712960d344da425d8cc60cea126c24d04ba001a1a6c08f0112023404580991fb23ec420f814f12890cee2b783c125890ce61dd8860852f0a5c06280bd03be047400383390676187c45189ef113a274219dc89913be22744e14339818a02f414b81df03ce0474228833b1c4e378419c80070d920d34440896112b2237c28d84d106562f12228c0c7018a023c044802d0cc647e41a8926d23b50d3614b80c5017a077c08e83391c4e06d40038de106521b241a1c4330df249a219cc339000d0cee4d389bd0ab2268a19cc93110f6227449a429781760a5c18482bd817a00648f982c1000e0234316894b1eae09048914297800e389c711425d8c5a285a126c627000d09261878638848f199c8e341578cb6366a0a5c09908a104b684881372065002e1f88296800f001c005814b025a055c36d80bd0112023418582c3145a1baa0abc12d0296031c05e801900560af4164830b05b6093410c82270d0e39e2096c3430296008406280c7017a04b411c815706a6023c046808b048e416487190df0a8e24d44b083371221091e0a58021018a031c05e812d0472055c6e4808b06a624dc02c808f011201fc123906120be3ebc82e848307e2034c14c872d241d091e0a580c506a6090411c8021018e02f409688ff058643aa0abc0c506a6023404590e5221223fc831414b861a02ea0a3c239048208fc851400b92a2002c4588a3a801700ac0ab8227000e08e451a814b048e002c4838a0d0482006404688fb0caa0914195854d06120404738811d1cf2275c2ae814682af001c11c8a350296091c0ab8a3b0dbe188c6ed8a1a848f016406380c5004202f40478089011a022c0968dc906de43e47e5905b21ee437480e80d3006e12041c08249048e38aa0a5c97d146a001c120823900b202f4047808900fe0234015815d12a2052c15e88fb048a436c89491271fa6449411383f109020e04069833b067217c496f414b817a0b0c0a5415d818a0d420a5c089011a37fa005c951146a001c11f82390056002c113822502ba37f20a3c66b147618bc4cf841b1d921cc434d89b88017234c003800b029609740a3808d05b2428212ec08f05b242aa0a5c2d92151051e003808901160fc40a38e011f5d051e12280d3006e4c4c04f8745025f4b74907400b80b2023c044807f011a022c87c8fcb20b643dc86e80d3006e051c0a584810702091c12487dc800f09741a6800b025e055c36d80070e324962003c7d90db60c340638685000e18fc38192588c7f198c34540078056089c06380bd0992001c511896d13fa26bc15a84a71ec9001e003863f1ea51a2e6ec83b92589001e046868b011e38ec044808b0bea17cc003905e8d171a2c2fa85f321c11a2e89e85f721cd18fe2fb8f92869b097400580bd05860c340ab425d801604bc0aed30f1cf1035e34386028017002c06b8e27025d055e4648a3a81af02f405d82bc8017221c0054097869a025c773825d1dd9025e13082651e5d002e097808f011201fc046808b0ea61f640ae886b124e28d44be8dc912a224e419b8f131eb23bc47bd8f5f1e06091c122824901ae)) (q (ReplayFast.packedGroup 6 0x46bc448896e92d3018c71b8969095625e24b4cdef0c2625a27cfc6c30d721afc3628a210c09206e1dd853b0dd21c04381881a9f3b1ad435b853b18ad3e661148f958ba207d42f44e759f162042294c5290c4e39d43188cec8a533e542948cfa9f2b188c73a4f8f9ab615e46b64f8b85ee287a7bdc449007e0f7c1be878b26060ea27bcc081010e3eea321c66f0c850bde023925f23e620c49088e9502021d7c7bc8047274e497c8f9883105ae0b6490886df05ee048c180870106f21eaa74ad3411cf1346637085091c6e1af4362896c991b0aac15a8bb2962b1b2c3668d40813f11e422184ad2756027a54fc34518552a6632c91aa92db422480c452380be122496f42f78a46497c17b804723e620c436f80bd03ea018408180351f2a45b2291d25f0a4621ce1858f388e5b189c68c452385b2148c92f82c924be011c8f988310dbe02f403083010e5a0414732472d808e47cc92b925f10621b7c05e81f500c229843634523808e4d0c92f804723e620c436f80f301a2030c05e875f24221ca44b683dd00c217fc39685d31cca21cc089852290e710ec439831f208211247d34523a4be011c8f988310dbe03cc06880c30ebe4844394896d07ba39e42ff81010ba61cb47bd8a9f20160c7c291858b1d2a2a6458a81b919193a5631186271d293dee3af92110e523dea396cfa901021cb2291d00b1f1e12b43f692dd0a461a647c58a9b03722c5a291d0312056148c814472da01e412c81690472002410c14a805f03161cb27c9c66703d125b602380610812001c92f88310dbe0b247ca896d02063e4a7cac6bb268617fa7c9ce37020d3e3e23d847f08f246727c5ccb70c4e330a0d9c1b30f9d3e0623f869509653dee1bc87011ef34ee41444f75892a0c7a7adc08d23f51d9604187649eb3030406684ca9eaf480c44b4f5587e245da7a5c085051e4b8272ac0f90995218e4318e55241d3d260d58493249600c49b24b839706346c3308ba69707197c32e8b829e8f459c5d386551afd33a624a8ae0945b42743b5481f99d20d723f0c1bb0a2a48923c9c6cb0cae18d234bc3370fc247da2cec52f138515ee3d1880506461abc8da4577a44630a2220cf991c3905060dd85210d92053c70e8a2d0ede1dac34093870e4a4884986881f244e05040a192450b3a1a9c35486970802037c2bd85770aa20c8c193808708821e4a79fc5131311378614780e11bc1093e2b2814f09a2093a796cf2d0ef5093e12792f09e630e3c2844f2f867e3dd2258c0830a8e120c2584f2da592225a795c4d51189141626a85049e1715847854f1b866e1db261fc33d083a4be498686a91da92ba661f856115d13abe1618284966306fc3ef4ab9838649a2552cd770a2a352a550caa10ca22a9214eceaf19590a6614e829921b929265248cad166206e455c4f1995762a040df8a4a9d2b35dc74a8b449e2b2bcc0e18b069e271ae435f86c51b3d3c361a2922c8857062c2154db581ee36d2613c64f184d09b632a826c9e0f02147ca47e58c4e1f923ffc1a50ffd218e24088629c271c74709492d88f624b2782c27b245d23fe04788fe9677022459d4efd81a64bfa214c48d08513a9e38c8ea6934706044d14efb81024bb2778c4d51e8d3bb635986bb0c0a1a0a076c0ed25f93bae16491109caf1b8472b4dbb87be36ea750c6511d413ba63278ffa9daf158c77e4ed586524a6a437c56b10dd2df62af8b7c9cf7162c89d4dd38aae374a6e1c051246d10ae06a842a912f064c44b4afd84fa49d2461c26111851f6e0d48dd08a470f8c3ed43f78d6e39ea1f9c3f30a460fbc1f383e11f090fce1fb8afd07f20fcc7c64afda3220ffc7c143f787ee464a40ac81522ed29fe08d81151cc911ae2b5866309760ee42354a49949206ec0e18afc9493292453f443d885e370c320843d0a95181e0df86069d8314bc174820090271b6429786e888c3118440949c78af2271a738c57110c1244e0df89129cb717349aa85fe9c77070c28a8e5a978b1b345e249fb8e3a15b44fd8c729c5715b490f4e238dba3b5a4fec6cd13f9385e36e84d50a05384e2b693049b6b12446da4e0186624b32489c9a112261f7a1fbc3f7233d37fe77d84c70b7537f66fe8d870cf236226fec66f0ce63612096c12d1ed52dbe328865f16dd09ce19980990ace46ec1394ccd8d961b346664df58baa09626f0c08526691096029842493af15644eb4dcfa09216fa6dbc5cd1f3536c6284810323c936be0ff83029b5b421480e81371e85366e1a7913e9b2b0c2c40843cb861e099a174c4d509e6014c1e58031071a0e242818509035e49dc09a82e900ba26526aac2c924d533a691582e2895f11ec257414180b601640a04cbf8a422ef2636c6792335310616c830297ab11ec0954bc3831a07225e0c71b23852ede1dc8bd6940f124c503444f8d9a113a5a9c01d005e04825a3c02f006633fc61a83cc963704640898e6495cf014c3e04aa3a3622482074c0e9015d2a7e9b2846c950f19bc58d4763890e16441e993070a491116246831e887b10f422287628027120c0094a6b848a19b2530c1091da9297e3228df5064126f65af8215137928b61968c6d1c39268e0748625809602aa30cc2cd24da1b1a30acd0d0cc22e62307c9a30c2a183c31286191af1183e30a8d810bb21854307472d8fb612243964a23805e006c10c4a1f808e) (q (ReplayFast.packedGroup 6 0x18ac5e5862b068a306a09bd03d1efe04dc84d480390061542467c4d5108522de56d856117bd22b645685670ac23312456cb070abe2c0a431c5131003193c67544698a8e218a212c2450e69093e14388010515074e1278c1b065e2d520d4c0c5019a06a40d1842503a611a46fd40af81d602ba001c0031eb522960018d18913f000c4b6489b8006370a448c00314fd22360018db48fb7000c3ed4889800627ea441c003143521ee00189bc90eb000c4f2486d80062d1a433c00314c1074e00181d290ab000c73248438006465a41dc0031635186600186189033000c95d48058006233a225c00308951ffe00189388fe3000c91947dd80062d7a3eac00325a5028600180a08fa3000c7e747bb800641323cdc00324e51dd60018eea8e93000c92e471580063552166c003059912fe00184be859f000c16744b5800612d2388c00318691bc600188e68da3000c6d9467d80063742339c0030fa1184e00187d48c13000c8e5457d8006473a067c003019d152e00191b2806b000c01a44d9800613621cdc33103720d82126ccfb199209341cd8ce68a27194432b8cf689170a6c38544258006033497d81d287ef070c546439f88fa12b21cece5505190e6e253919885df053c4c48c8b25e10b7e33380a70515054e195928a82a305440a987dc849f0cac1948b64849b334c1cf8cee83b306fc54541cf833e05ec0ef41b78762491a02bc03d04ca07b404d87490eb1005e00181190ee9000e0018017061e005c1338057002e1bc44fc824d0006005c38d887882c70df41d34141842a1994456412b8cc6058a065c70306f102fe38e92f2802f005c1ce40619c9e14a2010c6531c1d005e01080170a5a032c05f8061082610541db84c8819348046e240658daa0d144f14063865a093a011c32d0281008600b89f90042008c28780c9036e073c65f883d0fe6018c484890d0aba37ca031ccbf108619ec41e87f30d9e21540ec88671bde0b7c2aa8d991032122c0e080631c0e3902031c06500c6018409542df90ce1b3c032806300c226ec4f0855d099a087c33e8819038204ae811911902563d420ecc57900ca186c6e589e0839f274c0e7857913e1073e49186d513e2381c3f891af0e2a0d144a641b7802e387a064c8a5111221d48d6883d0fe63cfc4464023802e38e2010c00306120fda00bc00300420c2400b402180422474316892280430e6c29880210aea000c38e8063004603242128e37036e28dc4f889d30daa13440e7886f234626dc388885d100a152c20f8a30839f019433586730c1228920dbc51b139a184c0ec89c4819300842d580610829008e010801700c2008c2be806500c6018416c8e2905de06dc0e740238006018c030836b06c6391416c88f11e120b7c7bf40218a6226aa00bc5310a26005c44f861303b2226a00bc00300c6018401180171102076c090856900061c740648061004226fc2bec5ab0829144e001806300c2008c00b88a51102076c09084258ad20ce47178afa873b015c4ce862d1331000e0328061017e0b0c0a382d900050e6e44f862d11490a7e23d83d283b3018c71b8dee838b442c2fb918a836f01940308978804f029c012c6670519000e013839d03b2000c4528889004a15a429b8e2f067244e444d402583b2000c44480271122009403189f90a5a13544d58e37128e04742ba8875122621b2001c1d9073a22940ec8027000627e403185311c6e37bc212889a80070fdc00185130b1622440ec80c9017e0194031806103ce21d480590851e3e46b416f839b1089000e289889103b207140db8875235a20f441d87f3235e1e6c0ec88750aba009c1ee88910192018427186af06a62684768857d067e48547b5829f00064592306c19103911096309889e83b301840ec8891004e018c440853113f2070c78f8065047236b21cdc6f9046a0d7a0ecc0c9017e079c01380610a6226ac3ff8414804f0e74448806500c6018402b8ee1004e0e6c08e88b711060cc40dc8dad201621ec212890505be07621cdce971dc2015c441851b177a20f43f989891309009e013839d1dc2224406480bf1106079c0ef811d036a015c74b851b084a24141cd8edf23c50e6e1ca80251b4a0e6c33391db1201109602b806500c60bf46f28335084a0cbc4708a09102208544c8860d1319109602b806506ba1eec9c392b5244e1b444c84027804e0fde6f2806300ca0fdc0128946804f015c0318061004e263421289531102220a4a9c39d1dc2015c4828891019202fc0da81df023a018c44186d300ca3a5c28d8953244e40ec87e884505be47fa4a9c2a300ae254c155821511c110961ce8ee100ae2414369850f244e20f43f984251d2e13844c24425884a032405f852b03cd109602b890511220324031806111060d4c19f812c804f17644ba8e9712ba015c4828891019201941a9833f004e38bc4b44027804e10924aec057120a0324032806312b925d602b8905019201940318027002e137c1e6895da1ea40d416f835322c50e76729895c87370e6c1ce898292bb3ce406483531122015c4ae8065120a263419f8a0312d125764ae8057133125a642c899092bb38d402b860b1321254e03280611bed18d62ad8634912325a44fc88910af22572448c97512d238e428789530a6a22424b4c97512a614c44b44979845e25be11d8f4e912325e436792271076) (ReplayFast.packedGroup 6 0x2cdc2b28c258c4e34fa601c217142d2fbe3138d6a967b18b459e4bbd8c362b1259bc627166d29862aa8b12941329845044baba6ba414a59ec61b16792de60118b789753008c3138c0a96f3186c6084b6fa06604ec7b54a099a02159c58f49ab941226aa5afc4d11c112d761958c2296ab1b742968b4789aa36c258ecc030aba2fba086c6c502192c6e16d811905992c5e0d881ad0a152c0e5b78f371969227616d8a231139215e36e885694071b746ed44e189c2280a53fc66b1bd1138637184e113cb444c2944631943e01b2270c631023a1382318c4e10c621b8c29482cb13ca18b466385671619279631884e1160629fc3698a8d13ca29c2581c62d16f60ccc58649e580461b8c29485cd0a1e135490c92891f3e006437e89e51c8529fe3188a7e92eb199c3eb491d923a2c5c2ac8b28923b159c2ad8d0a859717344ba4069876a0b2c4ae400b801601a22d4c5a91eaa3dc2270ca3122261384318909e89c318b4011863117ca28c436985cd123a2dec5469227107a1fcc2708cc70ac629c41958c3889c334441ca84e119b52b6e56d8329065e2d8256dcb71065630aa553cb5106562f1a546ca8d19ee19545bd4a7f804629fa546c64f0cb62de253fc62d17c929862b28563162d28c6371852894130ca41978b5c93e3215430049d38cca08542f749bf9cf62c742ab8b9093770ecc6884999820e048232cc61b0cb1211601a87dd211119664228a308ca7186c32c8d830ca6347a4c6c4dd13e125e61da898c92eb0f0468848c58cca299a422c64f0cb62ea232cc64f0cb234722f0c5e11a72157c68045e18aba344a19cd2411a7214845534023908a17842b48023000e1b8419c84d50a563bc4501902f118a17341da87f11fe201744bc82eb12e9178601189bb0cca198c3268999000e17842a6862d0c36350c5628bab1a3e32ec367851b065e26da2f0c6fd0bc21c524ddc99914060b2442280230d921b84298862d0c36350c56286cf0a36489c41e93870fe6274c10a8211042e2eac4fc89bb1b0632ec32a89bf1abe0cbc9688d1e93a717bc1ca84e11abd2666422802313a61bf44cc85cd000e1c5450449d3804621144cc80231c86001c2e6911313a61c544f2c25304c618b43188cf7187209145bd49bf877212ec206499993ca39e425c8686932341444c884051c861c143808e5b0b81264672187050e02396c2df48458046001c4df8a03108a0eec53f8a36908b26fc011899914c20854316861b1ade2eac4c88309177a2b1465d90c5108926465308023137e26447c58a8c94c326fc5018023176e298255bc66524912abe30d8baa932326fc5018023000e26442878999077629fc2f585ef0d82485a4c8c023132226fc50183bb146e001c53fc52d24a2045c4e24a37800e17ac4dec5cf137926464df8023146e29fc10a862d0c3635bc5d586cf155e0c245628cbb05560cbc4c84aaf80462a36501821704220b2400386e1060604c44e286fd13f129fe51b89bf0a9a29fc316861b028e35bc65d8ac52532070c2d64a7f804626fc5018a8d077e28dc2a68a7f0592199410790ed13f21ad40818306951b008c51b854d0bde199453fc2bf028d28de4df8831137e28dc0118811061229fc107822694ff280c5db8baf15de18b430d8c6f065232ea530c62d0c36360c68f8d431ade2abc6af4a378c5a186c6a1855d1add28c66c18655175528962e88226940718c43718cf50c3633ca4dfc023140626fc4f2c5cd0dbe001c6ed822305ee1bc472d8d8a85ef0bdc2f549bf8046444c01185cd0dc6001c16489bf00321bf42f389d325720f044f2831914370afc94a49bf8b9a001c29f85171412287c4df4a098b9a1b7c2f490510dfa198c90d498d8b9a0f144c64a03804628243718a031d923a542644a09892239e2501c5cd0dbe001c26186631a22390c1e083b324a6182429f85170626041a4fdc5310829207640e85c093c3278495c80070bce1b0435d86b5113527e600386f10fba179a4ddc309020626ea4f8c6e1258527ae52381b9037e2ada4f2c54d022e18224f0c0070bde17a41e287dc93a7287c94485ee939b040c30449c58c12173c38a49bf86261c524dec5d112b926ee1818f95044d26de2b18a7093572db41958c24934314b44cec4d51d01266630d89ea9323070c769498d89b21fc217bc2f7082126161978b5a92bb047c4ae43f787ee337a4c1c5570aba31524bccf17124201b43f84553898247ca011c62700450586082816080471b8c57d86e30a5218b43708023000e2b046ac86cf0e6634fc2b488611de2154c1d68131006a21544b648a591462d4c09888a492eb3bb430042738cc209ca4aec117006913361559380804746843718afb0c5a008c37180070dbe14a44ae8d3f099a32dc184883b12ea17fc9a6806c899b133456049758592001c08c883b129a25b611192b4899b070c36784cd0af235624aec6df000e13542968e191e4622440999194804746844ae862d18d2158456080231ab125a632d82b1005925763168b3692a70cc477b494d90ce3e6a49cc4db1085248e0828120923b146c549457b865a0d147558579029e15ec42e40058a560014795490989aa15a4484490d8a563caa484c52b1b9d00160b9800502ed24162b585c491e3029c2b98186824f15e409348e78e3a4d9a444c1db120e222470948e18a26218e4318cec8c57)))) (q (q (ReplayFast.packedGroup 6 0xba61b7830f06120b543cf8d8306ca481c174853f023e045c0a38225045600cc93688ce85d30c241878db30f3e360c903836505aa0dbc26a8117023e0ba43ee896f1f2235ba4b7c4f30e0a17b2174c11f022e0b541b7830905d208ac0a342e98dba233c37f82e88f3f0b541b7830f06121c0437d87030f3e14fc1a48117023e220c294479f89861e7c28b92cf0bde09364b7824c8f3f135408b811f09e6210c3cf87dd0bd11e7e3cf8aba9b070c3c6da8d830a7d36d618783091b0636ce28b8b53044a08d26c1c11f022e13541bb82d506de49f46b7c8431ad70bcc0a34a958a9a0d520d4c1b1035128c6549862d1529093651884c3049925be4b783f507f63e5a673ccfb1992129c6734d698ae215cc1e34a8595262a142538a8a957708a40a34a97823e220a254c20b04e512962548abb094a2a5a68fcd1f1e853556005920a9aa31bf42f34d4fa5ee4d8a6a1c3b512b92a6e75d8ea88953128c2548a9a876313c41d88dd912b91ade2b7847287271adc1c94c55a1fa04ec80e459f8b3e3152691cd230bea17dc8be4d23a1ee17cc8804d1fa1ee0fac87d4d1d861e1c6c1bc496fa33210047c34341861e35441a0423592de392479d8235217925be877896f215934660298998898b014c1e6445588aa1312689c05103f21b1c44d85cf043134068528fcb04ca437267bd14322820f947ae4cf588ea30da675c031003e0482299c4c30a661c42669c44b071208441e64c69a4fa0dca0b6c71d06d605b424785be86df0c241b748cb9bfa18e240ac81518d2232c7b84cc78782130a3ebc6630fad331623187d6997f174c2ea895c98ab31548b94cb5848a2e3a645c5650aae2caa637c4a31a4d31a672883df1ed9316616d805123e1315e11d90f085df0cb41774b379bfa2cda62acf7307ca45e2100c71b040130d6697855b163d157e2af85590ace2c8a589c55b0ab22c4a597cb2f0ab6353a615cc4510aa1fc2612c08d011237b25aec6571ad10a2e0468089051526165ae83291309138e271912b0aae353219bc3372715305606f8072859b08547138da505b60ebc1df82cc97f70ecc1664711937618243884b5d96ba2daa43dc3bb10f52fc60dd8b6a97df173400c4bd5940a2b244664bbd83722be25d4c53f23c92de635c810d8a7e043208dd3ad004d045608d81150fb92cf611a913e966f1a0c8c24b2d8d72043258ace27160b199408c87ba95ff24ec12e89bc94c329845884af995fe070c599487b822e047c43d4ab59c4e199495c820f12b920f641e8ab51d3232a23fbc0d30fed1dd635e877481cb03947c045058a561412461c0d3118521b6015886c8f8f038c3e3498381c6260a557c0db17a91c464dd8710954f1c747154a7f8dfe49ea4ddc5cf137529c60418f788d931b2458a4a458dfa289e12c828a941b1b6476049b78d3a2832451c2c91145025604380948143031c05047f7807e1fda3bac6c10ee921b600e886c91ef038447b480b8322202a3e3c47b0f8d260e0c88ffe90f7389c43d47498e922c6a14eca490ca220f455a8e99053920f657c8a4503862cb23d8c3ab03d11cb63b38053079d1b4e08f91208d9f1b1c3b384e90791189e26a8ef1022e210a2edcc050aba2fc2290ca070a19146e265846c89c326fc2708f4d048a260a270c4e1048a31242aa8c4a89c744ac69944e19a4634da17bc4e10bb6138c17b86270cca08542f78395077618b45bc8c59177a1b4c28d85208c4f138c88982f78bb60bdc313832b0c5a483217bc4e109c6289c011862d09c2138c2ed82f706722a9c36986cf042241441ca8521171a0cac62846cf8046188427144d988261ec420642f798063b242e68007077628dc10884d905ee257232cc7292611189e3168aae85ef0bdc1c9455383b615b408281868a431bdc5fd44e38a4218b427085db0dee30ac01186e315f61b3c29886dd16aa309428d9227107a1fcc27184e7099e0e548f291d123ae006c2a945218a4218b45d445218dc62bec270862d18562fbc2908e91107a189c0118b551a7e3564329c7f313110bde2e690cf186e0bdc24a86028c43089450145db8c5a176a2f0c0070776386c51b811709ae18222edc5db023a178230dca2b1b2e28522f0c5e1184a2ea4615861b17de15747488627160a13446ac461b8bb630ac28d86e315f6138400385310c3612ec77c93411076392a30dcba90da618844db872c8bc3138430d8ec90cb20ce42f08653222629c401186c90d4a1b4c60a8b51178e29fc8294a278a62414c5d593411df127e613e8a268cb3008c270861b0b9a176c00386e318063e7c32c91c50422044c4fc86fd129919662ed81db0e3a138430d86590dba264230dcc5916f22ef4369851b0bb61384003865314e2158c30d83b91a222edc2e787488cb315b459b8a6712161acc72d8658966f444c2f281db0ef20b0407880f90821196648d84051c25186e30d8d1e8bb7176c32c84e114970eec51b8211042e001c504c4d90a5a315c2e7895c8cb3176c32984e10d9e19645258b1f167a146c7648a0914e1196636785db0ca62cdc32c92db18b119662ed80230cb12cde2ed8023177a19665018b530449194e2708b370ca6196410a8bb6966f3b248898bae8bb7176c3718afb09c2008c5aa47338a5a385a2edcb37184a30ac28d8ba90da646b4399883d0fe6139c53885db1ab130ae3138ac0966f) (q (ReplayFast.packedGroup 6 0x5b400c8093023a235c05dc53f0625024e00c816d0126050408e821502261994713857d05b61ae45d48993030602ea0e5cb1b041a005a049c16d11ae024c00c816d02821d242be80310a66006408e853f1ade00c436e8ba8828305b446b852882570cac3d0926281772f043c1850d0362097a00cc16d0176099c00c86bf05b60ec40b680190d7e0b6c02880bb0e3a099c6a78253044231a413185290422364c6e3836f05220b1417386b30d7a162c15c812b23e217e2095c05f06ae092c22d80d502ce1a1c0e583170eee1224245401981761c740b6812b0a9a05041bc80190dc20b248dc821503aa228c62c84dd0bf10756369890c803302ec0b6812b0dc20b24508854d03aa0c0c0fa8231044e173400c8998846304ac2a686e102da0b2405d81d525ca0c0a0eac54d0dc20b245088c5909aa24344ca81f90bc608620a0c12b0dc20b242a680bb0e3a05b40a0836703aa08c4447890d237208543694141825602ec38e816d06ea0d2c0a082318dc20b24508854d1146266462c8029060620c42e68839046216143ea41418a5615a4486814123be1c1a095c16d0176099c11a812b07630854294412b82da04ac11a925f23d50dbe6a1890c825708d402882d7012602ec0b6830f02562aec41a836f0bca25ac967436f84ce3552187c2670a5108d60b682db0d721b14510869a828314ac2b484c6817705b403680ba821b1bfc37e805d1f2233d205dc16d11ae02ec2a6810d042a050433386e1059228440b6836f0f8208d4044830f1bb10dbe05d854d021a085410681410cce0b240b6856f132a0ec49628cbf0bae1adc97b822723d5043605d8a110a9a05040b686e105920dbc62c810d13310dbe26a811703f2344c12e821886db022404780bd018e146a187c08f017a031c4a2846c84630b2444e410d8a7e38da05dc0bb046204341878e7d02da14a410a853f241625cc8f58d931ca90c3e05d816d16f20b6a118c0931c4e14a2086c0bb02da043416d805116a608c2086c6dd021908c636e88670a7e36c205dc1410176045c38885288283050418684c3061e08c4905430f828228440b6830f0592130c4ca8cbf0462261c4cb899b1302404c4c5430f824200a411a414182da235c0a0425f86aa2f02126c26513dd08c60058a0f12e505061188141098614fc96783f3241508c6187824d0b9a08c402882d7042208546e3894c84631b740b682db0d8a28840a0853f0a2e08c2126c24d02830db4187816d022e14a40a08dc704be0b5c0348a9684bf05046e3825f05b50db61b682d70c4d0db60b6911d0d350c3e0b6911d23d5097e261860f0c120ed46aa4235859214fc452422d951215e4545416d861205b411a86fd06de0c3c0ed83cd06da0d8c02e81f30572118448d82f9070613ec2c38585085a3d2423d822d16760824338825e88c31bfc35986bd0b4649fc286884d030d0db61b688e688b7062c0c6820924de08b21e6c6ff0d661bec35e85c508c212dc02e868706c64cdc156430f846a05b41878313023a14fa189c11d0a2e0c4a1b7c23506121af4359845b00ba0d8c1b6c2ad26964cda11ac36f079a08d40b681130e210ba608e853f07e508d60b6836f046a0dac1b683cd05d215b472784c7106a220a174c30f06de05b417484c30226047408c82d506920f2449c8d6e9107246c27a84f90226046416a87dd0d8d16fe10a8b14898f17142df80f9091e131a11ac16d06120f341748235023a24fc67f82250bca051a11ac2e9079a0dbc187823505a6085c10885e3129a1f5e90582f70b8318bc30e8d86846b0c3c0b683cd023a14fc184836f05d2145c08e8cff2426046416a87dd129a08a411a42e982da0f341b7811302320b64441416d861e0c24174836b06da0d8c0b686bd0d661bfc02e845b08c214a43eb8a0708a60f042e0853e8faf1aec6a8479f87c60aca230d1e50062121222dcedd00620c620b6c2e9061e0c240b687d708c2116c1e6921d0cc604ac29f82d90f3d116e22e845a88c3118c23047d782da0ba41b6836f061e0f3438889bb02561f5c5eb8d1109ba14fc97b86b51c6e121423691d31d9505b60b68a0f119d232e34182f71195283e27792ce919f0f344e982e9079a283c108836f05a6085c467830f106a3552507c3cd02da0ba41b6836b06de0c3c18485eb20a217bc6e185d10b9e08ac382895d0a7e002c2e08a9b141e18e26dac6cb095105b61b7830f079a05b46da82d3042e08444678d6e9b6b05b46da83cd06120b549678bef04561a0c4b98a9b0c7105b66da83cd05d20c240b687050f3e085441a479f8f3e17a26dacdcb07e60dbc18483cd1b6a0b4c1088217119e0c3c9054dcb86120f346da82151b8720d41744db58f3e17aa0b6c16d098536ce199809924a90ba616c82e89b0708dc12f4d6b9ece08dc7a74abb8422233e2e6894c849b14fc28b84c30499189e5f78528849b0f1c12642e985d20f34313812b0cc62bfc35e86b30d7617b41e181210206148494a4627879a0ba418486270a562d4c96790511575189e16a83cd05d20dbc18783091ad607ac71b85eb0bd2233c96786fd0c4e35be4b9920a9ad70ba41e682d50e3a0dbc1bb931d1c6e17ac2f492cf0dfa13543138d6a919f0d1c28542e986de0c3c17483cd15fe14fc5a9866317ae0ecc1e18035020638dc2f4479f8d821ad46d843cd861e14a21b2c0310799) (ReplayFast.packedGroup 6 0x1d7c0da92e9050a291c5de823504cb1d442ee823d228d08d65da8265226e44d411a8fd699634dec9cb8cb1196a32fe866875302720bc480b4cb5847a453c09c902706164a12658d37b06161d4c119823d21d532b611990ea992f325c29a8920992f0c2c9bd822b25ce0c4c09c901f046e409a645d2090a152ef638d8376948f432c85990c91f8e431c5da8dba8ea71d4c86649eb948e27ac0dd8caa95f32be40dd8bbc98df1c04634c2d91c852ef65de8cae81d338b40748dd698a314c47094c3f8d9a3cd261ac98f0cc63a8a60fc34f00b9307652e824514e92fee36e8db0850736a414191d897af11248f0878a8ea704e409e901725ce3cca377c6d90ddd12be1ef84ae890f4a5c95084870ea6127a2e9c5d314a20ad41558a5a96cf2f5c15a82af16cd2f5e5c682ab1931174e15782ab150104de2e98136979b2f347af823f216d219e1558866979b08f41208f32978f164c545436580360d925e0c9f7063d2ee6317861d0c5235e25d4d0cd047e3dfa5bccda31d8528d633191b693033c540dd81b918fd08c636d823092fb3f9c77783e51fc91d465b692391735032e3a880ca92a343dc24390fe89b34a44046897d12a223ec1aa833d13010d561aa8a3485ff47cc7c5925705fd12d6028821115361c520ebc4f724de075c39684d883af075c8f984b496df0aac9184b35842a204254dc6c10d76173c37082cf153600d2471c57911c52cce6cc8989a45226222afc6e10abd2c6e36d87190dd52c6629589c295a737f45694a618b962d5a477c57919a90f0e1d983c3059d1ac66bb855d1a95106648086b1072a106447749b3995e157464c44b7896e130a2afc2d1257d13965548d3b03762c8226bcba114ba06ec56b4379936613921a5c34b1aee31bc67d4205840a0de20ecc55f14c2135c0ec4a7d8dc221541118a7c897b40fc25e4b15992e15746564a7fa606058a144c08d01120a22362c6c5113d12f66488555192507a6053866700321c748dc81db14fe07a2052c4bd01492c4e0a78dd295db1f2c00c4ae995d215542ad8b3295d3354c2b08b289327264c51344e587421392569c57520cd12a615784a894c3157c5304abd85923e7a26bc555162506de26b81b690373e7440d41518106054240ec71d10391106196844090070ca461f44b18ab6200a0cbc19709612446071891093d70d5c4f54abba68a061a552c2af04e5108e21182ac953704c46d7409f81b2027a54bc6611a15264e0258992950b1aec2f64a498cf229221b1c05d06c601b248bc1db0ada245a53ec94d0d8a1432503c3bb20a127e6332828c937706ac067499fa18643cc117913e932f1b84363850905da01724c9c25906f1263e2e785d1002d262e2988aa6930f2bb45744981855644924b5c23921dd2586060910e928b1d9c41949399cde35ca25ac4b50829235e9d38414919f023404480bd1d5d13e627c8920914b188c5a248a38cc617a244ec04923ea4baa447c3311e1520e66468cc3191a20e2441cd1b1ab6107c6bf4867865e3b62419c1f9106519168ab8d4087e749e421086cd0d3e35241f98644809b01344fc47e1967235b46ad8d410fc22b0a41cc2af16e520d663b862318d51f563ea8b2b0ab22c623eac5670ab634323d0c2291cfa446a3c3c2db041a257227cd3a709f247ca222c4bb08891b4e3698b01065a30b2388ce210ca23a72239c9f708e51bb659f85671a4102ee05d8d26898f131c6bf46d386620ca45784607894e181a367c2d50d9d12962528a848d6f012c09045f9838617e2338cc350aca155c594465d98c6157462846279846157460f461fa25a354c2ab8d388bf306e456945f58cba10ca228c4510f0d0b9e17385f503862cd22faca8305ce2c022f9c33d067e2f1a2ebc0a707563e4a2e9c5d3027a04e478145d39e4204ec806457d89de146a2a9cacb0cde2b3212fc25f1499116e245845a8a3733ac26244f98982171227ac4f5068a0cfc60e44f597720cf45e644c798d609145d344bf87862fea25bcef308e5088678f82212125099689990c704ca3faa245c32b065e30b2230ca83065229d222dcb6306522dca1f9cd49196a314a1e6c5f50be6440a1c9c5d3072617fa1d8ccc3065231da1bcd30b050d0dd66458d310ab62c821b7d235067a0cfc5dd435591f609144a8434ba34e339a189d14f046e441a174cb6f22d50b9e0dd81b91961097e55e81bf150508d62ee8f7a84631c64376422187ca42520ecc5611a0907560ec8a76835327ac53e416d8a5a0eb42094141830211ca063c6cb0d9a34fa05fcaa5159902ee1d08d4a80c31c0c1b8818680572ecc6c48c771aee30642cd8d4a803324840b6801900c21534508802b03b6241c2b680bf18e60d2c94680eb13f2033c25f8585123500ae0308019023a00ac18680ba812713dc181402b80c215343708019023a0b24508802b042a1f0404980bd018e258418682e90281024e03082c9003205b42a6802b042a072c8b6830d0c1d00ae00c8061022615340158007138900ae0308a110a9a024c01582188283267c4cd861f131d024e0308a1105921b8400c816d0226153468981010d820c0c88f923d0a51018600c816d0126076c44480bf18e601841aa85871236118405940618032024c0b68c730e3a099c2b6893f0352018448380bf18e6222416080f901d6246c2a984f509f22a5416b8d128127))) (q (ReplayFast.packedGroup 6 0xbdc0574643848a0c82057ce471a2a1ac400c8617015e3b243118642864319bc37986f70642297c37286a510ca17ea376cc4f0aba3182375cd470aba35ca35fcbbb0aba2efa321cd410aba35b230fcbcf0aba2f4a2fec345067e189a271c9bf0c3e27042df862309c517262e486f30dee3a843548a5e8bef1afc359830b1b2a0bfc03645e18dae1ba22cdcaf91e3106a64f581a8859f0b3c182441f8d76085487640b18162375a136c26d18e10bbe20f864284db02bc65e8a29067a09b410382ef167e166c5d6820b1af604744c78d450d9a361c0ab8563114634822cdcafb05de16fc59f42ef82ca0bbc37685e10f7217dc5d68d870b361e4c6bd45f78bc21ee439182ef1a4202bc65e83290556198404c826f048a36122f0c0af197a0cf4194938b1b0d0bbe57d82ef0b362eb2177c26d040e02bc65e8329099a082c3dc8d7b15fe351477b86551b0909b613682ef167e2bec2cdc0af197a0cf41948d8727161ee455a8d450bc23bda177c2ef04db2eb40578cbd055613343dc872304da3612254ce89235502be0578c7086bf06ec1af40af9b0e02bc57d859b09522cfc397832d0dd6304c2fb85e18c9e36122cdc6cd156a3512254c0af05df16fc57d40e98aaa271a057cd870bc235c42fe8d21175a166c59f809905de006456382af037612a46bd83bb0f1603a49e580af263237323c5caa5040e28da254c6cb095117f62fe82ef0ea70f04331811713c117f66c386231af517de36a83451bfa379a2f0c0190bfa35ec2f082ef9a8a1bac60986d50b362cfc5d68c71058e0d145638d6105de053c2fb9263027237722fbc14f1c3a2b54931459b975a166c1958c708b372eb42cd85f71a421bac08e8d450ac61b343308c130daa1d4c5698e128ea7166c3a3c5310031166e6b88bad0dd6304c6c28c710b3604746a242bd857a3aaa397c55b1ac11bae6fe854d06121a5c6c28c710dd62eb4122868322611bae10a8afa8d2f4a8c2a64605867a219a2fbc1db0e3a21bc00c410d86fe111c0098f29013902ce67e8b8f173227bc4718ba08087043400f8043006200cc2fb80b30f361e7c15c45f7803e010c2fb8d83055917de0198224821b007c021803305c21aec35982251dda0c5c3008cf08087010c03c80c301e6498408642e185c20bdc67d42e18bee2c3400c8c8509560b8467245f7823a17da170c60505c233b43658513111d17de2558ce519a2157400c84ab19ca2a4c64281c30c0a0b8467686cb187217dc289876c8bef0ca42fb460598720cf42fb42e185c22a4a2fbc0191909177636b86ea85c317745f28019190a30e41a7832905c20a8c15f8697042a19947218cf285c3006464285dd17ca0cfc170913f05562dec10a86651c861e844cf45dd803232141708b3516f60afc1558c3908ea33940e1908d254e47f226bc6d505c6217c916435f8a2a2cca170c99b06161b6426b87010df61b9c17085cd1c86242c16982111d6a2012170c92117ca33cc16c821f1f3200646428be5067e2a4c1af82e1220e0ea4877435f869e3d1411d90a685c317749f282e106a63d12170c13b027a0b84915835e8bbb43ac7a0813b1c7e406a26bc30b17ca1b5400c8c85067e1b6454986e9102612ac2878cd119ca070c2ae89e30af2336a23ac30b04cd0f561a28a5e86370c6c47543a9a3ba0b0a134cb6f196e0abc5b6423985562e5a11acc87067a30ea117c019062101d603a8241047243aa03acf5f046e3d1201ec03d046e08f403a80e105460f543af82a501e608bc34c82d91f8e431c85384492192291c2578dc10fda17c44b3422fa1963e2c88240759b5600f41ea8075047a08dc65f90a680eb0b641ea40498ece226a01ec07507aa00f4117804923e603c45da82f121d608cc16c90b6845f4dec01e875f1fbe451c8a782a501e6453471e9148807b1d7c2058dab12420f7401e92111f1645347ef9147229243ac071847b0bee2f5c3c581bb250e1f3a01ec921007a4dec85b403d881600f49bd914c807b0f746d5840b0ebe4dec7ef9147229200f42ee844906fa3dec1d485f10bee1f2487587451b821814423407587aa08d43af81b506224dec1bb87010e060b6415292e701e601d485b914d1fbe2ed46d584750bde451c17b85dd0892346a03ac3d5046a0b6418884d7023a0a9407981b526f60ddc380875f051a1c7438180751b5611d417b872f0c0a4ba41348859045e3f1a134c2692196432486390a70d3217dc05d8f7a8e5f27bc11e90ca80eb0f5411a82d90622135c08e81b526f60ddc381875f030e059415280f30e020a34973871d06ae1d4c7d18075045e09a43a3872f0872441c8c689830456463c7478e1889af06d41ea823506224dec1bb87010ebe0b6414692e70e3a2a8c3a98fa3176a09a417b84d6976b453c09c902695470f5415280f3036a08d4188937b06ee1c043af82d9051a1c746d582f709ae18149748859046e08cc85b4859a14e3f3413490ea8c0b2ed47028a4687ab1d7c7f180d50c0a102c8b4875f1fc636ac8b18449124201141ee91f322ca03c423d837d227e1a6425787ed25ba1f241ea8e5f0be2216441890c28c0b45ac09c9033272e4a1421a80f1227e08dc73a90f2846b08d4132cf39124108d616c830b1962325c6d5905108161b9c36b85f10ebe06d4551937b177a18142ea8259050a291c11a837704c92ef655190510be2) (q (ReplayFast.packedGroup 6 0x43cc0cc805b1f96036472e81e102ca05ec50e905b01fa000c87f820388fa209c86e82792501000e06c8081013e43dc23d882721ba000c43a910121f20a849778250839b003c842929905f906ce0079085034206cc94241ad9cba06b20d9c08d21ea04f400790851cba001c0d381ad87160e344a341a780a64a6416740f39cba395c87c892921ed023e0478e5d01e505be00c81de827b027c04690f5129647aa05fc339017d042e03e8f42811b3f2c22483950936003c84280c5027a042c94c808c8217003c84280ab1e86016422480d901024a64879816f04b6211c3a587430a861d5c2c593ad02164c640c493c1053209d434d410b801e42141b8825b108e1d0487980ab1cba042c14c82791439042e87980d90102003c842870b0332065480e905b0216212a0b7c09f05810236879808b011a023c82d90dd08da0c74497413d8bfa03160228056815711fc23e91010fa243fa007c09f001e026e1528f4280af027c8f94035813e01f2007c03500ce06d409e90fd02de43fc6d690f712a202ac02b800f18b213bc87a88bd007606b4879905b0106064406d805905b6026c97b93cb1c063f2c12d829902ce4d2204dc37d0106064406d805921d20a4c94e400f835a031487f81910206036c72e816505b613dc27e804900ce22f487a90f320b6254487b80591cba13dc27e809b1f96367c00740578156019c0da813d21fa05bc4a8803521fe06446d6810301b6016472e84e10dc213dc88f81a71f96022402587dd011243dc72e82db03f23c143cc827d100a437487490f5117a015c7a541a79cba040c88f84f70dc2416c87f80db006e059c82d82db000e39740fc889b100a0e4487a810d21f102ae03381b5027a43f40b78951006a36b406d81a7134e3f2c05581651d8902ae27b884d0206019c01b86e1011643dc72e82db03f201444e288050f3243d445e825b03661f0a01ac2c90069015e96e87c2806b00d47e58067036a36b406d8783109a416c0b3905b21e60b5c85280571e26437204dd0f3006e020402c809f0f861f3c96e874325c2026c149825b058243a201ac6c30d72019c0da813d21fa05bc87f81911b5a040c06d8059013e397402581cd035a069c82d803501560b5c4cc893b0a5a35f4294403592a243dc04190f3009602240b2800f040600d41bd829f07a64b74970829321d209dc12b429f87ba347c45e846525f5003e87b808321ba0a6441388df270a004400792dd0f1a1d641e9825b1a3e013c45e41cd8592138207ac44922aa1eca075c0fd2039039e07a90f6813f027c0758fca81a304f402c818f11ee073204fc0bd0186027c06890850da243a407391e681f311e487c40f3913637da068c0e71e8600dc06890fd013e187c07990fb126a1ce43a1829f21ea0f6407c429f81ce3d0c06890fd006e187c49a87390e8603cc87d80c102be1eca073d0f701ce3f2c06890fd013e03cc87d829f21ea0bec1ecc43b0886094a17dc0f321f611ec077908501a243f430f87c70fda1fac96e874305f600241e942fb81ce3f2c07780f921090a7e077908501ce3f2c07990fb089224643e340d181e643ec06890f701d63f2c14f80f121d20f6487a84490d320bea1eccdab053d0bee25787ed25ba24b214fc0bd0186027c87b829f210a1b442fe429f9e8603cc07a90fa84a7165c87c40f981a203040af809c81d7039c07585fc81eb13ec072caaf2039027e07990fb21fe027c2c9908501de3d0c07a84e2813f43fc87b86431f96039484280ef01ea03e404f90f881f303bc7a180f521d203cc87d847d0c3e034407c84ad0fd637dc3a1874f04b6098412940f981e643ec061843b08921ac2072c08100be03cc87d847d0c3e034406180e510161fa414f40e581ca03cc87d847d0c3e03e47a180f121d20a3c86e86270fda1fac96e874305f6483c87c42fb81e643ec17d875d2546429217dc43b08923dd41c490f481f303cc87d847d0c3e034406180f90fda0a7e256843b0886112435890f881f300dc03381b50c3e03cc87d80c1017a397496e873b1dfa24d46d684e121fa040c37084f7053e0dec44d881081cb440407290e901ea421402f861f01e643ec07c86770eaa1fb433f861f033b4b741ec40f9a10a440404080f321f6187c348891081cb020402f80f321f611f430f80d10186030472e82a3052a1a5407289110fd61fa484287430e1606743b280ef1bee066c879905b1e86027c80e803721f2042c07c843b089204d487a82fb071e07e4225464381d6190a358cae121e919760b3905a8c87039c8f546278c3e03cc46490fa813f3d0c01b90e901e643ec30f809f04b609841298df68c3f0f7407990fb1a3e43dc1ef928921e917f68f390e882bf05940b3815f20b5094e12990dc8bb7384482d416f89f636b207cc16f013903ce0798f4301f2138e12090e889c34a146d644bd8d96195c20e41cd8fd21ddc06e8595039a0ad470540af897a138405789b2897b176c27185fd048a12f415587348bfb138437545db8cba138627184bd015e138431391c90dd9138625e84e304b6176c15884e10e69176e25e82c709c602bc35885fd0c8512f625e84e304b61afc30f833d015e0d3c15f85db05622c7412292812249187e25e80af0c3d12f605784e304b60afc27180af097a0aac12d84e105ee26b4185928122451ac60578b148d4b42dc16c913e815f) (ReplayFast.packedGroup 6 0xec1fc808d210a023c2c790fb096e3d6402581810379023e00190fd002643d41fc8a8a811b16442a289348027023c6d580130006130c25290fa802743dc0018f43002643ec23284531f9643e41f8810c8027023c87b800307d6004c84280e7178e43fa009c00321ee371490080df07d611ec0468053001e004c09093cf03021cfc77e8fca811f43dc001809f21fa041c7a183ef021210ec047920102c643ec23d819501be421400992dd279e1fb439f84ad1dfa163c7e590ff0302069400c81e4802710ec87b8053001e000c04f920f07a643e40048da700e63f2c39c80130e86416c04e889702ca065e8f8901c832b11ec1f787c70fda4b7439d83d3001224d20b1c00308ca114c7e5814121f1042687b83ef001e000c04f83c9071243e40a0920f1f961f4c4d1894102fe10e4842816520b607bc0c590ff0f5e332c87d410780a6027c03c40f3a562483a046c00f0212040c04690fd0a121b6428b408f8e7a000c1f78dc51dfa43ec2328fca811b003c1b2853f013e397436c807d020e178c34d401382f60064749400fa1ee058c00990fd001e43ec26f8003013e0f9c26a819d0206065c2ca858f210a43fc90281a5011a07ac2808f431f9622140f08195006e05040b290f501e643e40d3808e833b003c87d8163013e407408580031b8a2abc9009085112e06669c1905a832f004c87e800f21f60f9c0b1800315150656496803f089229fa0b1c013001e1054009800f01561032009c52d001e43ec009843b02c5004e00790fb09de43d40c484df0006027c03e8f430076004c42d418987be43da0b1c4ef21ea027c2248fcb023a1892007c003013e003c0b190f5031243e41bf8195199643fc0cb840b117a08b20cbd0ff21ee137c00190fd07c21d8c4ce9084832b058c0c490f907ba43d41bf84df10c206147e5803f088e0e9c3e292a1241e43da0c4c00f02df027c0b44163801e027c0b18169891a13220b1c163080e3d0c1ee800f013e43dc27790fd09be43e40b490ff091e13220b4c38100061d8c0a0908513463f2a0b1c00f098504f60a08f428143225c82d400f8142003c72e8cc5027905061f7810d82d23bf2050c43b09be000c72e840b09de3d0c87a803b014243dc45e81630a821cfc06ecefd00e63f2c06e882321d1028687a840b1e860284842400f8876137c0079085021a43f409e9253076e114c7a190f921ee000c04f83ef07021d8c8f490fe827b1354923410d89be102c2778f4321ea028645e80db0076000c0398013a1ee1ce421b8162801f1f2c2b78003001e13bc22990fd21f20d1c87f938320b6151c5558a890a3a2acc1008b78801f1c04761848d0282481a001c09f001e421400190fb03323d0c09e90fd18aa06840f586e1021a004c0f3923d0a2e13540508ec28027027c007908503323d0c09e8c55034243f408181eb1092416c08686e100263f2c069800321f639742d590ff02de076c8ed818910220b5c933929902ba43a44e2888d12fe440487a82951be243da0c4c5b10b7216ac48684d508c602846ff410d801e42140cc8f43027a315408181a110920624874800f210a06647a1813d18aa068400190fb021a12e404f867d21ba0a3c2d590ff0b1607ac0098fcb01a6016472e905b032e43e472b8444821b003c84281991e8604f462a81eb24ce003c84281991e8604f404f8c55034207840bd905b030605940f381eb0dc2004c7e5803701a6000c87d8e5d05ea0da440c90f923aa43fc4d0810d21ea118c39685e510210626007908503124a6400190fb001e42142d581991e8604f462a88f303d50626007908503323d0c09e8c5503d62104933413d80263f2c0cc8f4301a60164040800321f6003c842809f0b6a06540f080ff0312068c879813d07ba101487b895121ea0df41e992dd25c20a4c14c90e9124e1a6a09ec00f210a000c87d85b5027a06560079085000643ec2da80131f9606647a1803701a6027c0b281950996130c2468491087643dc87c9101013a0e043a292dd1279065600190fb080a43d487b837d07ba003c84281991e860904874819502f6416a0cac00721ee004c7e581991e86034c040800321f6003c84293ad2532074487987ff032a440469182a10a450666007805ba74e4212009c00f210a060400190fb001e421404f875f1e86004c0f085b518aa268c25d808c80271d7c7a18059000643ec07690f5001e421472e8189033e06940d1905b21fe43cc0418823134643a421d845901ba0a4c87c837f09061264009400380061d7c02d413d8032078a046c0191cc1016e001800f210a06048f592f70d35000e7e5800f210a000c0cf905b034a43fc87b81990936347c0d9805b21f2023487a8f4318aa13bc09e80cd033a07449d6419d99d64d920ccc08d21ea02ae04f894a80b7110c23440038366407409e8fcb001e42140e6800321fa31547a1920507ba016c879836706a5016e87b80070156016c06c80810332073c87f87d12202348c0ce8936839f43dc06c858f039e23fc87c81df88864c020e7c70f2201000e09e81b3203a016c7e580d9001e421404f8e5d253243cc00181df251e073c0b281830b4e16dc82d870721fe03f41014003801e421404690f5027a126c94c84ef00a6397400185af0b4e31cc40e81210f9a179413f8a22800704f4007908506e206cc80e809f011a43d46d58f432532))))) (q (q (q (ReplayFast.packedGroup 6 0x43ec2da90850322072401ac77b0e764ffa009d05b0a1e00fc000858b00060fe403c87fd0fee3bf421d90fb21f21cf42468439085642142d581eb0dc20e3c281400f801e40740b290f707c2004c21d8449088e43ec86790f8802700fc001809f00f210d47a1400f80261f4c00790f680270594000858b0006480421c88971786416c0bd9084801f0df41f083d707a6483c2f8848921f2345c88040018006027c00983dd000200d487a8049001e0594033843b08b23f2c01f80791e8610d487b901d014202743a287412592121c44b85db21fd0286009800100060f74007816500ce10ec02484591f9600d487a803f00f23d0c87b840b21fa027c21a901d016e03544e590850fa605ec90080a080f33bf406987ee80cf00040b78048801f0124000809f001e1164312400f813e026c0098fcb00020124246800f0192006c017801307ba000c01a80010092123404f84c900ce10ec22b90e90fb2098412d90dd03ee0862033c10520b6004c1ee80031dfa1ce43a180d3006a43d401f80010092123404f84c908761f6404e825b02ce4f2c0f09084801f019c007807881930f747e580031dfa1ce43a1809f214a132421d87d90eba096c68090e9279619f2024c00f013e01240818435019201e603c8120819300d487a809f009210d47a1803b21f2004c1ee800302ca03247e58efd01a6111c3f740c98092032487e84fb21fe43e487b8481013e10d47a1803521ea000c0c0817f210a416c06d854711b2185c55840c9813e012421a80350a1e104c00940498092011403cc0510d35012680e90f9006a43d400983dd000643dc90787cf0fa61d0c900889720b601240b2817b02fe42147e5803f01aa05f2024c00300260f7487b920f0fa6480444b905b001e248a01ac00100260f740018405080e3d0c87b8035203a012487c810d241e3f2c3e980ed240205fc05040499e8643dc87e816302dd00d6000809f006a114c0b44035801e040c02981211cba027c00780130002001c01a908521ee43e42038f43080a43f41ee8165009243fc24781af019d012607981ee806b040c02981a123e207ac0f386e1059220444e2876703ae226a004c1fb0b11000601a90fd002643ec000859511ae4212000c0dd21fe01e487a90fb000639740048049203a000423d90f68093040c0f588950dc20b2440884ff0091000600490f70002064c0cc4001806a43f487d801307ba000c00080110e6e032460a8f4281934e9c004c03521fa43ec00983dd0006027c84280e3001210d487b901d08f6063400887770fd239b446483571cee43a2008d2a1252e0f4c0089316801343ec84280dd21fe01e487a8053006a43f400983dd1e86039400480c91f9500260718003013e022405486250876117c87c808708f212b43f687eb0e76377c49a80390012429421392f704f6222c874867301a243ca072cf4321f6421406e90ff00f243d400983dd02ca039c0728fca81cf038c00180371dfa1ce43a1809d04a210ec12940e582ca3d0c01a90fd21f6000c0bf905b03161ebc21c8dc521ed037601a90fd21f6004c04f80dd02ca039480e84351e8603ec073908481f7027c00780e5203a040c06e803521fa43ec2c7807921ea014c0018e5d02f6060c0f581a120b622541648811035a271418281e715560f3c1b4854708ba43e2073c58f07ba000c0f7877b0efe1c342a185270c5a1d52072c035024615d428540dd806a15d403c90f500a6003c8f8850a8193003c00189230cba290a03cc035072a103400940599e86000c39d8058806b43ec04f803500f2026a046cf57125901e603c90f5210a038c00983dd0006216c39f8543011a023c07390ff0b260e7a047c09f087611243128fca811b000c03c90f510b61cf421c908501c605943fe8fcb02fe416c0c581c90b26039c87f4079a10a038c009800308123d0c87b807902ca023480e84fb21fe06442c981c908723712046c01321ee10245578f4280f3004c87b84091e86014c842800f0242040c07240599dfa3f2c8f58afd0d3500d687d801307ba003c001809f006a43d402984091e8643dc02c80ff024247c487f80fb203a032424f4059800e43ec7a180df000605940c08fcb006e3bf439c8743013a094421d90f907121d244ed4035806a4e9c7a140358006027c42d8737252e00d40f081a1033e028480e4035800605940c080788027000c04f801321ea01f47a18035011e43ea01ac059006a421400990f5013e01f47a1803b21ee023439b92a10f860d1c4a8408d8006397406e4059813e01f40464035813e01f40468003006a00640ea8a3e806b027c03e8f43002643d40018165006a43ec02c80798ffa3f2a02cc18902ca027c025817f20b6020c0c582e100f2038c001809f1e86016401d885b038e1cdc39e835708720724250870b05520b0c8744035806a027c2058f4301b6042482d810702161cdc38491e9098610a487f90f921ee10ec95e410b802643d401a840b1e8600ec001808d00e5041e00990f5006a102c7a1803b02ca000c0834109802643d401a840b1e8600ec0b2800302fe041e7e58107013a1d1439d808d1df9041e04f843b088e445c40c90f8811b004c45e4035a1fa003c28b808d002643d4001809f23d243ec01a8f43011f216c39b92a1125a43da046c6e3013e21a438087030e36042c87f90fd002643d4001809f1cba) (ReplayFast.packedGroup 6 0xafc6c9868912b218e201dc03b048208f479e403b9ed208fc8604039802600d410790ed0b9a089c4654035800e00e43af803b129603c44fc83af176e030c18f8409080e0bdc009934120a600d441c854d25ce38dc28585e90e021c144a5889d241100d66fe826d1fc2457c8ad8443006900ee01d8039002617ac82886c10d761b0c35a85d1007e0c4402282a5108a04c417987ab060d00fe01c85ef0e020a9406080f101de2a541bb403b807200ec01f85eb20a2289201fc03b0ebe00e45db82f70026101c1df8409129603c407789f91cc600fc380870520ea171441c9145216a448c1268fdc807f17a47218f95153608a201dc039054a03c477f40398072011c8f98f8b1406030c3428f8b05b2348a01ccf8b1406004c01bc2f704d900d630b8d26802714d436c801302061c9a009c4ab0a6a05543808013006a38dc645894b0bcd00d629a86ef02aa1c040098035008e47cc060830b026900d62f785e9077e252c05e87dc802714d425586d902aa1c0437d801308260efc1dc8415091e132405e8c8b0de21f7427f81f90bd1004e29a8413075e055438086ef1d96142c2f4830b1b921822008c2f71bf9003e590862d163d000e17b834a800343dc0008003006a2432001c00f00263f2c02581970022048c01c809f001e004c7e580a90cce00d487a8001000639742858587134e476482d808d21f5004e008800f0002162c001803721f6004c80e803b0a1500e604f800f0c4a3f2c01b90fb0002162c0018013203a00e44a8803b8b56421401d8e6920b500ee796842a802700dc87d801121fa00d487a83e1001e00040018e6b1e863bf439b92a125aa43fc2d581af1c1a42140af80128073004487e803521ea0f84000858b00061f0c3e9843f05ee149a01bc01121fa00d487a83e1001e00042c5847b011e036448c84ac806b004487e800f000643dc01a90fb01da3f2c01b90f9015604f201bc035086243ea01ad0f7002243f40078003013e0f9c01a87ed0e7600dc87c80391f963bf404d403988be189201ad0f7006a00e400890fd07ce11ec24d80010b1603147a180df095a10ec20a83c88073003c6754037802243f41f3812e806b43dc00890fd07ce11ec00780010b16027c01a8389036e43e44a08fcb01b2077a01ac4e909be43dc00890fd07ce11ec24d80010b16000c29287fb0e1a4a843f6920f21f200d474085bc806b124c82b8d8f08763f2c06c84ac8023027c00082a51e86162c87b8035006e43ec68f847b01be004487a84ef007210ec25680590fd900e600890f501be003c000858b0006027c4a083c91f960e2477e90f90e7e110c4984037806a00dc87a800f01da3f2c27780530002168c87f85b5210a000c507892308a6416c87c81670a8e290201bc0010b6a42142d1809f054a3d0c06d895121ee000c1f2803b00e61cdc95087c2806b43dc04f8001054a3d0c001803521f616d420285a3210a43d44a880db11b217c43418d22806b000429b800f19d60f7404f82a51e86162c23d80df002243d402980590fda12b4464843b21d20f3c16682c08023003c000858b0006023c42d83850ead003e000858b000605940078fcb009606040bf908520b6062c00890f5006a43ec07181c90ef61cec42d80571e8500d600890f5001e3f2c0c0908502fe416c0c5800102ca162c00180351e8600ec06d81c90ef61cec45e8072806b003c7e5804b0002027c87b882d002243d41be840b21fa017c0078fcb030242140bf905b0316020c02581650002027c72e80ad006a1e2413e8db923b2429486e90ff008207b496a87cf06b210d407540358b16000c72e90e901c207243bd92dd25aa43fc1418efe8023003c7e58181210a05fc82d818b009605940008011006a494c7a14035a1ee162c0018e5d01b607243bd84390e7600d4852803904760fbc87490fd0f1213aa01ac04f08ca3974458827b050643a486e89511e0d00460078fcb030242140bf905b0316020c0b280010b16000c87d80e303921dec3bf873b0a8643dc02f847b0f2e00447a18d1f007200d425982a7214a01348744011a1f643dc23d800f1f96060484280010b16000c0b280e3013e36ac87e83e7002100d621d845f01f212b2007c00102ca162c00790f5006a3d0c01b9085007e43ec68f80d300063bf4073873d21fe10e4306403f807e416c01b9085006a3d0c00790f50002397402490fd09de10142758463078e179434d40498116034c0b2858b0006027c87b83ef1dfa1ce439e8743087207240f7818f21fe43cc24787db0c26437446190e8807f00dc04880010ada3b6a01bc0351e8600dc00790f500a60594000800302f6416c01f901d03d6012487d81ad1a3e01e421d8443063243e2024c0030b6a10c487e90f9028243da01fc003032600fc2d590ff112e1d6c95486a30a8e10c487c403f81fa064c00187ad21f63d0c01b80d300061d0439b8251013a3bf487c843b07fe0e2453690fc806b016c01f90fb0002003c87a8035013e36ac87e81650b16000c87b83e708f600460088435203900460c68bc300221dda01fc00f24a643d201ac0d924a643ea007c00f01a6035402d8f42801f0594000858b013e003c87e803f203a00d4205807d21f643dc1ee847b01e900d60b2858b00063d0c3fe90fb0b6a421401a8bc2807f003c87e800102ca162c001809f09f643fc21a8f430ffa)) (q (ReplayFast.packedGroup 6 0x3ada05cc42125f2217436a87170172305a099ceb307ce3ab2098cc3b199233741708b0f19f2053c4eb412f962e0d4a067c0550a51032e4ba80551c9e283205cc66f18ee3c3460c405580122d5408b8055077614b426a91e50db22bea02ac52d0012243443087050e06015416b80cf0512032c05c83110f0e05b407bc79125ce322a065c861019e0154381852d05b21de432c80cb01ee103a067c0550a5a484420940b985b221e202ac8610e0614b400484d50172033c0978879022e4f9409a8054825f002406783110a5a032416d40cf817214b415d82a5082502e643087051ce21f2c296828d10a2061420b405586221b64284400989aa0b2409780b902821f2c2968009075a033c18c805d02661b844188c4100aa1b84098413380aa1b8470c8131826204f417682fe819f02e4164812f0282002437084d503f214b44a28e190262001c40240098a5a1b8426a890d10c21bfc02881f9001220cc28180cf2412474c3c8840e801314b426a8e190e6631140988133001104864fb831b186d043617b810c817304740a0854d0a5a1f2c16484d5024213cc78b881102b2052c46780b882b31b847f8805d256e0bb4286414b814204bc57d412182821f2c37084d50e0a1bfc0904141825e028429440b989aa26546158891017104f609e8389090904860908992827b01b493b805c825f0b2420f89950cca085414589bc8243007410240b982621b8405c8726821b0b9c12f40b9821a14b437084dd0262143429881210a6a153401c80b9015e143c2ba802f072a09640a5812f027a1bd4326815905460504949415982b22e8a0a5c10d0a5a14c426e802f02621b8428681210072096429a854d0a1e15d41ca8589025e04f43268ba328060a1a0a0ca270122050427387f90fe61be4340881706c205e42cc8af682831bd4057804b15420cec0118c9a827b1b24057813d089e18dc025412f853a04bc09ec0230da504be0578aef089e1392090c10d0a5a14c429a82d9072a143c01a80af00461c4441a86450fc2113c19688a4821b006c014802f024226342be8a0f021a0b6431841218062048408b84c48243006c92d84dd05a21b84090855f00da36dc0ff412182621b843938029006200bc4ae92130a9a0c2c00d925b09ba04c437083490a42048420f8a1a824328d42d28d8a821b0f0c2f1889e82171c442df8d2c8213042430886171581042655f86231589041e115863881b7036c6708515199d010e021926c820b3a148e640ffa5d20a1207ec2e1055e443207dc21505b503e6124911481eb0ca478d40f186621e041cd40ef8b360abc07780f081e703cc119823d210503ce83e823720f503c651e8a51037e295a077c5f917e22b3a075c6cb0ef9039e0738a6f0c4629ca073ca7301ce18bc00980b281cf29cc3168a7481c7083414640b39522038c52980b301ce298c00c804914ed039e51882e101c6294c15788850c2e188c1868a8f00f60afc2e6830b10223a1c38a40e5842a3652071c2e101be185c54740e1a226188c03d40df81ba444c03d40dd8c460b82046c6550119036e28f85190095036625a85cd0e2903562ac8b5e812b1c6404a40498daa0122061c567018502de19780b681a717544b640d18aae3672022c04509f1033e26d850881930b2459640c38cc2052a05bc65b15c902b602a8cd28127024c3cc407b816e033c06480cf0186033c619833d06ae0b841fb830b056a02b40f1909100f64232067cc3306520cf41708be10a521b541638863019e034466f811d015e33341c3843323561db46f392f90e561b9415b82a9038619d4172846f25e103462558528819f2f8458480cf0956337a067c8ef122502b61708801015a03260118cee815b11d4170811d015e02b2061c0230185031630b82e0818712ac67740b780323202059c66f05c102b6666802c8043172c01040ab8d3a38c2054c3af121502762da8b78801b4114197800d0f71009e33380270d6e0a3204dc09d0136391c611404d8f42013204dc09b013a030c5ad80ad05560d5c4c280b301562efc05b80a8818702a405ec665042a16fc1078bb7132502de40d804b0d9a3d8a059c0a9015e04743e58986815702ac0118c64815b196c63140ab90e602a6631862f1861028629790d4813f0c2c36d82c9251201b4573409b8136317a04ec2f718c9026e3118c62812f09241a78618812b1c6c228408f867a330a016c2b50059023612286048117173c2f64079967a3daa039cb63067a2dca033c0190ad214dc9288a6680b714bc3774059848a0c846df4057848a1722026c21f0001012e69c804b170e188c6998665042a390c026404b80960bdc69d404b9a72012c6498249009b185c69a404b9a72012c5f591c91a6d012e625804b004634ea025cd3905620d5c12d80af06160afc742896880930cbc155833f1c6100fe8038b9d0cb635ca01dc655048a0b1c1ea40358076280c01c803500da001c25a403b800e00ec2e6803903ea188401a806d0e2900ee4188039807641445db8ff100260bdc00386dd142e17345019053075e390c37e803f09ba00e47318a070be200d45d58e5b0d0e4cf49a0841513f6364c056850f09ee29f4015924b00920abc0594049809208fc7b2809713dd012685f901520aa3f1485890b9012a42ea01fc7f1144100ee01d8013002100ee01a803f0d0600ea01fc039006a) (q (ReplayFast.packedGroup 6 0x20a43728641029a04cc0ac855b13ce030419886ab1c4a193c50a40c1821e1c6403e814b00ce03044ab415980ce020c042895f089a24ca099c0cb021e1c64072882b0d0201f40a5806702b2257c0998a3513490566065810f0e3203944148641029a152403e814b00ce020c043855b13ce154435080c112ae273c198864f0839039608787190106021c04280e5029a328c32583d10bc227b429c89e7139d0536041808713d2156c4f3854f139215d4004890881cb021c042922101ca0534651861a829b019c4b889e914260cc42ad84bd1455039640686e500ce020c04280e512e211344a140e5810e0214325814c819701fc03e8087010a22fc06588090c66231c65188cc8197043c38c807d1176052c041808713ce22e4060c569019501fe03e80670106021c03f88b5117630a40608809115e18cc087807d01ca23046cb88c680ff019c041808700fe0cc44af8c29101218cc4b88067010e02146cb864b12ca053688983d080ff15840338083010e020403f895f185220343408175037621fa03fc561021e020c0438085159206fc3b5863b24421efc614807f01ca277471289e880ff01fc1ae41418d9617d209ec6cb1d3d04ce04180810662159c0bb413192ee043c033862f12aa004c311896482230ad47b1410f80fa2344033897b010602044f9855b0662043c51c806712f6020c0438081010a1dc43b581dd244202dc4f388f913aa05b405c8a0a821f05d40dc88a680fb043c3c7854900fa021c04281311471043e03e811111f2019c4bd8081010a043a088c07d13e604444048633146601f4043808502bd0446088807d00ce020c04389e701722752088c07d0265043e05b8a3880fb019c255807c81830cfc041808718524e3c755407f867e243a03ec07d061601fc041808701023fa40bf906e80fb01fc03e808701020d3c060810f11b623f419f8fed12920ac49da914a821f01f403f80c1069e020c0438081067a41dc0bf8fec8183020c04388dd1256258c481832b26be1ea43208c2912bd01fe03e8083018215d403f810f11ba24ac481832b26be4dac786410f80fe03042ba807d01060204042810f0282113492787a70daa077405b891e821f020c042815911b501fe08780c11c221b6c162807f01060204089830b059236547da89f70c123c12087c0c11c22043a060c085018204f4088808102fe3f6a060c07d0106021406088ed11ba236c22687a30f722ae443840c1829a021c0408085018224ac4a480b70f1e46bc2a48ee91285030603e80c1029a020c042832b064a1e8c3dc87a70c660774372816902c602040428a2b016e25c20b4c087010a16341ae8977194625c20b1c087010a1954324869f0865053609e811102fe05a40a6816282d30cfc9f1416392060cf447e414d810202141858fd4827b058c088c07d2502043e9568085010641ac77d807d08520afc83490650d2a23d415589768183020c040808512c6026c476844d0f4e077405b8a0480fb043c09e80c114e249bc03e808701023fdc36c811d0a16143429a84dd2496212c88b8fc31fea164c0b4410f821e021c0608081027a29c4937807d0ae616fc33384710b8604447fc884f0dae021c0408de3023a142c2d0840512fe0e72088c13d010e0204060857321a23fb403e817a821f04f40608081010e02147ec8a71019a0532060c07d027a030477d810f11d64f9441f410f810a020477d8dd50221030694f8ecd06a2058c03e813d010602047df817d1f8101f609e808301021b6408780c1019a06ac0d281af14e223c40c38fab1f423ee4798853500fa11547718aaf1f79043e09e8e590db2021c0408de314e2492c0878e8f005e1b1c2c48081010e02147ec84971bea05bc1e8417d8e1e3eda0bdc70f1fed05be42982271fa105a60418087010a258c4ec809b00962f64226413d82de029c0418087010a04f44ec816913fd04f6043813d134a20944d8416f940a020c043808512ee25244f68577089905b60418087185104f6041808701022df409e87e3250627a20b4cca3105219044f38167823a012a088d26f0db216842868bc1019a04420b1cecd0299056646a86d5249d0506495907911f9019e0a083cb00cd052e14882c480cf021c0428a331472019c4ea814b1052328a033c14102b228640b4806682b328cc0ac88d11b2e20ac372816711f2058c4a741679b2e20ac349865102cd05a638286fd0c9a28cc0ac88d10282021c040808502d2286446288f914720ccc65182af15b905a63118a3882cf0204042833304e1058e0ac88d102821c740418081010a0cb41928327066a0b1c4928309102205841b992f704ea3ec20a5c083010e052a0afcca31471056608e89d51466020c04380851472328c414814b8c82279c4f941419c8e229c0a08e4713e61554041808701020064614880d0d02052c4ea8055023a23e44688333037605d20a5c1411c8e27cc0418087100e30a20a0ce47141504f60438081010a2df46338ca28267021c042811d13aa02bc51c86cd1466042c65186330836188c50c85bf11f20cac4a74131994628ca014c02900621e1c511412f86520cda067c4bb120902e629580090172033c2de81eb0a15033e05c80090a56033c4e1805525f64a1428240b9819e002429589c3121a01547f88c1f0cca04742ba91d905ee1f54965812f0da62f7409880b90266) (ReplayFast.packedGroup 6 0x2f8c670802900f6006464180db067e1b2c447811d1615036e05780c517c60064641833f19c21b5406d80b281db1b2c32f8b848053027436c80ed005214bc5a34029818a2f8c04e871b19060cfc17080af199e1b340ab8b770456085404e871b0b7e248401440ed8032027440980c5190602cc06280af17c60cfc36a8ce101b7070c06d89e30af2335a06ec92103e5036615892c681a702bc08e88b6813f027c33280d2813f027c069c0dd00f5027e00c81d30cc60afc07e809f0016006426182e10c9a18ac1a78e89229a034c8e68c79094e31fa069c14d1159027e255809d85ee0064643809d065230ea04ec00b17ce0b8400c8c87056a160c67c40898486298203fc76708e501761e681c480b7016c63d862f1931016e17b8c9b002632543118c9880a7052c6b54027883e2312006c00d0249005600680148017009c50f801900160b84311807b042a0afc07e82ad0422085c00382c900a60c2c0be920a80a7009c50f801900160b84311807b042a0afc07e82ad000e0362018c6570d960ad407840298166078c4c085ac804f002c0138d952415009e0138d9513c9009e4908d951022002c00c82bf028e0bac5e680230469002e01389210062002c0bf80288017002c9ae8e78806301fc014c027003200a440a859f0062027411040319022014401380290b3e01b4018897d0112014c06c809280a72044014806d004e20542cf803112fa014c16480fb014e016a029c051030a130c2d984eb08ce3632018c05300620c3c029c0530122204402880270052167c40a806d05921b8402e80930032203c261836d0b86072c246812081271b8416481010125017606c836d0985014e0138029102a0064029805b166a3c3c0778cf680b7006402986291079014e02980318052009c40a935d0061014e58d852880632c6c73c818a8053287c4084027804e4a2401486df0062014c1788dda80a7173436f82c900da310c164876709d234640038748806314a4185805b013d00a65dc9289004e062c1858b1b0b52040c2994027831a034c018802925120b24003818f2226014c013857d0a3625cc08b84e901da2914615402780a6444c06986df05920474089883b0f820f1c3cd92b500ba4abc013418f8046063436f803100520c2c94480190a520afc41c8e430b9a0ab433186ce831b00a403fc30b031500c6370802906164a24164818d0bc600c4175807f031a0064018815d0ee900c601882c910620c1a03fc07f0d8d063601880290616183a056c4d50f3100c6014830b0a5200a416485e3256a17fc1758031059633a402e8bee8063178c2ff930f0052178c95a82eb0bfe08441648031100a02b402e40318052178c95a82eb0062063402e849524d906362f1871480530b2400c818d0dbe3c9c180815d05b6088c36f928900da0b244e8802901b20d92014c2c912f200a20c6c2c905b60b2441886e10605062e01185c083130bdc040417f861614a20bec94d0b9a08620b8c3c102e105ee26d8ebe82eb2ce46b6857b18d505c629c8f2a82df08ac92f822510da41420b6c5dd0e02390a0b4c169037606e464e416994f206fc5554163847232920afcd57236235320acc2af056a2da20a9ce85211a10840f1814d823a02ba0a5c24112d504ce7c58284826304c472380af192231240098d2f1a561b2c32b802c82631c6429e923e821f123c4dd40f78e8e384a064c6d51ccd030643d811d0182097447d88d313ea26e41aa834c8183135408b811f0fba0eec70d87cb0a5a0324928896f132a182486b80f7081e258424692850b12142a041cb450cde2d0a040cacd01062aa456580c10102118454182b50b06002453440839596020454180e70d9a020c566864f0059020e0608565149a16fc04140c181ce0204541833d14ba13343dc87a324f22b2c60e81530d5a309c56640858d9a1ed2040c083159a03945668081153a043c52e8661003202145038aa91596154c06040858032043c52e8acd055e020454e86611152081c108813115521b342b18085159504c66018a08821f444c136861715990206566801901022b0c76480e58c2e09b2065c6530832205c5a040c18ac61b340738a5d183a0abc19580879d0630fc3238731209d021652e80e7183a0cac8de4083958602063118acc80ff1acc35d8eed05ee18046fe831680fb195463640678c9e1082006c2f7001a019c098400d801a01fc06083310106020443881b900fa23543ef87b90e3e05c203ec07f001a043c185807d04ce23b203ec07f001a0304041808715921dac9108c2911d1003606083310106020404282ab001a032c13786f302ea18ec3df9388801b01f406081b910ee0aac040808511420cfc32d800c819707743de938880fb0304198807f021e01f403380830102021436d80cb056202dc15f81dd0f7a0d6c19a830b05923b1c83640cb8196081c6ca810e81970304198810f00fa020404282ab04d61e5431d847517a90306033807d116a01fc45582ab01020214466865b001a0cf4459407f80fe043c0338083010e032c060896313b2156c099804b01ca1dbc3b5872b2442153c2a88e8d0aea1a9c35786d90a5e00242838915024630ba072c07f0182032c4ec855b00ce258c1988083010203940ba413393b2019c4b183310106021c04084d1096203960dc88928183043c38c80cb0106021c04280e51056)))) (q (q (ReplayFast.packedGroup 6 0x5406e80d2802b00c400a809f1a5602f42f8803b0092057c0588bf7067e0d5c29a8d59056a2ab41a781c30a2a426c9d6914e809300a401880db002b02f488980dd005200543178b96802b037400a803b023a032c05880bd0b9a1b5c024866b02de180206ec0130075032e058803b017a12ac5fa8bfd22262d3432d8be9015e1b347928a64817b02c405e8bfd0c2e2fe205ec0bd002a032c06e85bf1725037608880cb8c2e032c5cb80490cf2358a065c0bd0b7e005205ec031027902c601d807f90e6002a018c0310c46358a018c015007600c436d85d9059202f46ca82130bee04741ab800b061601fc39681310162081c185800b05921b6c2ec85630742177c76b83791042143c267867b22a608c4419868302f645d42ba866f0e4238ec75c40318062032a05ec031017a032e3118bfc817b005401d85d906ae1b6c08e8d95061604642fb80cb057e02f43cc81010126099c9219153015e0cd4082832f172e185c5c940b18c46342a03fc5730cce029c058807f2042072a018c0dd0062032c01d833f05ba17641ab80150cd20d3c15f80bd1d16368407680f5172e19bc5ca40f58d96082c5c288671a12091461e40dd80620374365803b0062005408e80cb067e41e45c28575015e3a9c07840ed8062012406ec623172d00c6311801500760d5c16e833f01da342c06e8d53014e096c36a86cb02ca316c1a78329058e03c408e80af1a5e14d408c8ab10386145401880f52382207c797909b1fde1e8c328866b043608742ba91a923ea1dcc4ef40f18c5200a206ec5730e3202c41a780dd23d903b600a833f05ba0d5c3118629024e00a408e8d2f074200ec36b91a51aa610ec2ec8d2f02aa14d437d8f9f15621cb41a785152311032e32f8657172d02de28f80288163029c3338ea7097610b2035c309006900ee17b80fd0076359c88980e4807700ec5cc8c5d1aca09146b3866f065601ac30a8d0d055e027c8d183f30c8e3a0c417904e8077359c6b2866f1732317419586cd0d3e34c401d80c517fd027e08e801480d7359c8b78d5b00d60ee4077406b9aca19bc00a916f1ab616fc5cc865b0cc615cc4fa806b0b8e1aec2e785cd022a3b941368d310122317453586cd065609144158b570d2602bc05b893f194d01ae8b78d111ab500c63dc8f00802b048472380f1029601ac5aa80cb002a00c40a5812101e201ac8d880b1024a02bc09f9151015e0cfc0768b91037e027c5cb413f969a2f445fa82ab1ec206fc767412582862fda088cd5f23923572018c0b1164a188c5944015824203c409291b10492052c00a8b2917fa32940a08d52802b03c402a813f0242049412480f1236200c421d825b019604440b480af0cae027c02d895b193a005453c4111824203c409291b1015e04fc32b824902961b2c0658af502222b7a092c1211c8e01ae09f806b027e049409f860b027e195c0a586cb0062048407880cb164e2fe415a833f1c663d8c44785751d4e2cba0a5c12106163ce4078413f824203c40588b2510e6052a018c12101e202c40188b251a0e04fc0a5cbf7027a050e2f8824902be327c0a0cb3112261edc2ba91af0a6a3c74711413f9c8e327c6ac82b5027a17c48a9815f0a1e181a09ecd590c2e355a018c031024f188c092c6111abd01ae3088ca08063048407891b103b209240658031162232246858d05037e027a018c0f1024246c4065806b02821be40928b231aa600c45554125824201ac311812101e22ca4598887317f901ae1249150802b1b2c2198681070e1fd43958725037614540b992d9170227f40a1813f136e05e40cd83a507321abc269874f0e8a1d04964801500d61d8410d815b068a0b8a090c2f7016203f68b78d5a81e300a4058862901b718bc6ac40bd82b2058a058c0bd0052036c05891130c3a357a06dc0ef017b02f4058c2f70162036c5cc8b2b1ace03041578d310d9a185c1368ec91a1a09cc06fc2070071036e00980b181be02c4077891c8163037c00c800b005218bc15f8b971a162ca45fe8ca50472036c04c833f01622e1206fc2f701be03c47d68b1906e903c606f80ef15d205c433840ef8c5e00a206fc0190052037c070c62f1949037e00c82bf00160bdc07080ef1072037c1178e8481df00a4317859d1a5d038600587850d9a03845688b9720223802070c6cd20222e1206fcb991ace3ecc0ab40db952e2e5a065c0df0196036c17b8d5a81bf0bdc8b780db81b62ca406580db0c462c9206dce4701960cc4069d151193d032e50080cb05ee0854069832d15ea0d0459540d398420d0462e40cb81962b441968b5881970cac1998aea8047153410a8e4700461c42062c0c1001501ee28a807a81670ca41a1409d810200a4005892100e22f741a78f6a80530274255800b005101ee2bc80ca8053006403d8c7f00522bcc5e58c1b0af631f2014c07b023a016c03d8bcb18fe00a431580df0d9a1b545b281d305c2196c0938c7c813f393437c813c80f7027c0598b07066201ec17082b50b06338a059c2e10052027c03d80b3018a053419f8b8501c22dd2059c6cd02cd027e03d80b303860cfc04f835d0f6e46bc79782e1210e15e466c409f86ae074c06f802880f70b8401480e106ae0afc1708b4b05620cbc5ef80c50166070c69487b902a600a4069809f135e31a403d40c5951a00a488988e0805300a403d8513018a) (q (ReplayFast.packedGroup 6 0x435460441598a7603ba0a5c0ef0286101c20283bb0c4621f416e87cb12c20d4c0a682dd101e08ac19f80748287050c1dd814b15f5053630b8cb282971c640aa41458c2e1844605414389561f5a090c3c50a5102e692980b91ee604fc8bc40b9a4a602e40908f6e80530fa40144141880200a209fc3f1005104f61fe802882430fb4014407180e200a2088c61d005103661fa802881a70f8c01440c187f600a205ec519005102e62018028814b144401440478d66011a043c55905dd00ee35e803a808f011c17f40838ac6021a02cc0d9067a1a74354805880af05ec05280150ab602f400280d50092030405c80e1029a0cf40418056818305ec5768190817b05ec052890d07820642052c0c1009219bc0b380af0f96006400580a502fe1da405e8110818305442b08114817b158406940a580320432040c4a3005101962bc8064809301240528081017202f40528081028a04f40b581430296244c09f40498286052c0a08159024203040244143823a02920a0c0a50f9601260908081028a0504158800b057e08bc0248d9a818302940408145018200141558db4827f031409f410f87360622052c015028602040a280a5027a05ac0c4818d131238ea052c0a502d202040a280a502420cbc0a185570d9a10843dc84cd021d04c630b8036814b029408740c983720622052c1430aae1b340408145014a052c085802d0281029604081450652096c0a1814f0262029409f926501921e8c0a087b90d1e4e02052c14304b604c4056800b0a6212ec0cd85bd02ca161410a80a526ca11aa0cdc081028a0cf40da84408263053c0408145067a0ca42ab86cd0262200c4a9841d0b0215fc3dc930d089a0c8c0f891cd1bc249a2026c2f70099001617b8004813f0bdc04f404985ee0122062c2f70189027617b809c81830bdc060408385ee020a085c2f70215023e17b808e80e70bdc039419985ee2cda0cbc2f709b1065617b8c8c83270bdc41a419185ee1f520c7c2f70da502ee17b80ba831b0bdc435418b85ee0ec20c2c2f722b105fe17b8fa482f70bdc1ba402b85ee00aa0bcc2f708b505d617b848a82e70bdc41c417185ee2f720b7c2f7249905ae17b8eb082d30bdc696416785ee3e220b2c2f70e21058e17b8a3a82c30bdc616415f85ee330a0adc2f71a05056617b8d2482af0bdc647415385ee349a0a8c2f71689053617b8ad682970bdc5a1414585ee33020a1c2f71a91050617b8d88827f0bdc60b413d85ee35d2098c2f7145d04ae17b8bf2824f0bdc5c7412585ee2eca091c2f716e5048617b8bb0822b0bdc6bb411185ee301a087c2f718e9041617b8c4681fb0bdc5b140f785ee31da07ac2f7179103b617b8c5281cb0bdc60c40e185ee2c0206ac2f715e1034e17b8ae281630bdc6a540ad85ee4b2a040c2f7015a020488982f70161032e17b83a1000a0854582408185ee2ec400c8081168602f40608d490d9a032c6928d8901be2a92040c2f7017a032c804808081970bdc00c8ec9016303946c4408185ee006404080bd018235240658bb118ea0cac4358d2505ee1b346ba80151d6202c2067c2f70c460012065c0bd0032262c17b8d2d023a35243668019176231d425d84c11a4a245c2b18145025601ac60b40bd85ee02b68bd8004814b198c1d9808a808b01145b540a396a20ad45a4406f862244fa031c2110c41017e9bd875f0519007e1d586670b8602943c882d90722007c01982c900da227a022c2b5173d01065d18420806300c437e8041051a1d7c01886fd00820a1c9dc842280831bf401880a30082289c022801d1de901060188027014e1d7c13b826300de1d7c05682550d661af40b5824b062a07b400a82090e9a30dc93f89a9255a0c6415c847705f20e0c159831706f6017c2c980410536054404d40458dfe1bf45139271030d00c601892110dfe1bec39483770ebe2aea018c2d900d9009e018856d004d00c638e856d003200c42988044806300c447380f703620064483854b13160062018c019006207a403186b30d762bec056891b26ba17fa056d0d306c5018e15d890703b615b45338281030e1d1c553810f1c2500c629e887c800b00540568cb9003231ac04080bd1672156c196814f01961c742988031181a1b541a282c725e21e943d4872b0c760b9400281231a82142c2ba80628063006437082c906121534508816120e6196470a8f11006204ec62c8ffc819731ac00a80bd1672053c0568cb9003235b40ba835f181a350437083090a9a284401881611c2902f60568cb9017a03547c740bd802a02b465c8019023a35042ab86c918d602f41848c0d0daa0d14065871d0a62034c0ed80cf174e2e0c19592f8819731ac1a280151a8203846b640bd802a02b465c8019023a35042ab80ed1ada02f403d80ca81db14c444440e1a2c2381a026c2dd009a09b2056c015015a31aa06ecafb157a210a030c1450486018447540dba50239ca069c0d301ab00642ba8c5081a704740f480cb9a8200546bf8d1b110603546078d80817b31ac7a38d410aba1b245d3832b0836107431991af1e8e36042c58d7f098e19bc7c78ad8816313442ae843c815b35fc19e83291b021c4433782b5271638c43dc869d00ce18d42ab8b39023a350204fc1c30101012660b834518e900ee36086c4806301540564015806200a400a80e1003200c601d853510fa) (ReplayFast.packedGroup 6 0x2bc05886cd004603dc0048151083a48845898014801303dc00880af001202c4366800f004610cc37280210062029c123801f01ca39fc030935e803f058c00c854d0612007c0e540218022008407b800f024a012401582450a9a0c245088697017e036c049912e804316fc00880af01621b34011841b0c66002400780191d92011a008c0090ad6003c38e80b1003212ec008886f002a14c44c581b501ee155c2dd81511c3a15d40a78a2c8023134400a400982a602c4008800500461b342b180bb085e18f4004401181621b3401181530ac6003c0288011024a009400c80df23790046024802301621b340a98563083618cc88980370022008400a40518546012401180b10d9a054c2b184330dca003c00c8051024a03dc4da806b01c900960128048808f0494023804880a3012401186652226085401b801101120a1a023c03700fa009612280f6801f008c0128057001e02c40af81510d9a011c07b400f801e01440ab81310c4603bc7648004801f003c366802500ae008c02a802d01a90156028800f00921b34337802500ae063c033885d1da2015408280f500d2002a02ac02500ae008c21986e5067a379c3548ed5029e0052007c00f009101460248051001f061402d8025001e0cc402b802301da05bc15a80ab00590146024802500ae1b340288055031e035403387b9056a043a02ac16100a3012401180250d9a015c0c780850d020144070805500b2090c122831d00e605dc04886231bd6001202ccc3f0c6619bc3668a870cda001401b9113024605cc0414055810e0052028c02500ae008c0164025804a017402a805900a201bc011812714aa01cc0b986cd23dd0166028812300ab0154012405180a2016c0378157004a008c0ba8161187e18cc024866f048a46fc00a4051865e009403780490cde016402880ed0ac60412028c05100920cbc012806f0cde016412d80750cd2008c076810500161b34042803503121be430b8f2507b600dc04d81b50dbe0b644c84075804a096c028800b013a188c002803502320b643dd406f804a0144098800b1d92033a034c1930c2e3b2401b40258162057c0b180510046002c07b806902a60094092806f040e082c61a800480df0234024406981ee023c0c5815f0d9a058c2b191ab032a1b342b1842f0c7a032c004405180a201a407a80f70092472402a80fc80d30584028c171069e01440af805502e60afc037405d82f201562df80ce80a3008c02880e502561b34034802c80a3014402a805d02b601a62ab801480bb156400a4055858e0ca41a78171004606241888e9b08421db43ce81b5007a1b546fc812c80a30d3c0b8802300a201540b982bf0951015619485bf000a009407587b9025d014605780510cce16fc61283110396175c294405182e6014409284250091014619485830091011e06480b2804702b40b2810b00a2008c00a815f02a203dc047807480470144085864d00323b2401b8169083e052410a802316a60b3408a86830022017c1148047031101463278048809f492c0c340478a9a054407281bb043e422c8578f5306d6315a004c0d10029000e0238003000a027c07840038ea60474023818900a2027c26a82d700060ed427782d9009e002402a813d1d4a36dc0cc4009800e2732001c047013e002448684c300060064045405195fe011c034811d013e002402884c30006022a028c0690a56014402e408b8622078c086909680d3027c00c405d808e062404f800906220d3c0b8903305d245ac90281392121015681c9181027604e47b89205212d0146004809f008e08bc16d80510012372403440518012014404f804709aa2434279884d09f64a1400a80cd00ba1b0c49d8c3705aa015202ec0091b92014426a84f3013226f488f40518012135438284f109da0174028896f011617446e4895c80a3017408184f10e0a002402885e71b921f7202ec047013e13b471b84f10e0a17b427685710ad20b6400c892103c6017204fc52d001213545fd804714962bea023c6d90a5e2d1c004c009008e206c00540998dfa2a12023c0c500131b8400484d50592047c04c80470a9a001426a80090dc20b24005811f022e011c29680990f9602743f2873310aa434c4cb8810813b05740cb40478f320b64023806c813317dc3cc8d9480eb06240dc844080bb22040c440558986000c02a917e804b16fc00286cb02be03dc0c58025022a027c00a926902ca15543c0402581ee023c0c58163004a4c3403a820d014e199c02e407582360b7c95988f0804b1edc053866702be058c07b938124d20a8c04f802501c6045402ec01705b21ec404e403b80620c342a6820d000e2844089803b01b901568c1854720e1013e02783bd0241013e02783bb0032002c02e831100e9013e00286230a5201543e58153080e001424d8395009e04941058099023a054204cc0c301321f9c3498db30546090434581011dcd01760b38529014201743e589610b121cca050c16700ba123c399852880eb14ac05c405d80ba1f5c1dd8afa80bb052c0a1816700ba04440788d7880bb050c0b380a105ba052c20387cb080a258443e884f06a601d46bc8cb7067e08ac02e407590fa0b744b0835305ba203c115861100ea0cfc65d40a182860564050814502cf0eec663415982960284608414b8c4605640a580ef0776059c86a814482cf))) (q (ReplayFast.packedGroup 6 0x185c0058a992226274c1dc8d0e8017000c02586cd015e002c0164013800602bc01280110386005403c80130006005c19492690f721edc07591af004e34f200bc0030c46313200ac51503860052008c025000201a4010801100521d7c01e8037274e03fc0794011a6f602841518011002e00ac04f4017804a00840348001003200ac00b40199e4200dc11f907e802f000c05780250112070c2df8c050136031c005923a8023000c012805b0056011c28a8011011602b405080390042005c0188297022201dc02180590032010400291710989005e84d803d250a04da008c00300b600ac0238515004a01a40108029124200f401893a721350006019802b000200ec077809d0006016c05780250c46019428a80b900da00c46d884cf011e2f12000c03b004a000431186cd016200440548b9b0a2a0052008c003015e196c1978f63002e3fca000c003015e0154012803b0156012c0e186231712008c9308001002100565998014807700cc00980ee806b000c5db8baf171602145bf4033804a01a40108055005200f401b93a720fe08f48474029806e2f32010c5f30041002e0058938804302dc02b401d806e051a00bc1c3180100066c88000801b0b4c000400b9cde2d72003c025000e002c2da807b01ae089434385d51c95001e006800b0056018c00b8031240a35a40034017804a005a003c411000d005e0008017001600ac03d8063001a00ec287806d016a024c01a8021044a497c00e80330baa47d493680970e0e193400084cf015e00d46de8bcd00f2021c5e2862301190086015807b0d0e00ac031809300da20ec3004017801602d4000800b0056018c03d800d007601b40128035004200a401f80410e5a06043438393000200ac031806d00f60464045868703060b640898093002e0a140fe89f080830b54000403f80da0c7c7cf89f6805330dc059402192023e441234019803203640608f7c8033461c0a08f76801b00ac03d868720a5002e000800b00da01cc037870100c6022c0c0800c8017000c005805b00da01cc0378029003204a40128035004200fc02e805700ce145410580b70626497c866403f80da01cc0378035055e188c0308515010e453a010c0510c460122005c06d00e601bc0148129004a00d405781b5001600840118b890c462e32011c32f00462fb469f833f0cb63a243b6400b80da01cc03780290032009405781b5007e04a419780350016145452d862314b1002e1978329001601fc8a7403f80da01cc014803f17461b347f9876d067e028a01fc6cd05560d8402087b8805331bc000401980da01cc0378025015e06d402586cd00320244014804500da01cc037803f11c901165cf8045200a1a347b14019803201b4039806f008e004c029c62300c900a66028b4f0cb62e92010c2ab20050066012806d00e601bc37d80211d86124400c8602804300940368073240a01540378701006a00a40528021027a4532014c055014e00a4029807124be08947ca8f7f1e7602c4105807e814b3d9c0a0915c812b1c1405d400b85560ad45b04007800e002a01ad2610069008604a80a500f1002e0058f85027e4642004c021001102ee010824e817300840a6404580420112051c021014502de0108a9e800b03e400240b58a5e0012059c021183d025e04b8004812b0254002401380260012058c02104d102b60109402815700845b340a980421d42053c0210ba5028601093e4813f0084947409d80422c0a04cc02108a1024e0109020812300844c2408f804226aa046c02115b5022e01093ac811300842cd408780422262041c0210e250206010863e80ff0084443407d80424b8a03dc0211b4501e6010836e80ef0084407407582aa0012039c6e9000901be38c800480db1b5c002406b804232aa02dc02100b501a6010834e80cf008465b4065804232a2031c02103c501860108a7a80bb00845404059804232ea02bc02117b5015601082be80a300845b6404d80422942024c02116e1011e0108cae80771b9c002403980420ea201bc2d9000100d60108836806314d4002402b89560012014c0bd016e012a013c0670d3a17ea012c07f0009008e7b090d8803f03bc0788ac0803300141158a210d823af2005c0c101a63e32003c14101b200a47c14001800a002c0128023000e24847b580270032203c0118921000e01e400f925f0001009e0a09168804700641a74007800a391c00340219c8e0012003c007000a002e79c800a800f001413280050c7e009c036802100e20b3440d82bf000e47ac3d086d70bba05b42e68c030e0207d44cc80a9002d008601380231b4a0b3407d8e27097e0082011c2bf110e008c7ae4021804211442618f71010213d2013c89901e2009679c800480470abc15580768043099c002401f9ed6430c11d913e80230014846830b1a3a0d3a007c0050a6a215a006c2d9051900260f185ad020e29240d440058006002400280cf001e0c2401a8018800b003c00c8011006e003400280630071004630b8008801b188c004c009001a054419680f6801b003c004801902c603dc1958125006200340e582cd007603940268f9f22e1003600780b100121bdc07b832b024a009c08a801102a60c240c480bf01ca0b1c1a286d5002a15e403280e9057a135c05a81c1093a0e8c1cb821b043a0032008c18900f60052004c011022a) (q (ReplayFast.packedGroup 3 0x29c52d804d149e188c194835b200a19bc52c86f9006900260028007800600940348001010200a2001c003004a4ba405680a100aa08ac92f82251676001c04a802f009e2d4a002c011000a0004084800f003d001602a8025042a00142df937b00fa00ac00440118002009400e875f054a49840088013156e029c65686a480270004084801d001e2482008c001004a0202005c0250f05000600080ef0021000601580030016016c0098515004a01a40088001002a00943118617010e444c0414015806201d4380803700be2ea2009c0110002185c035911300a5002e01280130136026400180010022012c36680af056a) (ReplayFast.packedGroup 2 0x37001200040128005028e02849424001804a4ba40018001000e1d7c099400180060014012800b1b92000404080a71d1608ac0048bcd001a4fec0fa8135003605f2004c005004a4b9a002c001004a001497480e7010201a400180090ebe24847c58285254a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38263 : (runProg 6 (evenMask 217) (s38263,get4 s38263 0) p38263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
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
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h99 h107 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s38263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,Z7183,(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z4660 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1837 52),Z5488,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2661 u116 116),Z6216,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4000 u76 76),Z7407,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z4835 u76 76) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6484,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4318,(R Z7596 u28 28),(R u1 Z405 1)⟩,⟨Z1390,Z4989,Z1390,Z1390⟩,⟨(R u107 Z2234 107),(R Z5714 u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3201 126),(R Z6754 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z689 74),Z4472,(R Z7759 u28 28),(R u74 Z689 74)⟩,⟨(R u1 Z1672 1),(R Z5265 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2417 63),(R Z5860 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3500,Z6855,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3782,Z7223,(R u65 Z24 65)⟩,⟨Z943,(R Z4699 u120 120),Z943,Z943⟩,⟨Z1885,(R (R Z5513 u93 93) u109 109),Z1885,Z1885⟩,⟨(R u52 Z2678 52),Z6280,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z271,(R (R Z4039 u76 76) u120 120),Z7489,Z271⟩,⟨(R u7 Z1149 7),(R Z4862 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,(R Z5627 u109 109),Z2038,Z2038⟩,⟨(R u57 Z2936 57),(R Z6548 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4360 u120 120),Z7627,(R (R u74 Z488 74) u76 76)⟩,⟨(R Z1469 u61 61),Z5019,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨Z3320,Z6784,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z736 71),Z4514,(R Z7824 u99 99),(R u71 Z736 71)⟩,⟨Z1729,Z5296,Z1729,Z1729⟩,⟨Z2482,Z5934,Z2482,Z2482⟩,⟨Z3589,Z6901,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,Z7266,(R u1 Z45 1)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z4743 u76 76) u109 109),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1927,(R Z5537 u93 93),Z1927,Z1927⟩,⟨Z2738,Z6348,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4099,Z7521,(R u71 Z320 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z4891 u76 76) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2074,(R Z5648 u117 117),Z2074,Z2074⟩,⟨(R u121 Z2961 121),Z6612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4406 u93 93) u117 117),(R Z7689 u28 28),(R Z571 u28 28)⟩,⟨Z1564,(R (R Z5051 u117 117) u120 120),Z1564,Z1564⟩,⟨Z2297,Z5777,Z2297,Z2297⟩,⟨Z3372,Z6807,Z3372,Z3372⟩⟩,⟨⟨Z776,Z4566,Z776,Z776⟩,⟨Z1755,(R Z5425 u93 93),Z1755,Z1755⟩,⟨Z2504,Z6012,Z2504,Z2504⟩,⟨Z3619,Z6931,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,Z7326,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z4800 u76 76),Z1079,Z1079⟩,⟨Z1961,(R (R Z5568 u93 93) u117 117),Z1961,Z1961⟩,⟨(R u62 Z2792 62),Z6420,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4206,(R Z7571 u99 99),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),Z4961,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2157,Z5688,Z2157,Z2157⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6708,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4440 u109 109),Z7727,(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5232 u93 93) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),(R Z5830 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3434,Z6831,Z3434,Z3434⟩⟩,⟨⟨(R Z806 u76 76),(R Z4630 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z5448,Z1820,Z1820⟩,⟨Z2593,(R Z6076 u99 99),Z2593,Z2593⟩,⟨Z3670,Z6991,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7191,(R u1 Z7 1)⟩,⟨(R u20 Z868 20),Z4666,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,⟨(R Z2665 u99 99),Z6236,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u76 76),Z7420,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4841 u76 76) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5600 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6497,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4330,Z7602,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u90 Z1421 90),Z4996,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R (R Z5728 u109 109) u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u63 Z3228 63),Z6760,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z705,Z4486,Z7772,Z705⟩,⟨(R u65 Z1692 65),Z5271,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5869 u117 117) u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3519,Z6860,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,Z7240,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4704,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,(R (R Z5517 u93 93) u117 117),Z1895,Z1895⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6300,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z294,(R Z4044 u76 76),(R Z7494 u99 99),Z294⟩,⟨Z1191,(R Z4866 u76 76),Z1191,Z1191⟩,⟨Z2047,Z5632,Z2047,Z2047⟩,⟨(R u57 Z2941 57),(R Z6568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R Z4369 u93 93),Z7637,Z514⟩,⟨(R u62 Z1504 62),(R (R Z5033 u109 109) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2268,(R Z5761 u109 109),Z2268,Z2268⟩,⟨Z3325,Z6790,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4528,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5303 u117 117),Z1735,Z1735⟩,⟨Z2488,Z5964,Z2488,Z2488⟩,⟨Z3595,Z6912,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7275 u99 99),(R u65 Z65 65)⟩,⟨Z1041,(R (R Z4747 u76 76) u117 117),Z1041,Z1041⟩,⟨Z1937,(R (R Z5543 u93 93) u109 109),Z1937,Z1937⟩,⟨(R Z2744 u61 61),(R Z6364 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4108 u117 117),(R Z7532 u99 99),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2080 u120 120),Z5661,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6632 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z603,(R (R Z4411 u93 93) u120 120),(R Z7698 u99 99),Z603⟩,⟨Z1574,Z5209,Z1574,Z1574⟩,⟨Z2313,(R Z5784 u117 117),Z2313,Z2313⟩,⟨Z3378,(R Z6811 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z780,(R Z4575 u117 117),Z780,Z780⟩,⟨Z1760,(R Z5429 u93 93),Z1760,Z1760⟩,⟨(R u57 Z2512 57),Z6036,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z6960,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3955,Z7338,(R u20 Z157 20)⟩,⟨Z1088,(R Z4811 u76 76),Z1088,Z1088⟩,⟨Z1966,(R (R Z5574 u93 93) u120 120),Z1966,Z1966⟩,⟨(R (R Z2821 u117 117) u120 120),Z6436,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4223 u109 109),(R Z7578 u28 28),(R u71 Z362 71)⟩,⟨Z1370,(R Z4968 u93 93),Z1370,Z1370⟩,⟨(R u74 Z2171 74),Z5693,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6718,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z656,Z4450,(R Z7736 u28 28),Z656⟩,⟨Z1642,(R Z5239 u109 109),Z1642,Z1642⟩,⟨(R u126 Z2386 126),(R Z5839 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z6838,Z3446,Z3446⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4635 u109 109) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u52 Z1824 52),(R Z5465 u109 109),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6100,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3689,(R Z6995 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,Z7199,(R u1 Z16 1)⟩,⟨(R u90 Z899 90),Z4676,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5500 u120 120),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6248,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩⟩,⟨⟨Z247,(R Z4022 u76 76),(R Z7444 u28 28),Z247⟩,⟨(R u7 Z1135 7),(R (R Z4845 u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5609 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2884 52),Z6512,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4340 u109 109),Z7608,(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5004 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2253,(R Z5734 u117 117),Z2253,Z2253⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6769 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4494,(R Z7798 u99 99),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5285 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z5894,Z2461,Z2461⟩,⟨Z3528,(R Z6866 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7247,(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z4714 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1919 u109 109),(R Z5525 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u52 (R u20 Z2686 20) 52),(R Z6312 u28 28),(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z298,Z4064,Z7501,Z298⟩,⟨Z1197,(R (R (R Z4880 u76 76) u109 109) u120 120),Z1197,Z1197⟩,⟨Z2054,Z5636,Z2054,Z2054⟩,⟨(R (R u57 Z2948 57) u61 61),Z6580,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4384 u93 93),(R Z7651 u28 28),(R u107 Z535 107)⟩,⟨(R u62 Z1516 62),(R Z5038 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2273 107),(R Z5766 u109 109),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3335,(R Z6796 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z751 71),(R Z4539 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5308 u117 117),Z1743,Z1743⟩,⟨Z2495,Z5980,Z2495,Z2495⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3876,Z7298,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1049,(R Z4771 u76 76),Z1049,Z1049⟩,⟨Z1950,(R (R Z5548 u93 93) u120 120),Z1950,Z1950⟩,⟨(R u62 Z2777 62),Z6380,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,Z4115,Z7541,Z334⟩,⟨(R u121 Z1277 121),(R Z4929 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z5669 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6652 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4416 u93 93),(R Z7705 u99 99),Z615⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5219 u120 120),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2320 u61 61),(R (R Z5819 u109 109) u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨Z787,(R Z4580 u120 120),Z787,Z787⟩,⟨Z1764,(R Z5435 u109 109),Z1764,Z1764⟩,⟨(R u121 Z2542 121),Z6048,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6965,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3983 u76 76),(R Z7357 u28 28),(R u20 Z161 20)⟩,⟨Z1101,(R (R (R Z4822 u76 76) u93 93) u117 117),Z1101,Z1101⟩,⟨Z1974,(R Z5579 u93 93),Z1974,Z1974⟩,⟨Z2828,(R Z6453 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),Z4235,Z7587,(R u71 Z366 71)⟩,⟨Z1375,(R Z4977 u93 93),Z1375,Z1375⟩,⟨(R u74 Z2180 74),(R Z5698 u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6722,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z673 u10 10),(R Z4455 u117 117),(R Z7743 u28 28),(R Z673 u10 10)⟩,⟨Z1652,(R Z5244 u120 120),Z1652,Z1652⟩,⟨(R u126 Z2393 126),Z5845,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,(R Z6843 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z828 1),(R Z4642 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1828 52),(R Z5470 u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2613,Z6184,Z2613,Z2613⟩,⟨Z3707,Z7012,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7211,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z4687,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z5506 u120 120),Z1871,Z1871⟩,⟨(R u52 Z2674 52),Z6264,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z267,(R Z4028 u76 76),(R Z7449 u28 28),Z267⟩,⟨(R u7 Z1143 7),(R Z4853 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2024 u99 99),(R Z5614 u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u52 Z2897 52),Z6532,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4352,(R Z7615 u99 99),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1458,Z5010,Z1458,Z1458⟩,⟨Z2257,(R Z5740 u120 120),Z2257,Z2257⟩,⟨(R u126 Z3302 126),Z6779,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4502 u120 120),Z7808,(R u7 Z722 7)⟩,⟨Z1720,(R Z5290 u109 109),Z1720,Z1720⟩,⟨(R Z2477 u64 64),Z5910,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,Z6875,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7252 u28 28),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4723 u120 120),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5529 u93 93) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2726,Z6328,Z2726,Z2726⟩⟩,⟨⟨(R u7 Z315 7),Z4083,(R Z7515 u99 99),(R u7 Z315 7)⟩,⟨Z1206,(R (R Z4885 u76 76) u117 117),Z1206,Z1206⟩,⟨Z2061,Z5641,Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z6588,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R Z4400 u93 93),Z7659,Z553⟩,⟨Z1555,Z5045,Z1555,Z1555⟩,⟨Z2280,(R Z5771 u120 120),Z2280,Z2280⟩,⟨Z3352,Z6800,Z3352,Z3352⟩⟩,⟨⟨Z770,Z4548,Z770,Z770⟩,⟨Z1750,(R Z5420 u93 93),Z1750,Z1750⟩,⟨Z2500,Z5996,Z2500,Z2500⟩,⟨Z3615,(R Z6925 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4778 u76 76),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1954,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z6404,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4197 u93 93),Z7557,(R u7 Z338 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z4953,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2119 121),(R (R Z5683 u109 109) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6672,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z623,Z4432,(R Z7715 u99 99),Z623⟩,⟨Z1614,(R (R Z5227 u93 93) u109 109),Z1614,Z1614⟩,⟨(R u62 Z2356 62),(R (R Z5825 u109 109) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3422,Z6820,Z3422,Z3422⟩⟩,⟨⟨Z799,(R Z4623 u109 109),Z799,Z799⟩,⟨(R Z1790 u43 43),(R Z5439 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3663,Z6976,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3992 u76 76),Z7367,(R Z190 u84 84)⟩,⟨Z1106,(R (R Z4830 u76 76) u109 109),Z1106,Z1106⟩,⟨(R u7 Z1981 7),Z5587,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z6468 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4247,(R Z7591 u28 28),(R u71 Z370 71)⟩,⟨Z1384,Z4985,Z1384,Z1384⟩,⟨(R u107 Z2221 107),(R Z5703 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6749,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z678 u10 10),Z4462,(R (R Z7750 u28 28) u99 99),(R Z678 u10 10)⟩,⟨(R Z1658 u94 94),(R Z5254 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u63 Z2404 63),(R Z5854 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,(R Z6849 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),Z4654,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z5483 u109 109),Z1833,Z1833⟩,⟨Z2629,Z6200,Z2629,Z2629⟩,⟨Z3715,Z7026,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7184,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4662 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u52 Z1838 52),(R Z5490 u117 117),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6220,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4002 u76 76),Z7412,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z4836 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1992 7),Z5593,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6492,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4319,(R Z7598 u99 99),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1391,Z4991,Z1391,Z1391⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5715,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 Z3202 126),Z6755,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u74 Z691 74),Z4474,(R Z7760 u28 28),(R u74 Z691 74)⟩,⟨(R u1 Z1674 1),Z5266,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u43 43),(R (R Z5863 u117 117) u120 120),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R Z6856 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z7224,(R u65 Z25 65)⟩,⟨Z958,(R Z4700 u120 120),Z958,Z958⟩,⟨Z1888,(R Z5514 u93 93),Z1888,Z1888⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6284,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩⟩,⟨⟨Z287,(R (R Z4040 u76 76) u120 120),Z7490,Z287⟩,⟨Z1182,(R Z4863 u76 76),Z1182,Z1182⟩,⟨Z2041,(R (R Z5628 u109 109) u117 117),Z2041,Z2041⟩,⟨(R u57 Z2937 57),(R Z6552 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z493,Z4362,(R Z7633 u28 28),Z493⟩,⟨(R Z1470 u61 61),(R Z5029 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2262,(R (R Z5747 u117 117) u120 120),Z2262,Z2262⟩,⟨Z3321,Z6785,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z739 71),Z4516,(R Z7827 u99 99),(R u71 Z739 71)⟩,⟨Z1730,(R Z5299 u117 117),Z1730,Z1730⟩,⟨Z2485,Z5942,Z2485,Z2485⟩,⟨Z3591,Z6908,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,Z7267,(R u65 Z62 65)⟩,⟨Z1023,(R Z4744 u76 76),Z1023,Z1023⟩,⟨Z1928,(R (R Z5538 u93 93) u117 117),Z1928,Z1928⟩,⟨(R Z2740 u61 61),Z6352,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4100,(R Z7522 u28 28),(R u71 Z322 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z4892 u76 76),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2077 u120 120),(R Z5650 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2962 121),Z6616,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4407 u93 93) u117 117),(R (R Z7690 u28 28) u99 99),(R (R Z572 u10 10) u28 28)⟩,⟨Z1565,(R Z5052 u117 117),Z1565,Z1565⟩,⟨Z2304,(R Z5780 u120 120),Z2304,Z2304⟩,⟨Z3373,(R Z6808 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z777,Z4568,Z777,Z777⟩,⟨Z1757,(R Z5426 u93 93),Z1757,Z1757⟩,⟨Z2505,Z6016,Z2505,Z2505⟩,⟨Z3620,Z6940,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,Z7329,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R Z4801 u76 76),Z1080,Z1080⟩,⟨Z1962,(R (R Z5569 u93 93) u120 120),Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R Z6424 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4208,Z7572,(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),Z4964,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2159 u10 10),(R Z5689 u117 117),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3071,Z6715,Z3071,Z3071⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4443,(R Z7733 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1637,(R Z5233 u93 93),Z1637,Z1637⟩,⟨(R u62 Z2365 62),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,(R Z6832 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z807 u76 76),(R Z4631 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u52 Z1821 52),Z5449,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2596,Z6080,Z2596,Z2596⟩,⟨Z3671,(R Z6992 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R Z7192 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z877 20),Z4667,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1862,(R Z5496 u120 120),Z1862,Z1862⟩,⟨(R u52 Z2667 52),Z6240,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4012 u76 76),Z7422,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4842 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),Z5601,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6500,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,Z7604,(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),Z4997,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R (R Z5729 u109 109) u120 120),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u63 Z3229 63),Z6765,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z707 7),Z4488,(R Z7781 u99 99),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z5874,Z2454,Z2454⟩,⟨Z3522,(R Z6863 u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,(R Z7241 u99 99),(R u65 Z29 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z4711 u117 117) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1897,(R (R Z5518 u93 93) u120 120),Z1897,Z1897⟩,⟨(R u52 Z2683 52),Z6304,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z295,Z4055,Z7495,Z295⟩,⟨(R u20 Z1193 20),(R (R Z4876 u76 76) u109 109),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2048,Z5633,Z2048,Z2048⟩,⟨(R u57 Z2945 57),Z6572,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4371 u93 93),(R Z7643 u28 28),(R Z515 u43 43)⟩,⟨(R u62 Z1509 62),(R Z5034 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2269 107),(R Z5762 u109 109),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3326,Z6793,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4530,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z5304 u120 120),Z1739,Z1739⟩,⟨Z2489,Z5968,Z2489,Z2489⟩,⟨Z3596,Z6917,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3873,Z7286,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1044,(R (R Z4748 u76 76) u120 120),Z1044,Z1044⟩,⟨Z1947,(R Z5544 u93 93),Z1947,Z1947⟩,⟨(R Z2745 u61 61),Z6368,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4110 u120 120),Z7534,(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4899 u76 76) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2081 u120 120),Z5665,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6636 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z605,(R (R Z4412 u93 93) u120 120),Z7699,Z605⟩,⟨Z1585,Z5210,Z1585,Z1585⟩,⟨(R Z2316 u61 61),(R Z5786 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3380,Z6812,Z3380,Z3380⟩⟩,⟨⟨Z782,(R Z4576 u117 117),Z782,Z782⟩,⟨Z1761,Z5431,Z1761,Z1761⟩,⟨(R u57 Z2518 57),Z6040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z6961 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3966,Z7342,(R u20 Z158 20)⟩,⟨Z1097,(R (R Z4813 u76 76) u93 93),Z1097,Z1097⟩,⟨Z1971,(R Z5575 u93 93),Z1971,Z1971⟩,⟨Z2825,Z6440,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R Z4224 u109 109),Z7579,(R u71 Z363 71)⟩,⟨Z1372,(R (R Z4971 u93 93) u109 109),Z1372,Z1372⟩,⟨Z2173,(R Z5694 u117 117),Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u122 122),Z6719,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z661,Z4451,(R Z7737 u28 28),Z661⟩,⟨Z1649,Z5240,Z1649,Z1649⟩,⟨(R u126 Z2388 126),(R Z5840 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R Z6839 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z811,(R (R Z4636 u109 109) u117 117),Z811,Z811⟩,⟨Z1825,Z5466,Z1825,Z1825⟩,⟨(R (R Z2610 u116 116) u122 122),Z6172,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3690,Z7001,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,Z7203,(R u1 Z17 1)⟩,⟨(R u90 Z907 90),(R Z4679 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5501,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u52 Z2671 52),Z6252,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z261,(R Z4023 u76 76),(R Z7445 u28 28),Z261⟩,⟨(R u7 Z1137 7),(R (R Z4846 u76 76) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z5610,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2885 52),Z6516,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4342,(R Z7612 u99 99),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1449,Z5005,Z1449,Z1449⟩,⟨Z2254,(R Z5735 u120 120),Z2254,Z2254⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6770,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4495,(R Z7799 u99 99),(R u7 Z716 7)⟩,⟨(R Z1706 u99 99),(R Z5287 u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2463,Z5898,Z2463,Z2463⟩,⟨Z3531,(R Z6868 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7248 u28 28),(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4715 u117 117),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R Z1920 u117 117),(R Z5526 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2722,Z6316,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z304 7),(R Z4067 u93 93),Z7503,(R u7 Z304 7)⟩,⟨(R u20 Z1199 20),(R (R Z4881 u76 76) u109 109),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2055,Z5638,Z2055,Z2055⟩,⟨(R u121 Z2954 121),Z6581,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4391 u93 93) u109 109),Z7652,(R u107 Z538 107)⟩,⟨(R u62 Z1520 62),(R Z5039 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2274 107),Z5768,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3337,Z6797,Z3337,Z3337⟩⟩,⟨⟨Z754,(R Z4540 u117 117),Z754,Z754⟩,⟨Z1744,(R Z5310 u120 120),Z1744,Z1744⟩,⟨Z2497,Z5984,Z2497,Z2497⟩,⟨Z3611,Z6921,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3877,Z7308,(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z4772 u76 76),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1951,(R Z5549 u93 93),Z1951,Z1951⟩,⟨(R u62 Z2780 62),Z6384,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R Z7547 u99 99),(R u7 Z335 7)⟩,⟨(R u90 Z1316 90),Z4930,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u57 Z2093 57),Z5670,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3022 57),Z6656,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4422,Z7708,Z618⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5222 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2348,(R (R Z5820 u109 109) u120 120),Z2348,Z2348⟩,⟨Z3386,Z6817,Z3386,Z3386⟩⟩,⟨⟨Z788,Z4582,Z788,Z788⟩,⟨(R Z1787 u43 43),Z5436,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2547 121),Z6052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z6971,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,(R Z3984 u76 76),(R Z7358 u28 28),Z163⟩,⟨Z1102,(R (R (R Z4823 u76 76) u93 93) u120 120),Z1102,Z1102⟩,⟨Z1975,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1975,Z1975⟩,⟨(R u63 Z2830 63),(R Z6456 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4240 u117 117),(R Z7588 u28 28),(R u71 Z367 71)⟩,⟨Z1376,Z4979,Z1376,Z1376⟩,⟨(R Z2183 u122 122),(R Z5699 u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),(R Z6724 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4456 u117 117),(R Z7744 u28 28),(R Z675 u10 10)⟩,⟨(R Z1654 u94 94),Z5245,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2394 126),(R (R Z5847 u117 117) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R Z6844 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z830 1),(R Z4643 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R u52 Z2619 52),Z6188,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3708,(R Z7016 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7216,(R u65 Z21 65)⟩,⟨(R u20 Z919 20),Z4688,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1873,(R Z5509 u93 93),Z1873,Z1873⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z6268 u99 99),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩⟩,⟨⟨Z268,(R Z4030 u76 76),Z7457,Z268⟩,⟨(R u7 Z1145 7),(R (R Z4856 u76 76) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨(R Z2902 u64 64),(R Z6533 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4356 u117 117),(R Z7617 u99 99),(R u74 Z484 74)⟩,⟨Z1459,(R Z5013 u109 109),Z1459,Z1459⟩,⟨Z2258,Z5741,Z2258,Z2258⟩,⟨(R u126 Z3303 126),Z6780,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4504 u120 120),Z7812,(R u7 Z723 7)⟩,⟨Z1723,Z5292,Z1723,Z1723⟩,⟨(R Z2478 u64 64),Z5918,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z6877,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R Z7253 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z982 20),(R Z4724 u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1924,(R Z5530 u93 93),Z1924,Z1924⟩,⟨Z2729,Z6332,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z317 7),(R Z4091 u109 109),Z7516,(R u7 Z317 7)⟩,⟨Z1222,(R (R Z4886 u76 76) u120 120),Z1222,Z1222⟩,⟨Z2067,(R Z5644 u120 120),Z2067,Z2067⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,(R Z4403 u93 93),Z7663,Z555⟩,⟨Z1556,(R Z5047 u117 117),Z1556,Z1556⟩,⟨Z2282,Z5772,Z2282,Z2282⟩,⟨Z3353,Z6802,Z3353,Z3353⟩⟩,⟨⟨Z771,(R Z4558 u109 109),Z771,Z771⟩,⟨Z1752,(R Z5421 u93 93),Z1752,Z1752⟩,⟨Z2501,Z6000,Z2501,Z2501⟩,⟨Z3616,Z6926,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7322 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z4781 u76 76) u120 120),Z1076,Z1076⟩,⟨Z1955,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1955,Z1955⟩,⟨(R u62 Z2787 62),Z6408,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4199 u93 93),Z7567,(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4954,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5684 u109 109) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3048 121),Z6680,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z4437 u109 109),Z7722,Z625⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5228 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),(R Z5826 u109 109),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3424,(R Z6822 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z800,(R Z4624 u109 109),Z800,Z800⟩,⟨(R Z1791 u43 43),(R Z5440 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2572 52),(R Z6064 u28 28),(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3665,Z6979,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3996 u76 76) u93 93),Z7398,(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,(R Z4832 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2839 63),Z6472,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z387,Z4248,(R Z7592 u28 28),Z387⟩,⟨Z1386,Z4986,Z1386,Z1386⟩,⟨(R u107 Z2222 107),(R Z5705 u120 120),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3195 126),Z6750,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 Z679 74),Z4463,(R (R Z7751 u28 28) u99 99),(R u74 Z679 74)⟩,⟨Z1659,(R Z5255 u120 120),Z1659,Z1659⟩,⟨Z2405,Z5855,Z2405,Z2405⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),Z4655,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u52 Z1834 52),(R (R Z5484 u109 109) u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2630,Z6204,Z2630,Z2630⟩,⟨Z3725,Z7174,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7185,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4663 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1855,(R Z5491 u120 120),Z1855,Z1855⟩,⟨(R (R Z2663 u99 99) u116 116),Z6224,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4004 u76 76),(R Z7413 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4838 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5595 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6493 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4322,Z7600,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1392,(R Z4994 u109 109),Z1392,Z1392⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5725 u109 109),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 Z3207 126),(R Z6757 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4482 u109 109),(R Z7765 u28 28),(R u74 Z696 74)⟩,⟨(R u1 Z1677 1),(R Z5269 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2432 107),(R Z5864 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,Z6858,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R Z7228 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4702,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1893,(R Z5515 u93 93),Z1893,Z1893⟩,⟨(R u52 Z2680 52),Z6292,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z288,(R Z4042 u76 76),(R Z7491 u28 28),Z288⟩,⟨(R u20 Z1187 20),(R (R Z4864 u76 76) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2042,(R (R Z5629 u109 109) u120 120),Z2042,Z2042⟩,⟨(R u57 Z2939 57),(R Z6556 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z496,Z4363,Z7634,Z496⟩,⟨(R Z1471 u61 61),(R Z5030 u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2264 u43 43),(R Z5748 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3322,(R Z6786 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z740 71),(R Z4523 u109 109),Z7843,(R u71 Z740 71)⟩,⟨Z1732,(R Z5300 u120 120),Z1732,Z1732⟩,⟨Z2486,Z5950,Z2486,Z2486⟩,⟨Z3593,Z6909,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3864,Z7268,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1032,(R Z4745 u76 76),Z1032,Z1032⟩,⟨Z1930,(R (R Z5539 u93 93) u120 120),Z1930,Z1930⟩,⟨(R Z2741 u61 61),Z6356,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4103,(R Z7527 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z4895 u76 76) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2078,Z5656,Z2078,Z2078⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R (R Z4408 u93 93) u117 117),(R Z7692 u28 28),Z599⟩,⟨(R u63 Z1566 63),(R Z5054 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2306,Z5781,Z2306,Z2306⟩,⟨Z3375,Z6809,Z3375,Z3375⟩⟩,⟨⟨Z778,Z4570,Z778,Z778⟩,⟨Z1758,(R (R Z5427 u93 93) u117 117),Z1758,Z1758⟩,⟨Z2506,Z6020,Z2506,Z2506⟩,⟨Z3632,Z6948,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3886,Z7332,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z4805 u76 76) u109 109),Z1082,Z1082⟩,⟨Z1963,(R Z5570 u93 93),Z1963,Z1963⟩,⟨(R u126 Z2816 126),Z6428,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4212,Z7575,(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R Z4966 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2161 u10 10),(R Z5690 u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6716,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z652,Z4447,(R (R Z7734 u28 28) u99 99),Z652⟩,⟨Z1638,Z5235,Z1638,Z1638⟩,⟨(R u62 Z2367 62),(R (R Z5833 u109 109) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,Z6834,Z3443,Z3443⟩⟩,⟨⟨Z808,(R Z4632 u109 109),Z808,Z808⟩,⟨Z1822,(R Z5451 u120 120),Z1822,Z1822⟩,⟨Z2605,Z6084,Z2605,Z2605⟩,⟨Z3675,(R Z6993 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3741,Z7193,(R u1 Z14 1)⟩,⟨(R u90 Z895 90),Z4668,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1865 u99 99) u116 116),Z5497,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 Z2668 52),Z6244,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4018 u76 76) u109 109),(R Z7434 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4843 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z5602,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2879 52),Z6504,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4338 u109 109),(R Z7605 u99 99),(R u65 Z427 65)⟩,⟨Z1427,(R Z4999 u120 120),Z1427,Z1427⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5730 u109 109),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u63 Z3230 63),Z6766,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4490,Z7787,(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5274 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2458,Z5878,Z2458,Z2458⟩,⟨Z3524,(R Z6864 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7243,(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R (R Z4712 u117 117) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1898,(R Z5519 u93 93),Z1898,Z1898⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6305,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z296,Z4056,Z7497,Z296⟩,⟨(R u20 Z1194 20),(R (R Z4877 u76 76) u109 109),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2052,(R Z5634 u117 117),Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z6573 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4372 u93 93),(R Z7646 u28 28),(R Z518 u43 43)⟩,⟨(R u62 Z1510 62),Z5036,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2270 107),(R (R Z5764 u109 109) u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,Z6794,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),Z4535,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,Z5305,Z1740,Z1740⟩,⟨Z2491,Z5972,Z2491,Z2491⟩,⟨Z3608,Z6918,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,Z7296,(R u65 Z67 65)⟩,⟨Z1046,(R Z4749 u76 76),Z1046,Z1046⟩,⟨Z1948,(R Z5545 u93 93),Z1948,Z1948⟩,⟨Z2772,Z6372,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),(R Z4111 u120 120),Z7535,(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4901 u76 76) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2082 u120 120),Z5666,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6640 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z606,(R Z4414 u93 93),Z7700,Z606⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5214 u109 109),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2318 u61 61),(R Z5817 u109 109),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3382,Z6813,Z3382,Z3382⟩⟩,⟨⟨Z783,(R Z4578 u120 120),Z783,Z783⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u121 Z2535 121),Z6041,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,Z6962,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,(R Z3974 u76 76),(R Z7343 u28 28),Z159⟩,⟨Z1098,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1098,Z1098⟩,⟨Z1972,(R (R Z5577 u93 93) u117 117),Z1972,Z1972⟩,⟨Z2826,Z6448,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z364 71),Z4227,(R Z7581 u99 99),(R u71 Z364 71)⟩,⟨Z1373,(R Z4972 u93 93),Z1373,Z1373⟩,⟨(R u74 Z2175 74),(R Z5695 u120 120),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R Z3120 u122 122),Z6720,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z666,Z4452,(R Z7740 u28 28),Z666⟩,⟨Z1650,Z5241,Z1650,Z1650⟩,⟨(R u126 Z2390 126),Z5841,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,(R Z6840 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4639 u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1826 52),Z5467,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2611 u122 122),Z6176,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3691,Z7003,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7204,(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R Z4683 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R Z5503 u117 117) u120 120),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u52 Z2672 52),(R Z6256 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z262,(R Z4024 u76 76),(R (R Z7446 u28 28) u99 99),Z262⟩,⟨(R u7 Z1139 7),(R Z4847 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5611,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z6520,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z473 74),Z4343,(R Z7613 u99 99),(R u74 Z473 74)⟩,⟨Z1450,Z5006,Z1450,Z1450⟩,⟨Z2255,Z5736,Z2255,Z2255⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6772 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4496,(R Z7800 u99 99),(R u7 Z719 7)⟩,⟨Z1712,(R (R Z5288 u109 109) u117 117),Z1712,Z1712⟩,⟨Z2472,Z5902,Z2472,Z2472⟩,⟨Z3533,Z6870,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3833,(R Z7249 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z976 20),(R Z4716 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5527 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2723,Z6320,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z305 7),Z4071,(R Z7512 u28 28),(R u7 Z305 7)⟩,⟨(R u20 Z1200 20),(R Z4883 u76 76),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2057,(R Z5639 u117 117),Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4392 u93 93) u109 109),(R Z7653 u99 99),(R Z540 u76 76)⟩,⟨Z1553,Z5040,Z1553,Z1553⟩,⟨(R u107 Z2276 107),Z5769,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3341,Z6798,Z3341,Z3341⟩⟩,⟨⟨Z758,(R Z4544 u120 120),Z758,Z758⟩,⟨Z1746,(R Z5418 u93 93),Z1746,Z1746⟩,⟨Z2498,Z5988,Z2498,Z2498⟩,⟨Z3613,(R Z6922 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,Z7309,(R u65 Z71 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4774 u76 76),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1952,(R (R Z5559 u93 93) u109 109),Z1952,Z1952⟩,⟨(R u62 Z2781 62),Z6392,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4195,(R Z7548 u99 99),(R u7 Z336 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z4934 u120 120),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5681 u109 109),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6660,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z620,Z4423,(R Z7713 u99 99),Z620⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5223 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u62 Z2351 62),(R Z5821 u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩,⟨⟨Z794,Z4583,Z794,Z794⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z6972 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3990 u76 76),(R Z7359 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R (R Z4824 u76 76) u93 93),Z1103,Z1103⟩,⟨Z1976,(R (R Z5582 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u63 Z2833 63),Z6460,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4243 u120 120),(R Z7589 u28 28),(R u71 Z368 71)⟩,⟨Z1379,(R Z4983 u109 109),Z1379,Z1379⟩,⟨(R u107 Z2216 107),Z5700,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3192 62),Z6727,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z676,(R Z4458 u120 120),(R Z7747 u28 28),Z676⟩,⟨(R Z1655 u94 94),Z5251,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2401,(R Z5848 u117 117),Z2401,Z2401⟩,⟨Z3458,(R Z6847 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R Z4644 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1830 52),(R Z5481 u109 109),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2620 52),Z6192,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3710,Z7022,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7217 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z4695 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1876,(R Z5510 u93 93),Z1876,Z1876⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6272,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩⟩,⟨⟨Z269,(R Z4031 u76 76),Z7464,Z269⟩,⟨(R u7 Z1146 7),(R Z4857 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,(R Z5625 u109 109),Z2032,Z2032⟩,⟨(R u57 Z2933 57),(R Z6536 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4358 u120 120),Z7622,(R u90 (R u74 Z485 74) 90)⟩,⟨Z1461,Z5014,Z1461,Z1461⟩,⟨Z2259,(R Z5743 u117 117),Z2259,Z2259⟩,⟨(R u126 Z3306 126),Z6782,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4506,(R Z7822 u99 99),(R u7 Z725 7)⟩,⟨Z1724,(R Z5294 u117 117),Z1724,Z1724⟩,⟨(R Z2480 u64 64),(R Z5926 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3574,Z6878,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7261,(R u1 Z41 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z4734 u76 76),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1925,(R (R Z5534 u93 93) u109 109),Z1925,Z1925⟩,⟨Z2731,Z6336,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z318 71),(R Z4092 u109 109),Z7518,(R u71 Z318 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z4887 u76 76),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2069,Z5645,Z2069,Z2069⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z564,(R Z4404 u93 93),(R Z7672 u99 99),Z564⟩,⟨(R u63 Z1557 63),(R Z5048 u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2285,(R Z5775 u117 117),Z2285,Z2285⟩,⟨Z3355,Z6805,Z3355,Z3355⟩⟩,⟨⟨Z773,(R Z4560 u109 109),Z773,Z773⟩,⟨Z1753,(R (R Z5423 u93 93) u109 109),Z1753,Z1753⟩,⟨Z2502,(R Z6004 u99 99),Z2502,Z2502⟩,⟨Z3617,Z6927,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,Z7323,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z4782 u76 76),Z1077,Z1077⟩,⟨Z1956,(R (R Z5564 u93 93) u109 109),Z1956,Z1956⟩,⟨(R u62 Z2789 62),(R Z6412 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R Z7568 u28 28),(R u7 Z340 7)⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5685 u109 109),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6688,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4438 u109 109),Z7723,(R Z646 u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5229 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),(R (R Z5828 u109 109) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,(R Z6829 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z804,(R Z4627 u109 109),Z804,Z804⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨(R u52 Z2576 52),Z6068,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3666,(R Z6982 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3998 u76 76),Z7400,(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R Z4833 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5590 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2842 63),Z6476,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4315 u93 93),(R Z7593 u28 28),(R u1 Z398 1)⟩,⟨Z1388,(R Z4987 u117 117),Z1388,Z1388⟩,⟨(R u107 Z2225 107),(R Z5709 u109 109),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3197 126),Z6751,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z680,Z4464,(R (R Z7753 u28 28) u99 99),Z680⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2409 63),(R (R Z5857 u117 117) u120 120),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3472,Z6851,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z849 65),Z4656,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1835 52),(R (R Z5485 u109 109) u120 120),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2632,(R Z6208 u99 99),Z2632,Z2632⟩,⟨Z3727,(R Z7178 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7189,(R u1 Z6 1)⟩,⟨Z864,(R Z4664 u120 120),Z864,Z864⟩,⟨Z1857,Z5492,Z1857,Z1857⟩,⟨(R (R Z2664 u99 99) u116 116),Z6232,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4008 u76 76),Z7419,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4839 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1995 7),Z5596,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6496 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4328,Z7601,(R u74 (R u65 Z421 65) 74)⟩,⟨Z1393,Z4995,Z1393,Z1393⟩,⟨(R u107 Z2238 107),(R Z5726 u109 109),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6758,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4484 u109 109),Z7771,(R Z702 u94 94)⟩,⟨(R u1 Z1678 1),Z5270,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u107 Z2434 107),(R Z5866 u120 120),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3517,Z6859,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7239,(R u65 Z27 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4703,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1894,(R Z5516 u93 93),Z1894,Z1894⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6296,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z293,(R Z4043 u76 76),Z7492,Z293⟩,⟨(R u20 Z1189 20),(R (R Z4865 u76 76) u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2044,(R Z5630 u109 109),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z6560 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,Z4364,(R Z7636 u99 99),Z499⟩,⟨(R Z1472 u61 61),(R Z5031 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2267 u43 43),(R Z5750 u120 120),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3324,Z6789,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z742 71),(R Z4524 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨Z2487,Z5956,Z2487,Z2487⟩,⟨Z3594,Z6911,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7273 u99 99),(R u65 Z64 65)⟩,⟨Z1038,(R Z4746 u76 76),Z1038,Z1038⟩,⟨Z1931,(R Z5540 u93 93),Z1931,Z1931⟩,⟨(R Z2743 u61 61),Z6360,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4107 u117 117),Z7531,(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z4896 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),(R Z5660 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6628,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z602,(R (R Z4409 u93 93) u120 120),Z7697,Z602⟩,⟨(R u63 Z1568 63),(R Z5208 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2310,(R (R Z5783 u117 117) u120 120),Z2310,Z2310⟩,⟨Z3376,Z6810,Z3376,Z3376⟩⟩,⟨⟨Z779,Z4571,Z779,Z779⟩,⟨Z1759,(R (R Z5428 u93 93) u120 120),Z1759,Z1759⟩,⟨Z2507,Z6028,Z2507,Z2507⟩,⟨Z3633,Z6950,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3907,(R Z7333 u28 28),Z141⟩,⟨Z1086,(R (R Z4809 u76 76) u117 117),Z1086,Z1086⟩,⟨Z1965,(R (R Z5573 u93 93) u117 117),Z1965,Z1965⟩,⟨(R u126 Z2818 126),Z6432,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4216,Z7577,(R u71 Z361 71)⟩,⟨(R Z1366 u28 28),(R Z4967 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2162 u10 10),Z5691,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3116,Z6717,Z3116,Z3116⟩⟩,⟨⟨Z654,Z4448,(R Z7735 u28 28),Z654⟩,⟨Z1640,Z5237,Z1640,Z1640⟩,⟨(R u62 Z2368 62),(R (R Z5835 u109 109) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z6835,Z3445,Z3445⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4633 u109 109) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1823,Z5452,Z1823,Z1823⟩,⟨(R (R Z2607 u116 116) u122 122),Z6092,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3679,(R (R Z6994 u28 28) u99 99),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,Z7197,(R u1 Z15 1)⟩,⟨Z897,Z4675,Z897,Z897⟩,⟨(R Z1866 u99 99),(R Z5499 u117 117),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u52 Z2669 52),Z6245,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4020 u76 76) u109 109),Z7435,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4844 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z5606,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2882,(R Z6508 u99 99),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z430 65),(R Z4339 u109 109),Z7607,(R u65 Z430 65)⟩,⟨(R u90 Z1433 90),Z5000,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u63 Z3231 63),Z6767,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z713 7),Z4492,Z7791,(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5275,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z5886,Z2459,Z2459⟩,⟨Z3527,(R Z6865 u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,Z7244,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R Z4713 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5524 u93 93) u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6308,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z297,Z4063,Z7500,Z297⟩,⟨(R u20 Z1195 20),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2053,(R Z5635 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z6576 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4380 u93 93),(R Z7648 u28 28),(R Z519 u43 43)⟩,⟨(R u62 Z1515 62),Z5037,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2271 107),(R (R Z5765 u109 109) u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z749 71),Z4536,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R (R Z5307 u117 117) u120 120),Z1741,Z1741⟩,⟨Z2493,Z5976,Z2493,Z2493⟩,⟨Z3609,Z6919,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7297 u28 28),(R u65 Z68 65)⟩,⟨Z1047,(R Z4769 u76 76),Z1047,Z1047⟩,⟨Z1949,(R (R Z5547 u93 93) u117 117),Z1949,Z1949⟩,⟨(R u62 Z2774 62),(R Z6376 u99 99),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4112 u120 120),(R Z7539 u99 99),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1276 121),Z4924,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6644 u99 99),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z609,(R Z4415 u93 93),Z7701,Z609⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5215,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2319 u61 61),(R Z5818 u109 109),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3384,Z6814,Z3384,Z3384⟩⟩,⟨⟨Z784,(R Z4579 u120 120),Z784,Z784⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R u121 Z2541 121),Z6044,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z6964 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z3976 u76 76),(R Z7356 u28 28),(R u20 Z160 20)⟩,⟨Z1100,(R (R Z4820 u76 76) u93 93),Z1100,Z1100⟩,⟨Z1973,(R (R Z5578 u93 93) u120 120),Z1973,Z1973⟩,⟨(R u63 Z2827 63),Z6452,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4228,Z7584,(R u71 Z365 71)⟩,⟨Z1374,(R (R Z4975 u93 93) u117 117),Z1374,Z1374⟩,⟨(R u74 Z2177 74),Z5696,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6721 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z667,(R Z4454 u117 117),(R (R Z7741 u28 28) u99 99),Z667⟩,⟨Z1651,(R Z5243 u117 117),Z1651,Z1651⟩,⟨(R u126 Z2391 126),(R Z5844 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,(R (R Z6841 u28 28) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4640 u109 109) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R Z5469 u117 117),Z1827,Z1827⟩,⟨(R (R Z2612 u116 116) u122 122),Z6180,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3696,Z7005,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7206,(R u65 Z19 65)⟩,⟨(R u90 Z910 90),(R Z4684 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1870 u116 116),(R Z5504 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6260,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩⟩,⟨⟨Z265,(R Z4026 u76 76),(R Z7448 u28 28),Z265⟩,⟨(R u7 Z1141 7),(R Z4852 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z5613 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2890 52),Z6524,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4344,(R Z7614 u99 99),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1455,(R Z5009 u120 120),Z1455,Z1455⟩,⟨Z2256,(R Z5739 u117 117),Z2256,Z2256⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6775,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4500 u117 117),Z7804,(R u7 Z720 7)⟩,⟨Z1717,(R (R Z5289 u109 109) u120 120),Z1717,Z1717⟩,⟨(R Z2475 u64 64),Z5906,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,Z6874,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,(R Z7251 u28 28),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4722 u120 120),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5528 u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2725,(R Z6324 u99 99),Z2725,Z2725⟩⟩,⟨⟨(R u7 Z306 7),Z4074,Z7513,(R u7 Z306 7)⟩,⟨Z1202,(R Z4884 u76 76),Z1202,Z1202⟩,⟨Z2058,(R Z5640 u120 120),Z2058,Z2058⟩,⟨(R u121 Z2956 121),Z6585,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4393 u93 93),Z7655,Z551⟩,⟨Z1554,(R Z5044 u120 120),Z1554,Z1554⟩,⟨Z2279,(R Z5770 u117 117),Z2279,Z2279⟩,⟨Z3351,(R Z6799 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z768,Z4546,Z768,Z768⟩,⟨Z1749,(R Z5419 u93 93),Z1749,Z1749⟩,⟨Z2499,(R Z5992 u28 28),Z2499,Z2499⟩,⟨Z3614,Z6923,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7311,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4777 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1953,(R (R Z5561 u93 93) u109 109),Z1953,Z1953⟩,⟨(R u62 Z2783 62),Z6400,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R Z7549 u99 99),(R u7 Z337 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z4935,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2117 121),(R Z5682 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6664,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4431,(R Z7714 u99 99),Z621⟩,⟨Z1606,(R Z5224 u93 93),Z1606,Z1606⟩,⟨(R u62 Z2354 62),(R Z5823 u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z6819 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z798,Z4584,Z798,Z798⟩,⟨(R Z1789 u43 43),Z5438,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2556 u117 117),Z6057,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,Z6973,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3991 u76 76),Z7364,(R Z189 u76 76)⟩,⟨Z1105,(R Z4826 u76 76),Z1105,Z1105⟩,⟨Z1977,(R (R Z5584 u93 93) u120 120),Z1977,Z1977⟩,⟨(R u63 Z2834 63),Z6464,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4244 u120 120),(R (R Z7590 u28 28) u99 99),(R u71 Z369 71)⟩,⟨Z1381,Z4984,Z1381,Z1381⟩,⟨(R u107 Z2219 107),(R (R Z5702 u117 117) u120 120),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u62 Z3193 62),Z6748,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4459 u120 120),(R (R Z7749 u28 28) u99 99),(R Z677 u10 10)⟩,⟨(R Z1656 u94 94),Z5253,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2403,(R Z5850 u120 120),Z2403,Z2403⟩,⟨Z3469,Z6848,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),Z4652,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,(R Z5482 u109 109),Z1831,Z1831⟩,⟨(R u52 Z2623 52),(R Z6196 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3713,Z7024,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7218,(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z4696 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1879,(R Z5511 u93 93),Z1879,Z1879⟩,⟨(R u52 Z2677 52),Z6276,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z270,(R (R Z4038 u76 76) u120 120),(R Z7471 u99 99),Z270⟩,⟨(R u7 Z1148 7),(R Z4861 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R Z5626 u109 109),Z2035,Z2035⟩,⟨(R u57 Z2935 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4359 u120 120),Z7623,(R u90 (R u74 Z486 74) 90)⟩,⟨Z1464,(R Z5018 u120 120),Z1464,Z1464⟩,⟨Z2260,(R Z5744 u120 120),Z2260,Z2260⟩,⟨Z3319,(R Z6783 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),Z4508,(R Z7823 u99 99),(R u71 Z733 71)⟩,⟨Z1726,(R Z5295 u120 120),Z1726,Z1726⟩,⟨Z2481,Z5930,Z2481,Z2481⟩,⟨Z3575,Z6880,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7262,(R u1 Z42 1)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4739 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1926,(R Z5535 u93 93),Z1926,Z1926⟩,⟨Z2735,Z6340,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4095,Z7519,(R u71 Z319 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4889 u76 76),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2071,(R (R Z5647 u117 117) u120 120),Z2071,Z2071⟩,⟨(R u121 Z2960 121),(R Z6604 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R Z4405 u93 93) u117 117),(R Z7688 u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1560 63),Z5049,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2294 u76 76),(R Z5776 u120 120),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3359,Z6806,Z3359,Z3359⟩⟩,⟨⟨Z774,Z4564,Z774,Z774⟩,⟨Z1754,(R Z5424 u93 93),Z1754,Z1754⟩,⟨Z2503,Z6008,Z2503,Z2503⟩,⟨Z3618,Z6929,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R Z7325 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,(R (R Z4799 u76 76) u93 93),Z1078,Z1078⟩,⟨Z1957,(R Z5566 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2790 62),Z6416,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4204,Z7569,(R u7 Z341 7)⟩,⟨Z1358,(R Z4958 u109 109),Z1358,Z1358⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6700,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4439 u109 109),Z7726,(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5231 u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2362 62),(R (R Z5829 u109 109) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3427,Z6830,Z3427,Z3427⟩⟩,⟨⟨(R Z805 u76 76),(R Z4628 u109 109),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,Z5447,Z1819,Z1819⟩,⟨Z2585,Z6072,Z2585,Z2585⟩,⟨Z3668,Z6983,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,(R Z3999 u76 76),Z7402,Z194⟩,⟨Z1115,(R (R Z4834 u76 76) u117 117),Z1115,Z1115⟩,⟨(R u7 Z1987 7),Z5591,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2843 63),Z6480,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4316 u93 93),(R Z7594 u28 28),(R u1 Z404 1)⟩,⟨Z1389,(R Z4988 u120 120),Z1389,Z1389⟩,⟨(R u107 Z2228 107),Z5710,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3198 126),Z6753,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u74 Z683 74),Z4470,(R Z7754 u28 28),(R u74 Z683 74)⟩,⟨(R u1 Z1666 1),(R Z5264 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2415 63),(R Z5858 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3475,Z6852,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z851 65),(R Z4659 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z5486 u109 109),Z1836,Z1836⟩,⟨(R (R Z2660 u99 99) u116 116),Z6212,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3729,Z7179,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38263 ok38263)
