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
private def s29579 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478823964700) (lf 90117) (lf 90117)) (node (lf 58827831877675) (lf 918828887084318764) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1035951067114553440) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946225) (lf 7010501423015074758682) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 24740957921293) (lf 1116998268757737483) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466515) (lf 864791190053584950) (lf 1466515) (lf 1466515)) (node (lf 990910679573217476) (lf 1130534358420930582) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014640652350) (lf 936849889374634032) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 123151745499194) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 138001461477438) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 35736342732825) (lf 126451354222616) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503843529) (lf 8486511190180933402696) (lf 15503843529) (lf 15503843529)) (node (lf 16577781927) (lf 972878683709308936) (lf 16577781927) (lf 16577781927)) (lf 3408241))) (node (node (node (lf 1597579) (lf 94567328989228) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 137998776573974) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 7010501426313609642016) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1035940071326973963) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 8265096208204882935862) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 1130494776672829472) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 864785690750451736) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 7822320312737077985344) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 1130525565817438282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277119)) (node (node (lf 1008911880453079196) (lf 85767947239452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14027399365) (lf 112157702963276) (lf 14027399365) (lf 14027399365)) (node (lf 991333) (lf 6493947545257412608012) (lf 991333) (lf 991333)) (lf 3441021))) (node (node (node (lf 1155205) (lf 100063074762763) (lf 1155205) (lf 1155205)) (node (lf 1062946280693907596) (lf 1008900880974168108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 1130514566271811592) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974903) (lf 8781397866791225835556) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 123151745499147) (lf 3288473609) (lf 3288473609)) (node (lf 34638710399019) (lf 1035927976967716918) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711950553) (lf 1130507971080994852) (lf 16711950553) (lf 16711950553)) (lf 3260687)) (node (node (lf 10478164998020038606860) (lf 7114014744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 1008911876090445888) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 828747002958528520) (lf 141302345441441) (lf 141302345441441)) (lf 3457357)) (node (node (lf 12013887651) (lf 8265060165114212745244) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 116555749474388) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355929156955920744490) (lf 828759097855049740) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 9328607256))) (node (node (node (lf 109960827576452) (lf 7516667911) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288702993) (lf 1116987273641803820) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 882806693175001126) (lf 893021) (lf 893021))) (node (node (lf 1812127763) (lf 123154631311456) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 109957203165242) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130507971483648042) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 6375596059) (lf 1008918473160097816) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 105560633327680) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 8781388844198808289288) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835)) (node (node (lf 12215181474) (lf 9150593952646429409308) (lf 12215181474) (lf 12215181474)) (node (lf 44535388872717) (lf 1035951066443415642) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307430383788) (lf 7010501420816051503126) (lf 130307430383788) (lf 130307430383788)) (lf 774704907143184412)))) (node (node (node (node (lf 155659) (lf 94561892663307) (lf 155659) (lf 155659)) (node (lf 90068884532267570048622602) (lf 94565516656684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 1117015860944175200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510795824) (lf 828755800259641370) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000834017446539126980612) (lf 1008916274136809479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515699) (lf 864791191127326774) (lf 1515699) (lf 1515699)) (node (lf 1827033) (lf 765696606900404250) (lf 1827033) (lf 1827033)) (node (lf 17248821441) (lf 7674701315354766327856) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256524826167014998022) (lf 136347495776263) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187619047702560) (lf 1026943867054456890) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6376087631) (lf 138003608961118) (lf 6376087631) (lf 6376087631)) (lf 3309873)) (node (node (lf 53330676293657) (lf 136347495825432) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663258818) (lf 8486529204579442917448) (lf 126457663258818) (lf 126457663258818)) (node (lf 6913040457) (lf 7453367386077380771848) (lf 6913040457) (lf 6913040457)) (lf 3391859))) (node (node (node (lf 873787397950750852) (lf 1116987274916986924) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90673421238057828838834188) (lf 918828888023990316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 138001460928574) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 828759099197227040) (lf 2056419) (lf 2056419))) (node (node (lf 1302673) (lf 112159515082828) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 138001058627616) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 8191291225207982391364) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897477251082) (lf 1026915279751708696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 8486403099391829803072) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 1130525566756962392) (lf 123710025212121) (lf 123710025212121)) (lf 3408193)) (node (node (lf 1335331) (lf 7379562406379015110684) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 8486529206778466173004) (lf 14027399305) (lf 14027399305)) (node (lf 925769) (lf 8191048000041778364428) (lf 925769) (lf 925769)) (lf 3359103))) (node (node (node (lf 1613957) (lf 105557411708935) (lf 1613957) (lf 1613957)) (node (lf 4228259887) (lf 1116987273641672748) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1130534357481406472) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 7010555471708161441828) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 126450683035659) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115739) (lf 1116992771199942710) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762026697) (lf 1130534359360454692) (lf 136903762026697) (lf 136903762026697)) (lf 3211543)) (node (node (lf 10537361549) (lf 1026926274868150296) (lf 10537361549) (lf 10537361549)) (node (lf 55531042054213) (lf 105560633196608) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 6051252706886319079432) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244369)) (node (node (lf 11611185315) (lf 954848888949997596) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1008922871877861460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742821) (lf 909828289194442764) (lf 7315742821) (lf 7315742821)) (lf 112159514787864))) (node (node (node (lf 109960827576452) (lf 136348770959418) (lf 109960827576452) (lf 109960827576452)) (node (lf 7583834161) (lf 918834384642457654) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 1130488178931875862) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 999900283486847014) (lf 2105595) (lf 2105595))) (node (node (lf 1269907) (lf 1117015862219309152) (lf 1269907) (lf 1269907)) (node (lf 4362592315) (lf 1117002666804314170) (lf 4362592315) (lf 4362592315)) (node (lf 6241869853) (lf 1130525563669954602) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 10805829787) (lf 116555749425176) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 918844282663174216) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7969741112153366380552) (lf 125909316706469) (lf 125909316706469)) (lf 3539291)) (node (node (lf 3288653861) (lf 85769424027676) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114897932) (lf 1035953265466703962) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929871) (lf 7010555464011580047382) (lf 62129856929871) (lf 62129856929871)) (lf 864776894657298443)))) (node (node (node (node (lf 548899) (lf 918828891312324652) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 864785692495446060) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 1117018059967381604) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 909828290133966874) (lf 958515) (lf 958515))) (node (node (lf 6346382602072256233604) (lf 109960491778120) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 1777815) (lf 1130507970409906202) (lf 1777815) (lf 1777815)) (node (lf 3227907) (lf 936853188446388286) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 136348770959472) (lf 12282224791) (lf 12282224791)) (node (lf 106115691389089) (lf 125351439925306) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321375) (lf 1130517868430622782) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 87046201075363972919787536) (lf 7084369465202851627036) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120437257) (lf 1035937872975020104) (lf 44535120437257) (lf 44535120437257)) (node (lf 925799) (lf 8781532959386884407304) (lf 925799) (lf 925799)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 864791188308672523) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 918828889500385324) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1130488177992351752) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 936849888300892192) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 1026937272601968724) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 100062672404534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287234073) (lf 1130517866417356832) (lf 53332287234073) (lf 53332287234073)) (lf 3178765)) (node (node (lf 85772310036618) (lf 864791188308672536) (lf 85772310036618) (lf 85772310036618)) (node (lf 1614019) (lf 8265060184905422045248) (lf 1614019) (lf 1614019)) (node (lf 123710025179297) (lf 6124949611188743929864) (lf 123710025179297) (lf 123710025179297)) (lf 3522881)) (node (node (lf 6644129827) (lf 864776897878818844) (lf 6644129827) (lf 6644129827)) (node (lf 119310502109321) (lf 1035940071998275660) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930565173291) (lf 6494001588452941152268) (lf 59930565173291) (lf 59930565173291)) (lf 3473791))) (node (node (node (lf 319495) (lf 116557561364538) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 1130491476795719692) (lf 123709085556881) (lf 123709085556881)) (node (lf 2039929) (lf 972878685588357156) (lf 2039929) (lf 2039929))) (node (node (lf 14026940557) (lf 7516930059) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051482) (lf 954868679756480570) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 51133398212635) (lf 1130507971215212582) (lf 51133398212635) (lf 51133398212635)) (lf 3326231)) (node (node (lf 990879889489084556) (lf 1116998268757737496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 1008911876761583680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 7010483398720960593928) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 15369347237) (lf 1008892084881145884) (lf 15369347237) (lf 15369347237)) (node (lf 113263322349706) (lf 1026937270790029396) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584194637) (lf 8781559983183671934988) (lf 7584194637) (lf 7584194637)) (lf 123154631229464))) (node (node (node (lf 352267) (lf 105559156588555) (lf 352267) (lf 352267)) (node (lf 105564995944592) (lf 1026920777309962294) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632900) (lf 1130496975025029142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105565) (lf 7010555475006696325162) (lf 2105565) (lf 2105565))) (node (node (lf 1286291) (lf 125351842578443) (lf 1286291) (lf 1286291)) (node (lf 34638576148511) (lf 112157300195386) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241820749) (lf 855780694075883568) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 10671579287) (lf 7114276888) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 8486457146985404858440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909249589412) (lf 7231889363602151653384) (lf 125909249589412) (lf 125909249589412)) (lf 3490145)) (node (node (lf 401447) (lf 7084369473998944649260) (lf 401447) (lf 401447)) (node (lf 114912724082829) (lf 126451354222682) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833871) (lf 936849887629803542) (lf 61030076833871) (lf 61030076833871)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335429) (lf 94567328858156) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 864785693971841068) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1117019159479058534) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7453340374375221149722) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 112156226453515) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 9150485880549023481910) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2023647) (lf 1130522264061280282) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 936859785516154954) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 85769020735512) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197695665) (lf 7517061178) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 1130514570298343492) (lf 53332690018385) (lf 53332690018385)) (lf 3506491)) (node (node (lf 123708011454621) (lf 819740901202378780) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973352521) (lf 1117002666804641864) (lf 5973352521) (lf 5973352521)) (node (lf 8121098341) (lf 7010438364923710062604) (lf 8121098341) (lf 8121098341)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 100064886997046) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 8412670155297269645356) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 1130496974085505032) (lf 53331750395977) (lf 53331750395977)) (node (lf 958565) (lf 6494001601647080685604) (lf 958565) (lf 958565))) (node (node (lf 2214731789) (lf 116555749425163) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 1008906379203444790) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 1130494776941264932) (lf 15101272277) (lf 15101272277)) (lf 3326221)) (node (node (lf 51129505521691) (lf 1116992771199516696) (lf 51129505521691) (lf 51129505521691)) (node (lf 1663171) (lf 8412670166292385923136) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 828744803935240200) (lf 123709890961569) (lf 123709890961569)) (lf 3162443)) (node (node (lf 15235063971) (lf 8412616103305648078876) (lf 15235063971) (lf 15235063971)) (node (lf 58829174317131) (lf 1117004865827897420) (lf 58829174317131) (lf 58829174317131)) (node (lf 58830516477995) (lf 7010528436916257636364) (lf 58830516477995) (lf 58830516477995)) (lf 94560952975371))) (node (node (node (lf 4899151881) (lf 126453166161978) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 941365585509941392) (lf 792710508083281932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200477880) (lf 7010555472807673069606) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879587985) (lf 1026943869671735392) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 1035933474257109050) (lf 4094124077) (lf 4094124077)) (node (lf 12765570287955625001034) (lf 1130525563401519142) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277083)) (node (node (lf 4228128799) (lf 1035937872303685656) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1026926275673751616) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 6493992579054663139336) (lf 15369789635) (lf 15369789635)) (lf 3227993)) (node (node (lf 3691372583) (lf 1116978477548650524) (lf 3691372583) (lf 3691372583)) (node (lf 59928820162635) (lf 116555749605460) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315497005) (lf 6493974572352735019030) (lf 7315497005) (lf 7315497005)) (lf 9329049624))) (node (node (node (lf 1400971) (lf 1035933474257109003) (lf 1400971) (lf 1400971)) (node (lf 105564995944592) (lf 1116992771199549494) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916741) (lf 1130514567211335702) (lf 14295916741) (lf 14295916741)) (node (lf 7986864191) (lf 972878685991010346) (lf 7986864191) (lf 7986864191))) (node (node (lf 14295474309) (lf 126450951569419) (lf 14295474309) (lf 14295474309)) (node (lf 12886466742) (lf 1026937269984591930) (lf 12886466742) (lf 12886466742)) (node (lf 15101305037) (lf 1130522265537675312) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 14966579351) (lf 1117015860944044056) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 1035937872303833160) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449927719) (lf 8781442887394336833544) (lf 7449927719) (lf 7449927719)) (lf 3457387)) (node (node (lf 303113) (lf 819749697295401004) (lf 303113) (lf 303113)) (node (lf 121510062301381) (lf 136347495825498) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958094) (lf 828750302701420570) (lf 1958094) (lf 1958094)) (lf 85771235967004))))) (node (node (node (node (node (lf 155653) (lf 819749693805658123) (lf 155653) (lf 155653)) (node (lf 58827831894059) (lf 94564040261676) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132676) (lf 9150621011627589025888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211025) (lf 6272640667264605274138) (lf 7584211025) (lf 7584211025))) (node (node (lf 42334217805837) (lf 1116998270033264704) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 14967054547) (lf 1130491477735243802) (lf 14967054547) (lf 14967054547)) (node (lf 210014640521278) (lf 1071957878195994672) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 30238247673875) (lf 1117019160754192486) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356260913) (lf 7114276922) (lf 35738356260913) (lf 35738356260913)) (node (lf 1826911) (lf 138002266783818) (lf 1826911) (lf 1826911)) (lf 3457325)) (node (node (lf 53328528777241) (lf 1117019159478976536) (lf 53328528777241) (lf 53328528777241)) (node (lf 1892553) (lf 1008916274808094792) (lf 1892553) (lf 1892553)) (node (lf 1108016365720846502) (lf 7231979435594699227144) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457393))) (node (node (node (lf 1335443) (lf 94565516541963) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 8486403088396713525292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040730831) (lf 137999716098084) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 6494001599448057430048) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1035940073810214988) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 8412670160794827784246) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 1130496975696117792) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 7969876249829001691198) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 900814488306286616) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231119008) (lf 900825484630753344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12986944728738600517664) (lf 1130534361910591562) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3309887)) (node (node (lf 8265006124671624773776) (lf 1008892084880883740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564270277) (lf 1117004865827717196) (lf 14564270277) (lf 14564270277)) (node (lf 827465) (lf 828747003226963980) (lf 827465) (lf 827465)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 100064887177270) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 1035922479141044268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298487312) (lf 1130517864806744072) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 7010528450110397169700) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 123154631229530) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399003) (lf 1035927977370370102) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885001) (lf 1130514568150859812) (lf 16711885001) (lf 16711885001)) (lf 3293455)) (node (node (lf 10805813403) (lf 7516667928) (lf 10805813403) (lf 10805813403)) (node (lf 46734412128323) (lf 1026926274868363328) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345375905) (lf 7010456377123196321800) (lf 141302345375905) (lf 141302345375905)) (lf 3539277)) (node (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 1117009263874228308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355938164155175485482) (lf 7010555458514021908492) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 105557411430411))) (node (node (node (lf 109960827576452) (lf 7516667915) (lf 109960827576452) (lf 109960827576452)) (node (lf 7583703085) (lf 1116987273641852972) (lf 7583703085) (lf 7583703085)) (node (lf 6107603027) (lf 1130517865075179532) (lf 6107603027) (lf 6107603027)) (node (lf 892989) (lf 909828290939273254) (lf 892989) (lf 892989))) (node (node (lf 3422773267) (lf 123152819290123) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 1008916274136809530) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1130514568553513002) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 4228112407) (lf 1117004865827602456) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 1116998268758081600) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 6494001586253917896712) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 15436406946) (lf 9150611967044938924060) (lf 15436406946) (lf 15436406946)) (node (lf 100344827885064449117683724) (lf 123152416637018) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 6494001593950499291158) (lf 1957999) (lf 1957999)) (lf 819740897712504843)))) (node (node (node (node (lf 286731) (lf 864785690750451723) (lf 286731) (lf 286731)) (node (lf 90068884532267569981440010) (lf 1116987273641410604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1035953266137808996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 7674611231267590848538) (lf 974965) (lf 974965))) (node (node (lf 95118293082253) (lf 1026930675532202056) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466533) (lf 864791191529979958) (lf 1466533) (lf 1466533)) (node (lf 16577716441) (lf 1130496975293464602) (lf 16577716441) (lf 16577716441)) (node (lf 3187075) (lf 7969849220534656024624) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856673923078) (lf 136347495776267) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1441187619047604256) (lf 123152416636986) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376087583) (lf 138004682702958) (lf 6376087583) (lf 6376087583)) (lf 3359031)) (node (node (lf 87045020344130017658339344) (lf 7084324429206577840156) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646665) (lf 1026930673317609544) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877)) (lf 3252619))) (node (node (node (lf 1089541) (lf 100059450884103) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307602444) (lf 8412634126500250615852) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1827023) (lf 138003608412254) (lf 1827023) (lf 1827023)) (node (lf 2056403) (lf 7010555469509138186272) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 1008906378532306998) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 1130507970812559392) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 8781650089261079969866) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 94565516541976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 900825486107148352) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1130534362850115672) (lf 123710025212113) (lf 123710025212113)) (lf 3440961)) (node (node (lf 2885984291) (lf 864776896402423836) (lf 2885984291) (lf 2885984291)) (node (lf 14564270217) (lf 1026932872743518284) (lf 14564270217) (lf 14564270217)) (node (lf 991305) (lf 8781343810401557757964) (lf 991305) (lf 991305)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 105557411708939) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8412724198492798189612) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1130485979237498892) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 7969786163542802956324) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 126453166162010) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 1116992771199991862) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930377) (lf 1130496976098770982) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 10805813389) (lf 1035933474257109016) (lf 10805813389) (lf 10805813389)) (node (lf 55531042086981) (lf 1116998268757950528) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 6125039683181291503624) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260753)) (node (node (lf 125905692565667) (lf 8265096193911231774748) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1008922872280514644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 7453340366678639755276) (lf 7315742797) (lf 7315742797)) (lf 116557561364504))) (node (node (node (lf 1138699) (lf 900825483422728203) (lf 1138699) (lf 1138699)) (node (lf 62126769446929) (lf 954863182198292534) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728707) (lf 1130491477466808342) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 1071957877524906022) (lf 2056429) (lf 2056429))) (node (node (lf 1466515) (lf 1035953265466703883) (lf 1466515) (lf 1466515)) (node (lf 35738356211759) (lf 112156226453562) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321749) (lf 1130534359763107882) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 10805829783) (lf 1117009263874179096) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 9150503904843137646664) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 8781397851398063046664) (lf 130307497435301) (lf 130307497435301)) (lf 3277151)) (node (node (lf 2617548809) (lf 1116978477548781596) (lf 2617548809) (lf 2617548809)) (node (lf 114912724082885) (lf 125351842578522) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584211047) (lf 7969786155846221561878) (lf 7584211047) (lf 7584211047)) (lf 954848888546885643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688331354156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476942986) (lf 8265006130714777223212) (lf 11476942986) (lf 11476942986)) (node (lf 6376005711) (lf 1117018059967430756) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 936849887898239002) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 109960491827272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 8486403093894271664182) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667223) (lf 1130511268944838682) (lf 16577667223) (lf 16577667223)) (node (lf 3252619) (lf 972881985465417790) (lf 3252619) (lf 3252619))) (node (node (lf 100066162565266) (lf 900805692213133336) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691323553) (lf 1117018059967332410) (lf 106115691323553) (lf 106115691323553)) (node (lf 123160269275294) (lf 1130522266477199422) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 123705863954589) (lf 7379517370382741323804) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973286981) (lf 9150620998433449492552) (lf 5973286981) (lf 5973286981)) (node (lf 8121016393) (lf 7674755336560062316552) (lf 8121016393) (lf 8121016393)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 9150503889449974857772) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1130491476527284232) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 972878685319921696) (lf 1728691) (lf 1728691))) (node (node (lf 113260302041226) (lf 1035944469373550603) (lf 113260302041226) (lf 113260302041226)) (node (lf 9076626847213796245654) (lf 100063075057718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769369) (lf 1130522264463933472) (lf 66526963769369) (lf 66526963769369)) (lf 3195149)) (node (node (lf 86871821664394) (lf 900819985864507416) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 6272523563778688778248) (lf 141302345490641) (lf 141302345490641)) (lf 3547567)) (node (node (lf 11208532131) (lf 9150449837458353291292) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211803272) (lf 9150621000632472748108) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 59930564976683) (lf 828753600296828940) (lf 59930564976683) (lf 59930564976683)) (lf 3506559))) (node (node (node (lf 1122313) (lf 6040272907) (lf 1122313) (lf 1122313)) (node (lf 4228243495) (lf 1026915280154820652) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1130493675819008012) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264583256) (lf 7969849213937586257956) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805715081) (lf 9329049690) (lf 10805715081) (lf 10805715081)) (node (lf 11584834534455803985946) (lf 105559156588602) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 52232909905995) (lf 1130514568285077542) (lf 52232909905995) (lf 52232909905995)) (lf 3162395)) (node (node (lf 1302559) (lf 954873077803057176) (lf 1302559) (lf 1302559)) (node (lf 112713432342723) (lf 1008911877164236864) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181475939) (lf 7674566185375712411656) (lf 7181475939) (lf 7181475939)) (lf 3424597)) (node (node (lf 15369281669) (lf 1026906483659063324) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 6051225692985136201750) (lf 7584194605) (lf 7584194605)) (lf 125353654517784))) (node (node (node (lf 614411) (lf 105562445135936) (lf 614411) (lf 614411)) (node (lf 12886352044) (lf 1035927976698921014) (lf 12886352044) (lf 12886352044)) (node (lf 12544308438262711230546) (lf 1130500273559961622) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1941725) (lf 7969786166841337839658) (lf 1941725) (lf 1941725))) (node (node (lf 14295474323) (lf 125353654616164) (lf 14295474323) (lf 14295474323)) (node (lf 4228341815) (lf 1117004865827602490) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1130507971886301232) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 12819095707) (lf 1035951066443415576) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 954873079682203720) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 828759097586614280) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3514795)) (node (node (lf 319497) (lf 7379517379178834346028) (lf 319497) (lf 319497)) (node (lf 121509793849541) (lf 1117019159478976602) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960527) (lf 972878684648833046) (lf 7449960527) (lf 7449960527)) (lf 1026906483658555403)))) (node (node (node (node (lf 1597573) (lf 1008900880973791243) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 9150449846254446313516) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 136347495825514) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 7674728324857902694426) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 112159514902604) (lf 139275) (lf 139275)) (node (lf 11437512784544503480342) (lf 918834385582129206) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1826967) (lf 1130525562596212762) (lf 1826967) (lf 1826967)) (node (lf 3318163) (lf 972891881070067792) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 85769423388696) (lf 48930482233353) (lf 48930482233353)) (node (lf 141300197695649) (lf 136347495776314) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 1130534361507938372) (lf 53332690018337) (lf 53332690018337)) (lf 3522875)) (node (node (lf 123708011454609) (lf 9150404801462079504412) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852041) (lf 954875278705459276) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584129097) (lf 7453160222693544607756) (lf 7584129097) (lf 7584129097)) (lf 3375485))) (node (node (node (lf 1122437) (lf 1008906378532012043) (lf 1122437) (lf 1122437)) (node (lf 130303739076749) (lf 954857686116761644) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 1130500272620437512) (lf 62127843418185) (lf 62127843418185)) (node (lf 958549) (lf 828753601907441700) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 116557561593940) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1008906379606097974) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 1130496975964553252) (lf 14564368585) (lf 14564368585)) (lf 3162383)) (node (node (lf 10478020867438799962124) (lf 105557411708952) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1728707) (lf 954868681233039424) (lf 1728707) (lf 1728707)) (node (lf 123709890896033) (lf 7010438362724686807048) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 1008922871206723668) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535475786) (lf 7453250294686092181516) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 94567328481304))) (node (node (node (lf 79791760533807327459983364) (lf 7114014727) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362477615) (lf 1035922479812231212) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322190992) (lf 1130500272888872972) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315055288) (lf 7969786164642314584102) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14027071633) (lf 1035951066443415563) (lf 14027071633) (lf 14027071633)) (node (lf 4094124061) (lf 105560230330426) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287955625000986) (lf 1130534359494672422) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3375389)) (node (node (lf 6375612447) (lf 109958276907032) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311491) (lf 9150611986836148224064) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 828752500516749320) (lf 15369789603) (lf 15369789603)) (lf 3277145)) (node (node (lf 6912663591) (lf 8486511165991677591580) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 1117009263874359380) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 828750302432985110) (lf 15906676941) (lf 15906676941)) (lf 136347495104523))) (node (node (node (lf 1663115) (lf 105560230330379) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 7379562420672666271798) (lf 3959873587) (lf 3959873587)) (node (lf 14832836821) (lf 1130517865746268182) (lf 14832836821) (lf 14832836821)) (node (lf 7986733119) (lf 1071957877793341482) (lf 7986733119) (lf 7986733119))) (node (node (lf 1745053) (lf 126453166194790) (lf 1745053) (lf 1745053)) (node (lf 12886466718) (lf 116555346772026) (lf 12886466718) (lf 12886466718)) (node (lf 15101304989) (lf 1130525564072607792) (lf 15101304989) (lf 15101304989)) (lf 3260715)) (node (node (lf 14966841503) (lf 1035953265466703896) (lf 14966841503) (lf 14966841503)) (node (lf 1646787) (lf 109958277054536) (lf 1646787) (lf 1646787)) (node (lf 16040911075) (lf 855785093397463048) (lf 16040911075) (lf 16040911075)) (lf 3506539)) (node (node (lf 401417) (lf 819749697698054188) (lf 401417) (lf 401417)) (node (lf 130306155323589) (lf 1026943867457142880) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040902862) (lf 7010483408616565243930) (lf 16040902862) (lf 16040902862)) (lf 85769423388683))))) (node (node (node (node (node (lf 548869) (lf 819749699509993516) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1008900880973905964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 123152819372128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 80999653353768227677749252) (lf 918844284475113544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 1777875) (lf 1130493676758532122) (lf 1777875) (lf 1777875)) (node (lf 17249018081) (lf 7231979457584931782704) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238650343447) (lf 7517061131) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356162593) (lf 7516930106) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338139) (lf 138002669437008) (lf 6510338139) (lf 6510338139)) (lf 3506477)) (node (node (lf 53330676293661) (lf 7517061144) (lf 53330676293661) (lf 53330676293661)) (node (lf 1892547) (lf 1008916275210747976) (lf 1892547) (lf 1892547)) (node (lf 7584145509) (lf 7674701293364533772296) (lf 7584145509) (lf 7584145509)) (lf 3482023))) (node (node (node (lf 1597587) (lf 94567329038380) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 900814490588217388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695947) (lf 138000118751274) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 954863183674900534) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 792721503199559712) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7674755369545411149892) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 954857684640038936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231053472) (lf 8265042170506912530496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 12986944728738600452128) (lf 1130525566220091472) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 85769020981276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490495625) (lf 8486511192379956658252) (lf 13490495625) (lf 13490495625)) (node (lf 8121098313) (lf 7010456379322219577356) (lf 8121098313) (lf 8121098313)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1116992771199516683) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693858444) (lf 94565114265644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298454544) (lf 1130522262853320712) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130791) (lf 7969759141945038684196) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 125351037190155) (lf 3288604689) (lf 3288604689)) (node (lf 33539064422427) (lf 9150620988537844842550) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622493385) (lf 1130517866685792292) (lf 123709622493385) (lf 123709622493385)) (lf 3326223)) (node (node (lf 88521223397517) (lf 136347495383064) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1035933474257322048) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 7231817306008113594376) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3178833)) (node (node (lf 1351717) (lf 918820093407363100) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 8412724220483030745172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 7969786150348663422988) (lf 1941613) (lf 1941613)) (lf 105562444922904))) (node (node (node (lf 13422895236) (lf 9329049658) (lf 13422895236) (lf 13422895236)) (node (lf 62126769446957) (lf 864791188308705334) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 1130525561656688652) (lf 1745107) (lf 1745107)) (node (lf 761917) (lf 936849888703545382) (lf 761917) (lf 761917))) (node (node (lf 5570256915) (lf 123154631360608) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 1026930672914726970) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 1130517867088445482) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 6375596055) (lf 1008922871206674456) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1116998268758130752) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 828753600028393480) (lf 6778560549) (lf 6778560549)) (lf 3473755)) (node (node (lf 126456052375714) (lf 1035913683719208988) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947084) (lf 123152819290202) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856929895) (lf 828753600967917590) (lf 62129856929895) (lf 62129856929895)) (lf 819740903416971292)))) (node (node (node (node (lf 286739) (lf 864785695783780396) (lf 286739) (lf 286739)) (node (lf 94569476931722) (lf 7379562415175108132908) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898083468) (lf 9150621013826612281444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 8781415875692177211418) (lf 958563) (lf 958563))) (node (node (lf 112710479126669) (lf 1035937872303685643) (lf 112710479126669) (lf 112710479126669)) (node (lf 1515685) (lf 9150449851752004452406) (lf 1515685) (lf 1515685)) (node (lf 14967054487) (lf 1130500273828397082) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 7969930285327948841008) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856606773254) (lf 136348770959466) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187618913386528) (lf 123152819290170) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913153249393756454942) (lf 1130511271360757822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 87046200935750735069642768) (lf 774704903854850076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852101) (lf 1026930673720262728) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121098343) (lf 7969876220142187741192) (lf 8121098343) (lf 8121098343)) (lf 3408249))) (node (node (node (lf 872488965) (lf 100059450884107) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 8486421102795223040044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 1130480481410842632) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 7969786161343779700768) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 116557561413716) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 1026920777310224438) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865689) (lf 1130511269347491872) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 711654513434574986) (lf 1116987273641295896) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 9150485886046581620800) (lf 5570650179) (lf 5570650179)) (node (lf 123710025179345) (lf 1130534363252768862) (lf 123710025179345) (lf 123710025179345)) (lf 3473729)) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013061) (lf 9150611993433217990732) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030211084363) (lf 7010501415318493364236) (lf 61030211084363) (lf 61030211084363)) (lf 3408255))) (node (node (node (lf 73735) (lf 105562444922938) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 1008900881645305900) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1130488178260787212) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 8781442902787499622436) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 7114276875) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 900825483422728250) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454554312) (lf 1130500274633703462) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277079)) (node (node (lf 14832378013) (lf 105560230330392) (lf 14832378013) (lf 14832378013)) (node (lf 46734412128261) (lf 8412724209487914467392) (lf 46734412128261) (lf 46734412128261)) (node (lf 9445746397715736690848) (lf 6493974564656153624584) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342673)) (node (node (lf 15369281699) (lf 954848890426392604) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 9150593983432754987092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 7969849200743446724620) (lf 7315742765) (lf 7315742765)) (lf 9328869400))) (node (node (node (lf 106507) (lf 954868679756480523) (lf 106507) (lf 106507)) (node (lf 91882494649641645491191824) (lf 100061598400566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1728659) (lf 1130493676490096662) (lf 1728659) (lf 1728659)) (node (lf 2056413) (lf 7969849215037097885734) (lf 2056413) (lf 2056413))) (node (node (lf 1728659) (lf 125351439925259) (lf 1728659) (lf 1728659)) (node (lf 4362592311) (lf 1008918473160097850) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 101166881873968) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 12819112095) (lf 123151745499160) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 8265096218100487585864) (lf 125908377182341) (lf 125908377182341)) (node (lf 129757741859012) (lf 6494019600652427411464) (lf 129757741859012) (lf 129757741859012)) (lf 3318163)) (node (node (lf 319525) (lf 1116978477548830748) (lf 319525) (lf 319525)) (node (lf 121510062301387) (lf 1117018059967332442) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211023) (lf 855785094336987158) (lf 7584211023) (lf 7584211023)) (lf 85767946993675)))) (node (node (node (node (lf 1138821) (lf 94564040146951) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 126451354255462) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 972878684917268506) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1117002668079775816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437260579116744491030) (lf 900819988146356278) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827027) (lf 1130514567479771162) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 1071961177267748926) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 1008892084880637976) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744801) (lf 126451354222650) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 1130525565012131902) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 106113677893777) (lf 7527091322972686172188) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 109958679838792) (lf 48933166948361) (lf 48933166948361)) (node (lf 991335) (lf 7969930263337716285448) (lf 991335) (lf 991335)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 954863185889493046) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 954857685043019820) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1130493675550572552) (lf 53331750412365) (lf 53331750412365)) (node (lf 1126035161941164210) (lf 7969849211738563002400) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187857) (lf 116555346771979) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1116992771199811638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 1130525562998865952) (lf 66526426767385) (lf 66526426767385)) (lf 3244301)) (node (node (lf 1286173) (lf 100061598367768) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 954868680159297600) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 6493884492663606050824) (lf 123710025113761) (lf 123710025113761)) (lf 3195205)) (node (node (lf 11476967587) (lf 7527172387765978988572) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 112157703094348) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 7453232280287582666764) (lf 61030076801099) (lf 61030076801099)) (lf 3539327))) (node (node (node (lf 1677860873) (lf 9328869434) (lf 1677860873) (lf 1677860873)) (node (lf 7449468967) (lf 1026915280557473836) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 1130494775330652172) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956054201) (lf 828755801064947750) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456905) (lf 136347495645195) (lf 11879456905) (lf 11879456905)) (node (lf 11584825526706189451290) (lf 1008911876090232890) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 1130517866820010022) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 2214846491) (lf 1008916274136809496) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 9150593972437638709312) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 1026915284114751620) (lf 1035913683048022044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1035944470044786772) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 828747003898052630) (lf 7315693645) (lf 7315693645)) (lf 126450682494987))) (node (node (node (lf 1155211) (lf 1008911876090232843) (lf 1155211) (lf 1155211)) (node (lf 11879678096) (lf 100062672142390) (lf 11879678096) (lf 11879678096)) (node (lf 12544308438262509879364) (lf 138001058545686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140754267504860) (lf 855785095679164458) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1745043) (lf 1117018059967332363) (lf 1745043) (lf 1745043)) (node (lf 96111964126363120197550110) (lf 116554273030202) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241755165) (lf 1130514568956166192) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 14966579355) (lf 123152416636952) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 9150539933640156676168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 129757741613220) (lf 7010555456314998652936) (lf 129757741613220) (lf 129757741613220)) (lf 3359083)) (node (node (lf 3288637449) (lf 819749696221659180) (lf 3288637449) (lf 3288637449)) (node (lf 130305886871749) (lf 7517061210) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 7969849206241004863510) (lf 7449927759) (lf 7449927759)) (lf 1035913683047514123)))) (node (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 137997837049864) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 6125057710773940551712) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 1008918476045942860) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 8486421108292781178934) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023575) (lf 1130534358689366042) (lf 2023575) (lf 2023575)) (node (lf 3350935) (lf 999913478834339920) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1116978477548142616) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 136347495825466) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1130517869235929162) (lf 53332689952801) (lf 53332689952801)) (lf 3211583)) (node (node (lf 864779649745649808) (lf 864776894657544220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436416009) (lf 9150539935839179931724) (lf 5436416009) (lf 5436416009)) (node (lf 925797) (lf 6051225687487578062860) (lf 925797) (lf 925797)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 1008906381418037302) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 954857686519414828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 138001058430984) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 7010510435711887654948) (lf 991351) (lf 991351))) (node (node (lf 5435957261) (lf 1117009263874179083) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 9150593966940080570422) (lf 16711688377) (lf 16711688377)) (node (lf 16711885013) (lf 1130500274499485732) (lf 16711885013) (lf 16711885013)) (lf 3211535)) (node (node (lf 10478164998020239958042) (lf 6040272920) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1859779) (lf 954868681635692608) (lf 1859779) (lf 1859779)) (node (lf 141302345441489) (lf 6051225685288554807304) (lf 141302345441489) (lf 141302345441489)) (lf 3260747)) (node (node (lf 12013854883) (lf 900805694897848348) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 1026937269984641108) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 7969759128750899150860) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 100059182202891))) (node (node (node (lf 110510650499205) (lf 7114014731) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446959) (lf 9150620983040286703660) (lf 62126769446959) (lf 62126769446959)) (node (lf 1008921229322158224) (lf 138001058463756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136905708208312) (lf 8781442903887011250214) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14027202705) (lf 1035951068926492768) (lf 14027202705) (lf 14027202705)) (node (lf 4362575917) (lf 105560632983610) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955624935450) (lf 1130500274902138922) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3391773)) (node (node (lf 2080595991) (lf 109958679560216) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1035933474928508992) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7010501413119470108680) (lf 15504007363) (lf 15504007363)) (lf 3342681)) (node (node (lf 88859811120685952352403462) (lf 1008892085552283676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710789) (lf 1117009263874408532) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676909) (lf 7010483406417541988374) (lf 15906676909) (lf 15906676909)) (lf 136348770959384))) (node (node (node (lf 1155085) (lf 105562445267008) (lf 1155085) (lf 1155085)) (node (lf 1499315) (lf 7527136373262611120182) (lf 1499315) (lf 1499315)) (node (lf 14564368581) (lf 1130522263792844822) (lf 14564368581) (lf 14564368581)) (node (lf 7449862207) (lf 8781505956480817807402) (lf 7449862207) (lf 7449862207))) (node (node (lf 1745029) (lf 126451354222603) (lf 1745029) (lf 1745029)) (node (lf 105565935550622) (lf 116555749425210) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 1130534360165761072) (lf 14832804045) (lf 14832804045)) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 125351842578456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794371) (lf 109958679707720) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 882806691161735176) (lf 15504007335) (lf 15504007335)) (lf 3539307)) (node (node (lf 1400875) (lf 864785690750566444) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1026943867859796064) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040902862) (lf 6272631660065350516762) (lf 16040902862) (lf 16040902862)) (lf 85771236016156))))) (node (node (node (node (node (lf 548871) (lf 94561892663303) (lf 548871) (lf 548871)) (node (lf 90068884478223274941366282) (lf 94565114003500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 1117015860944126048) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 6494019610548032061466) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000833945388945089052676) (lf 109960491647048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416606373) (lf 8486367065097252634678) (lf 12416606373) (lf 12416606373)) (node (lf 14564352151) (lf 1130494776270176282) (lf 14564352151) (lf 14564352151)) (node (lf 17249018049) (lf 7453340386469849055280) (lf 17249018049) (lf 17249018049))) (node (node (lf 84022336846697872777953286) (lf 9329049706) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702576) (lf 136347495645242) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338079) (lf 138003206307928) (lf 6510338079) (lf 6510338079)) (lf 3522861)) (node (node (lf 53328528744465) (lf 136347495776280) (lf 53328528744465) (lf 53328528744465)) (node (lf 1892559) (lf 9150593976835685220424) (lf 1892559) (lf 1892559)) (node (lf 8121016421) (lf 7969849198544423469064) (lf 8121016421) (lf 8121016421)) (lf 3359091))) (node (node (node (lf 1597603) (lf 1116987273641295883) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 900814490990870572) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972619) (lf 138000521404464) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 8781397864592202580000) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 112159515033676) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 954863184077553718) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1130500274231050272) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7969930296323065118788) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 1008900880973791256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027619828400288) (lf 8412616123096857378880) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12986944727638820388896) (lf 1130534362313244752) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375425)) (node (node (lf 1008911880453062800) (lf 1116978477548388380) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564335817) (lf 9150593979034708475980) (lf 14564335817) (lf 14564335817)) (node (lf 991345) (lf 7453178237092054122508) (lf 991345) (lf 991345)) (lf 3539325))) (node (node (node (lf 1351813) (lf 1116992772475125814) (lf 1351813) (lf 1351813)) (node (lf 3288719403) (lf 94565516918828) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 1130525561388253192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2040055) (lf 828759099465662500) (lf 2040055) (lf 2040055))) (node (node (lf 5436088337) (lf 125353654517850) (lf 5436088337) (lf 5436088337)) (node (lf 34638576115755) (lf 100063075188790) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 1130525563267301412) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 121506840682651) (lf 900825483422728216) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 105560230543424) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 7674539163777948139528) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3211601)) (node (node (lf 6778363941) (lf 9150503880653881835548) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385855918090) (lf 8486511196778003169364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194667) (lf 855785093665898508) (lf 7584194667) (lf 7584194667)) (lf 109960491499544))) (node (node (node (lf 13422952585) (lf 136347495383051) (lf 13422952585) (lf 13422952585)) (node (lf 4362477585) (lf 900819985864540214) (lf 4362477585) (lf 4362477585)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 1711431637323710524) (lf 972878685722574886) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1237139) (lf 1117015860944044043) (lf 1237139) (lf 1237139)) (node (lf 35738356244527) (lf 109958679560250) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241869901) (lf 1130522265135022122) (lf 6241869901) (lf 6241869901)) (lf 3178785)) (node (node (lf 6375858207) (lf 1035944469373550616) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 8265060189303468556360) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497681061) (lf 7010510420318724866056) (lf 130307497681061) (lf 130307497681061)) (lf 3490139)) (node (node (lf 15436529831) (lf 9150620974244193681436) (lf 15436529831) (lf 15436529831)) (node (lf 100344827939107644646129676) (lf 1117015860944044122) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211051) (lf 828755799991205910) (lf 7584211051) (lf 7584211051)) (lf 85765799510027)))) (node (node (node (node (lf 548883) (lf 900814492802809900) (lf 548883) (lf 548883)) (node (lf 11544125578) (lf 7822284272944942678060) (lf 11544125578) (lf 11544125578)) (node (lf 1695823) (lf 125351842627684) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 828759098794573850) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 1035937874786959432) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349489316) (lf 8265042165009354391606) (lf 12349489316) (lf 12349489316)) (node (lf 2023641) (lf 138001058578458) (lf 2023641) (lf 2023641)) (node (lf 3219847) (lf 909831590682116158) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 136347495825419) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 1117015860944044090) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321423) (lf 1130514569895690302) (lf 15101321423) (lf 15101321423)) (lf 3424567)) (node (node (lf 87046201075363972919820304) (lf 9150359765465805717532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436416069) (lf 9150611991234194735176) (lf 5436416069) (lf 5436416069)) (node (lf 7584145481) (lf 8191237149027105013768) (lf 7584145481) (lf 7584145481)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 100064886734902) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 918828889097732140) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1130485978969063432) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 855785095008075808) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 1008922874092453972) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925158) (lf 1035927976699183158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 1130514567882424352) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 86871888846986) (lf 100059450884120) (lf 86871888846986) (lf 86871888846986)) (node (lf 6644392003) (lf 918839883140268096) (lf 6644392003) (lf 6644392003)) (node (lf 141302345490649) (lf 6051162634893771505672) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 3422904355) (lf 864776897476165660) (lf 3422904355) (lf 3422904355)) (node (lf 114912455598217) (lf 1035940071595622476) (lf 114912455598217) (lf 114912455598217)) (node (lf 59930565173323) (lf 7969732107153134878732) (lf 59930565173323) (lf 59930565173323)) (lf 3441023))) (node (node (node (lf 188423) (lf 112159514787898) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1008900882047959084) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 720652914045222924) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023607) (lf 855785095276511268) (lf 2023607) (lf 2023607))) (node (node (lf 11879456909) (lf 9329000538) (lf 11879456909) (lf 11879456909)) (node (lf 11584834534455804051498) (lf 918839882200645690) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52233044189259) (lf 138001058676774) (lf 52233044189259) (lf 52233044189259)) (lf 3293463)) (node (node (lf 14832345229) (lf 105560632983576) (lf 14832345229) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 8486511185782886891584) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445746396616225063072) (lf 828750301493461000) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3375445)) (node (node (lf 11611185285) (lf 9150539909450900865052) (lf 11611185285) (lf 11611185285)) (node (lf 113263389532298) (lf 1026937270387376212) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584194661) (lf 8191264172823892541452) (lf 7584194661) (lf 7584194661)) (lf 123151744958475))) (node (node (node (lf 221195) (lf 954868683447631936) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 1008906378532044854) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 828759099868315690) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 125353654567012) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 1035940071326974010) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 138001058758704) (lf 6510321693) (lf 6510321693)) (lf 3326241)) (node (node (lf 14966595743) (lf 125351037190168) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 8412670170690432434248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 129757741858980) (lf 828755799051681800) (lf 129757741858980) (lf 129757741858980)) (lf 3408225)) (node (node (lf 3288653833) (lf 819749694074175532) (lf 3288653833) (lf 3288653833)) (node (lf 130306155323595) (lf 126450951569498) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960551) (lf 909828289865531414) (lf 7449960551) (lf 7449960551)) (lf 85771235835932)))) (node (node (node (node (lf 1204357) (lf 94564040146955) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 864785693569187884) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1117019159479009382) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 999900282681540634) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 954875280517398604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11437512784544503578662) (lf 900819988549009462) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 1130517866014703642) (lf 1728663) (lf 1728663)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288670369) (lf 1117019159478976570) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690051105) (lf 1130534361105285182) (lf 53332690051105) (lf 53332690051105)) (lf 3473723)) (node (node (lf 123705863938193) (lf 819740900128636956) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899512329) (lf 1117002666804592712) (lf 4899512329) (lf 4899512329)) (node (lf 843849) (lf 8191291192222633558024) (lf 843849) (lf 843849)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 100061598367755) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1130494775062216712) (lf 62128917192783) (lf 62128917192783)) (node (lf 991349) (lf 6272640672762163413028) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 116557561544788) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 8412724203990356328502) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987383320) (lf 1130534359092019232) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260685)) (node (node (lf 18143888236557) (lf 100062672109592) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8265096213702441074752) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 6493929528659879837704) (lf 123709890961617) (lf 123709890961617)) (lf 3342661)) (node (node (lf 12013838499) (lf 8265042150715703230492) (lf 12013838499) (lf 12013838499)) (node (lf 50033081294923) (lf 1117004865827848268) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 828755799320117260) (lf 61030076604459) (lf 61030076604459)) (lf 85771235328024))) (node (node (node (lf 40133852274697) (lf 126450682773515) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 1130496974353940492) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754200477912) (lf 828759099599880230) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14026940553) (lf 136348770959450) (lf 14026940553) (lf 14026940553)) (node (lf 4362575931) (lf 1026926274868150330) (lf 4362575931) (lf 4362575931)) (node (lf 50033349713947) (lf 1130522264866586662) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 2214846487) (lf 1026930672914726936) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 8486529200181396406336) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504023779) (lf 6272631650169745866760) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 3691307043) (lf 85769423896604) (lf 3691307043) (lf 3691307043)) (node (lf 51132727140427) (lf 9150621005030519259220) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693613) (lf 7010456384819777716246) (lf 7315693613) (lf 7315693613)) (lf 7516389387))) (node (node (node (lf 1269899) (lf 1026926274868150283) (lf 1269899) (lf 1269899)) (node (lf 12886352016) (lf 100063074795574) (lf 12886352016) (lf 12886352016)) (node (lf 12544308438262711230532) (lf 1130507970141470742) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7986864223) (lf 909828291207708714) (lf 7986864223) (lf 7986864223))) (node (node (lf 1286277) (lf 1117018061242564708) (lf 1286277) (lf 1286277)) (node (lf 106115691372703) (lf 1008922871206674490) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1130517867491098672) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 12819095703) (lf 123152819290136) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1026930672914874440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7969786148149640167432) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 401445) (lf 8264961094718503436332) (lf 401445) (lf 401445)) (node (lf 112713566560397) (lf 136347495776346) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958118) (lf 6493974574551758274586) (lf 1958118) (lf 1958118)) (lf 85769020735499)))) (node (node (node (node (lf 1335435) (lf 1035922479140667403) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 7822320301741961707564) (lf 59926403964941) (lf 59926403964941)) (node (lf 1712335) (lf 137998105485324) (lf 1712335) (lf 1712335)) (node (lf 13651122103079349665842) (lf 6493992592248802672672) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647179) (lf 1026932874555457612) (lf 647179) (lf 647179)) (node (lf 105015777091751) (lf 954863182601158710) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568621060246) (lf 1130493677161185312) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3449251) (lf 1071975470918910040) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 819749693805658136) (lf 50029725442067) (lf 50029725442067)) (node (lf 869299194036617376) (lf 7527172407557188288576) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332287299617) (lf 1130522267282505802) (lf 53332287299617) (lf 53332287299617)) (lf 3244351)) (node (node (lf 1008894837821505680) (lf 918820090991296540) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973286921) (lf 1008918473160212556) (lf 5973286921) (lf 5973286921)) (node (lf 8121000009) (lf 6272586616372495335436) (lf 8121000009) (lf 8121000009)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 100064887128118) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907620) (lf 9150539918246993887276) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 1130507969201946632) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7969741127546529169444) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1117009265149542484) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 9150611981338590085174) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272265) (lf 138001058660388) (lf 15101272265) (lf 15101272265)) (lf 3244303)) (node (node (lf 85837127663781805736280076) (lf 125351036928024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 6272586614173472079880) (lf 123709622460577) (lf 123709622460577)) (lf 3375437)) (node (node (lf 15235080355) (lf 918820091930968092) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 116555346821204) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535279146) (lf 8191120057635816423436) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 100064886702104))) (node (node (node (lf 9664798852) (lf 9329000506) (lf 9664798852) (lf 9664798852)) (node (lf 4362477613) (lf 94565517049900) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229187940496) (lf 1130507969470382092) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140754200232120) (lf 855785095410728998) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1204243) (lf 123152416636939) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 1116998268757737530) (lf 4362575901) (lf 4362575901)) (node (lf 12765561280206010400794) (lf 138001058709546) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3440925)) (node (node (lf 4228112411) (lf 1117002666804314136) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 9150620994035402981440) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 7969732104954111623176) (lf 15504007331) (lf 15504007331)) (lf 3359067)) (node (node (lf 127005875298467) (lf 1008892085954936860) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1026943867054456922) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 6272631657866327261206) (lf 15906480301) (lf 15906480301)) (lf 774704900767711243))) (node (node (node (lf 24740152582149) (lf 105560632983563) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466531) (lf 7822284278442500816950) (lf 1466531) (lf 1466531)) (node (lf 14832804037) (lf 1130525562327777302) (lf 14832804037) (lf 14832804037)) (node (lf 210014640652382) (lf 855785096081817648) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 116558702723204) (lf 126453166243942) (lf 116558702723204) (lf 116558702723204)) (node (lf 12819284126) (lf 1117009263874179130) (lf 12819284126) (lf 12819284126)) (node (lf 14832803997) (lf 104465953628222) (lf 14832803997) (lf 14832803997)) (lf 3375405)) (node (node (lf 1318945) (lf 1117018059967332376) (lf 1318945) (lf 1318945)) (node (lf 1695945) (lf 8412724213885960978504) (lf 1695945) (lf 1695945)) (node (lf 16040911015) (lf 936849886690279432) (lf 16040911015) (lf 16040911015)) (lf 3285391)) (node (node (lf 58827026571307) (lf 900814488306401324) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 9150612004428334268512) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211053) (lf 6493992588950267789338) (lf 7584211053) (lf 7584211053)) (lf 1116978477548142603))))))
set_option maxRecDepth 524288 in
private def p29579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52c7a84f438f2e1b1a003c0070c5a3d0c0f04f7d809e3df27c0cc751a12013c20d80a48d170a7c0f040078cd601d47c9823f0406006401180271ee23e5405480b102a605ec0b6809501220f441e98135000e05dc345400780463dc40d480190cd63e4c11f807104a23e4402780071f2e323467d8cf501c2106c26a85b7078e3e040934f9783ea085c347805f18811a3e1288071083216dc52282070dee1a3c35e80a5018a320c26a8cb4800f32f46428c9f198e330c07080c5000d3e5617f829f0da6017c65f8cef03ea30f27c8c66b1f2608fc7b782ff053e0ab463a4f6f80463dc401380b102f605dc1e88c7318da31a463c8c7f042e16dc26a8a448d171a2c6384f43853e0a3a369c669015203347a1468b994633746458ce919c60314125806f01c2001e20d84d5000d080e33582030d1601d43698f6f1f2208fc7c9c1bb04253e467b78f851a1500de0d5807107fa0fc468d8d23006e0cac0094f8f8602062a7c2c30f1eeb0a7c17c4f6f8da633243458f7519b607ac7b28c489e6f0c0414882f88da71a2c101823519fa010c7ba8f3719b607bc3694f3783663cdc0f04145828a04ba7abc1ef19f91b4e02f8c488d171a2c0568f6e8d17319c1018f8b1f0632dc05c806d0cd61b4c67582431f0a3dbc0bd817702e634b46408c9d026e1a2c08a8f8e8d1703840278f4f1eae3de4052824d19b6078414881070d8e1b24345868f0dce1b540c68505024d3dbe1018f6f1f153e3e6248f03808e3c0a7c2c2031f163e147b7cf6f05f53e1663382031f163e0c65b80231ee2327409b86d319d619ac12181b319b60934028802701723d5c03680b102f605dc1e88d2d1902348c7a780e109aa3e127c6c7990da91b4e63382031f163e0c65b80b91eae01b410a822d04263324011802700663dc464e8137010a1ac434586d31f1a0bec058817b02ee0f446968c811a46038426a81269f1b080c7b78f8b8cd609041228f8780f23e1a7bac2030cd6029c05482fb04de3dd41208f89848a3e1e0da82129eeb080c05482fb04de33f47a48669019a032c1938f7518913e1609380a50e7b1b5434bc7990d79001e09386d50db21a3c34b86bd0e7a029400383c29f0705b418982fa8407080c6854f818db21dfc39e4f7981c2013c7bc4f458cd23d12097c077025d3d4e7a9813700ea319a7bfc16d06220bea7bec0e11ef702947bcc6bf1eef1a4c36581089eeb0a7c7b9c1ef19b53dc60b98f389ed3039c0894f5d8d9a1dfc37948158d8e1e5c35342039eba0adc1018f6d19d60bec054827110293d761018f6d19d60be4187881599fa085c1468cc88407080c40a8d0b056e0bfa40ac2fb04073da440c88151eba3db467580a902f605dc0b9816d1a5a320464e80e104063d327b7c30f1a153db603c820e9ed70fc41e74f6982f605cc6968c9d1ecf13547a64f658072017a7b1c79f0eed3d8615081129ebf033c13a4f5d9eae32dc7ae8c9d02ba320468582a106220be27aecf57196e054c7adc077028604ba7acc3b100c93d5e0a9815502ae32746408f5580ee03bc0994203993a32dc7a98f4f00de19b426a8a451406080c4c6812702a21b5436c8041012a1a3c34b83d30d7a1cf41e180a50656031c68d83fd1a4d3d4e09a813718ce3d4602080909e9f105c7a6cbab1a453d2e7a38cc89e9302a417f4f47836607823c1c1b303c51a8635087829e8b03547a1c32705f53d0601f8ece9e7f032c0314f3d8cda18ac79dc36309013ce603b81329e6f0a7c6854f3581620bea799c35f1e6313f42404f2f897a196a0dec1bd037e18d20cac50103291a8e23987550ca61a8c3c9408d811a103209ec12102793cb632486870576196a795c72f06113ca60c489289e4f06dc01446a58d4a1c9a792c7271e471a943d48f1c9e4309a452a4f1f836a010c0ea4f1d8c821a0a385c7270f561c2a78dc7510f3e1dba78cc6370ca51d4e3c887528ebf1d7c3d586da9e2f1d9c3b987189e2b1eac3af4f138332153a34fc69f0e1e0a62788c635004600942b04195832a02340a84f0f89fa176c1b484029e1b131c22fc6850cad115622a80ab08bd3c2e2b68f098ce61202783c64105da0a5a782c017004a0dc2106c079036a0832781c0d500bd3c0619c83ca975701ec212833907a12ea65d48bab0b0a16645d94bab9772161c5d84ba9975a2eac2c68ba89dff165458a465f8d0a197a77ec0a90156144a77dc0ab0162067a77cc64b07113bde06980609deb1dfc3664ef3815e00a20dbc1b7037218d2778c6470cad3bbe21780b29ddb13e42044eeb8c4618bc24f4ee98c8a1972773c0d300bd3b9607380fe834f13e420641a1834e02a40d04ee38bbe19d2770c42108b93b7e06c831704ed3b763cb8744879701ec21283ca8a67150c29d86748a5714cc29586749db7310426a8c469db3127c3258ed687d701ec19983ea9daf107c1d08ed586620e22769c16f0a6a10842894ed1883e0ea41c44ecf81ae0ebc03043eb87d610741e54ecd88d611b43198ecb9d8e0a3a764c667060e1e743cf87289d8f074c0e680289b9b18fc25986529b33366408b8dcc9d8b140433a4ec38f561e6a760c5cb077a16fa75fc2251d7b199c38187850f453aee2ef8eb989f219d275bc4e309b53ad6225845301653ace3d587a89d6318dc31f865288d3119c23480289d5f09ec17282d7059d3ab621d843f174d) (ReplayFast.packedGroup 6 0x2a5663f8c2f00b20bcc33e8a9519020e0c2fe50338efe1b02659ccb318d6046c6174cb38232045c6194c7d98fa32cc08a8c44a05b26943888a89201e0b8c334902d18d224dc8198c310076017c06a80d3064940ce08a8c8f19060c5c64681f520630a34642493785e624da817c0a90d1d40b638880e7022602c40bc8c9b203f19f42fc8c9c934b1c4458189a5203e31a4073811302d605e464d867d0a0a3274585902b8cda19a47fc854aa03f3d544d2871101d23ce4809c0b102ea31fc33e8c998bf232024d2c71114ea190442f8b031512403c17186691282404c19182bd16361a8c57d80fb01ea26940988c83022e060c64c84b916151a8e31b8463095a1394351501390be404c80bc169204d404e3888a7505262a248078c8f190e0c5c809857f03cd1c463889016a03b0c3c17c47118e22217c146901f05f240744a04711a02e0a34388487d8d263332388c7110c5a0a3c43e901f1fd60c3c64281f71919407e6488cc100ee03a40988f3901ee02a402f81f9187d21f615f82bd05f221f44a6901f192140a63d687618f3e1d8280ed01f19220c447a4901d190604543478c30a03f03a47f581311e72407c0a180f7015232ac02f8115187d405e80b8d00a04b09a41834711a04a0c0417c82d704f60b4438a87910e1e34043888f0703d20a3466050238a06188431589710a0a408c4ba502586020be46808c9100ee407c08082bf204a34540ba902781d204ca812cab10c4218ac28185051572408e260849ea0431e443c7501f99223d5463b501d9efe406e7f58c68a0333d5464747518f3e1d4280bcfeb191d405606a868ea013084c6704a8986022a248045013993a323433e8c9b1da6325c808c6051631285e50382e9142d403e5448ada93f327e4503500d8cfa326a805c30f191d27e617989f895130bcc1748a888e230b5c7fd86a5860e1a94388500985da29d2803c199064940165d58d0ea007343c20c8d16a00301dc107414582d205127aac1711ea93ff603b8ffc9fff01dc0168c5f1ffb03a40a481309ff709ec17982d09f2303347c84ff9884617e27f4cc8b0b6e32527efc2591fd2001c7ef81f1199d3d1605480d31e893fa67ef8ff7199e07a40f78cbf187a00f47f44edb9db630c27fbc57f0bed3fd621785f89fe700ec7f44ff19fca0bfa7f7c4171f853fb60fa8cb89fd703a47b84f51815202b47a84fe980be02ac2fc4f6182ee3d827f3c40f0bf13f7e7f18fdf1fcb02c42fc4fdf9fbe0bfa7dbcfb718d2055463545f580a21b0437980a50bea07727f1c2591fb53f861038fd1814a1a5c37b4c539fa2314c62b4fdf856e0bea7eec419082a2eac6308d1d07523cfe01c8f3e9fb707c43494fd99756338a7ebc02d010d3f563c586f09fa707a40f78c349fa3088410c8cba9f9f07a464f4fc18dd61aae3c586aa8d271a4c7bfc17705423da2349c0071f963f04637869302ae3dfc6504fcb80d601bc0388c87199605cc7b74fc1816a3f02349c00718de3eec02782031f8a092c05286bf0d261b2c7e58ca106220be41488f989f973f2c08a8117186e335c7e6c03b075601927e5cfbb1f93013c0844fc78196017a7e2c4191f872eac6694f99809e3e627e0c0c1017630dc7b28c549f77037c0708fba9f7f03240524fbd8f561c427ddcf71190d3ee606280c118653ede0ab815d1905314e10b8c529def00ec77b4ac7958e17ac5604fb58c5a18840b68f7f05660bfa7d9c7990d653b0e06280c919423b4c66a47878c3e199c76187869f631a0c3d4c6671d861ea27d7c49b1a493eb602180909f570ea47cf4fa983320c9a7d3c155026e02940438fa58d761e5c3584f9f807601827b5c41d1ed51a76052869d0d893e5e35f80a49ed701d47b54f8b829606727c0c6690c5a1884159832705f13dbe79c802304251b4e14882f9062233ba1c0c419175633d2003c0071f163db410183810da6337a7adc6cb020d1b4e1018007070219a403886d31eb60c9c17c82fb05220ab4054815302f605cc63a868f1f013d6e3698203000e0e047c5816d05f60bfc14882ad1eb6317234dc0c9082a1a6a136c26d01493d6e63a8f5b02ba03847b747098e1210546214f6f809e02ec10c825100e23dbc7cb80b3081e3e627cbc0ab01b6066c68285130c0a34245238505149d3dbe03d88210b6e340a7adcf5b191d1b4e1018007070233ba347c03b00bd1a2e03d841d01650e067c58f6d0cda0a7c7bf8f4905fe078405680b102a605ec0b98019004e06a40d9815107a20e043458ca7191a316c65e8cdd19f633d409b84d5043a2632345c04f0d161b4c34782170432314a369c04f1f2e330a345c66d02a2315c65d8c8b1946338c6748221026e13544c6438182ee02b47b68f6f18e1001e00381b30d16001c10186690da60e040a9817b02ee05cc0b6832705f20a447cf4fa19f4202927d1c78b0d953e7e03a8f9319de3e7c021805e9f431b2c3c586be9f3f3e6c63a8f81987a013c12580c11952323c7c0811501c21b0477a810687031b4c00381b3008601d47c982030cd20bec17f80b306020c9c15681451f2208547cd81e31f3e33bc207841f0702018c63a804f03f61c227ccc0a50d7e1a4c365810c8e13092c7cc8c430d370294302826d8d8609b434d87089f3f31d40ae8c8e9f3b16dc63c4f9b80de01c46454f99819203046214f95991a05746394f9180ea)) (q (ReplayFast.packedGroup 6 0xc7ff8107049e3e820ffcf8f05d626940b98153015a01340ff81310046037c08386cd0efe1b04052824f04a2078c2bf8d169f1f02dc7c741ff82d2014c0ff906702e607fc8478153009a4234052508f849e091c67941ff82e6054c058804d03fe3e3c84680a5049e09442fc8d16a11b0bac4d28153009a423435f506b9ffa31427c7c11d0c2205a405880bf018632c46288f6b20d632ba0ffc13520820474308816902e6054c026866900fa02dc847821503fe087405286bb0f2e1b9c8158f8f051a0c8a847c0b705d626940a9804d010a1ad4846c78b0d96042a82ed04105d626940b4817502e6054c05480ad009a345465a8ce9017e0454038824f211a029435d86bf0f2e1e2c35886e70d9641740838301060a037c0018cfb026209c409a8ffd042a0214632508d82ea41e683c908b9756348283cc0b1083234b4374c57f0bf90bae1758175052217c466c8f4703f2331a359c5b71a410bae4d285f102d205cc0a980b1015a013483c814519a2328408a8fef210e42246659001042608540118027036a04c41e88cb9026a334c03982eb0f321acc0428c55045e07d466642eb8d7a1ba405282eb031542262f8811d0c2202c45d58cd30b6e4122843c02d1ffa3152842c04d00620e5c02d5079816241e4841c41b0bf23d3a840c25719d541ae2db906aa0ff2eac661507da0823d1c65d5079a0f2410414889a502d205cc0a980b1015a01340f08023004e04c41e88135195e343c67180bf022a01c412780a50d761e5c37382ed031541e68208291023a184483c85b71e8e41ee0fc8cbaa0f30a4483c4f4b85223d2a83cc1e103ce06cc2bf81f9199141a628e84448be326940b4805320d217c4833c0bf1f72329a2f8d06920ce0474308816902ea054c058804d03de07ac653901f0be21dfc836507788363d3a83ac2e914d941ce5d58caea0db1b340a9804d022a042a834c0a904ee05a40f5906f02ea02c4180906920da41cc66385f90cfa3322839c175207a33a481e80b10bf219f46755071994640f464f506f815202fc05b8c9f18a208d413a506da0ce0474308816902ea054c058804d0be21dfc36686ed20ba32d433e906b8bf232da82ec153015a013408a905ca0d3419c08e861102d205d40b98153016202b40268cab198202fc08a903d19c217c43bf86cd0dda4176083818b01be4172833c11d0c2205cc05889a5052607bc0f58cf3198240f467085f91a2e16dc8025065815209da831c2f3109526967aa8173134a31da830c41720bf2eac63c505d826a04c282dc41701494166679829318e53e3e0a980a90cd6090c64f8f8f04e117c612681ad00e21b0437980a503ba15dc2f885fd20b109e605a80bf016e320c626831704f141667a78d2ca0af03840ae807105960a4c09290391f461b5a37eca8915b51a5e00980a50d2e1a32361c6c3040a1db437e501f997a3e1c66e4723835a1c8c17a82cb203d1c8e38f87230f161db437886c303ba02942bb841b0bf63d3a829d053193940f60da903ca0ab0f446615053859633aa828c3d119e9413e067822f1996093c668904d861e09da117c075045e083a825c40f1f8a41262fc8cda9f4b3e9405250478f32411635e80a48e7b0b2c052873d02493b7605284451dba1aea0a2c0bf016e32840a28c54a08733741658cf2a08301e47c94a95952a0c3281fc0cf04e140f603c822d042131f66598c7ca0771aac35a503981c2041a819d033014940ae13880a90f1d18463088985202f01dc80b502385ba097c186501b85ae0ba4183472b8cd6084c12146118e22184415b872aa0171eb4389c79f0e2527e602680bf02ae062c0838fa30dd51e3e0748f388e5726147aa87110c5a18847f582b08c2326147aa87110c5a188430882b10ca705cc17d4611930a1c4480589f91282253416b861103f60c1a308c971128226147aa866d0cd21ca439587310f3e1e4439987130f1e1ed416886110c2e1a0c28190230a0a261c4ba865309421522805cf5500ee18b4310866b13d240ac08a901b201631ca815cf5500ee18b4310866b194e3fac805cffd01d20ad409980a91f2609c47f9c28d048527a60fa89e91fb70a3464f49e9822a0a3463649858e2219a48058c8d2056320c4c28c3103de323c643829f054a32441928c69022a27e24c2d02b1906402c646866d0cd200ec02f8fc701ae05447f98c97193a18144c289e903022d841938fdb064940ae8158c31206300ec773502ba01632340fa902aa01740546189031201640c4388862d0c4240e415b82b0a07340c4388862d0c4240f415b82aea0631c44818903b207a18b43109038a07b1c441528c8ea07740c481d8c69022a320c81bc0d904ed40c6818804d0e220a447c18c8305f640dc05f815302ee31a408a805b0d4e1e5c363810aa0631c4402c903b191e0a7c818503b93f2324281cc2af2063321c0f59030a06f00b40178c4d206b3214816c0cf04f140ae8188c8e9f5b01d406782351f59404e0f98c86952b40843954279846a09e234ec69d0e9927e64a082e912991a6637e80130eda1a624d2cf55202524de333878d0f3e1e72388c711134a40b403b8f551ffa03a40988f39028602c40ba8937205e2a544fc8115196a0bcc558867d0a0a40ac65b49f98cd630b481a8293186e3d1c7c98c351872090c10e89f8a06b311c558867d0a0a3124815d02b1571) (ReplayFast.packedGroup 6 0x264654082cb203e32fc18b8693024214144c88193150532fe66f903d197d2a065408a6c8f130bac0a28f79195607bc6808cf3062e1e227e5c5b719c13de6080814505d63ed405481ef195241346534cbb82de05ec6554ab195620c041758145020202a40f787891f6a32ea3c4c0a904ee33ca30fc79f0f12187a558c30105d60514080862d0c420b8c15a8ab11ef23eee05481ef04ee33ea7d0c21504093de60b780a903de32ee13b8ca698bb326c0b78c8295630a4c83a825305c6040408380b10c4218ac281817d156219f41748505193a29bc2fe849f070614fc533839d192d2ac683a82e91503038403785030202054c310862b0a1214147cc8a6f093e12fc497805714cd1bce176907485d702c417590488d272a041798ad285d70514650816f19b204047da81ff8cfa33420a2c14505d607fc34986f30522407466746f38d26051417581ff02f633647f78fbb1f96041c6438115017e054c058804d207227e436681370efe3154360822f014a332c12890488d270bac0a281ff02fe04040588ccd1f0217e434941ff82f602fc0838153016202b402681ff0de62ac437586ed0f161dfc34886cb0d8231740f781d903ae323467d806f01c2029400984170652414262ec11502a60134001810895631bcc0ff8115017e054c0c88ab10d9a1dfc360817b017e041c0a9804d03de07646468cfb00de14740528cf707023fe467e4ab182a604543798107009a07bc64680e102111bce0ff829102f6407468486f303d632fa379c107191e01bc08a80bf02a6013481e8cdf1ef2093405284171756340a0ffc10703de07fc6468c8f061e32ea0ffc15303de045405f804d00de038481c89f90d9a04d409b877f19761b0437981eb03fe0c3c62e8fad197d0bae0a28115017e041c0a9804d05d63e840f78ab1192233cc070903913f21b1c09a81370f2e343462f86a700b63eb40178cc095633e8417581eb03de04043168621056a051408380b1156218446468c85207a17e464e8fd797563fa2558c153022a02fc12981eb02fe02c4026866900de038481c89f90d9a1b2c3bf878b19761b0438f8325014a0bd42fc82cb02420b9c2f4cab10bd22aca7d0c2eb020e051408a8153009a321c66880e120723e844fc86cb18aa04d43c5871f1ea23f5c665824f1eef0b2c17a42eb820e051405f804d05d6321c6688fa118aa3f6c09a8f511fae3ddc667866b051a08fa7ebc22f04663f5a7edcfa118aa041c643811502a602b402685f10596332c109822f036a3f5e7f68ccc9f43041c643806f028a045405f8153015a013409b818b0be21bb4165877f19961adc1078215005a02127bbc06f02a602c41178fad199632e412782cb03563d4410a82050bf21bdc66d87991f8a41122f8c0e100de3e8409242eb820e045405f8153009a0a4c64880e105d604d47bb818a85d70a4c0808fd6828b0404180814505220be42f8829305d63f5e6868fd7005a00bc62f8cc11f5a07bc82c4fd7820e32440708115017e054c026805b0d4e1e5c36381089f8702b40d481ad201134360bf8101020e05f41c58fd71a223f0c68683951fb53f5e1cd8fda9f87041c64880e100de045405f8153016202a402681090d8e1e5c35886e71f86063428a845707a60ff47eb8c5e9f8702a4056813718be01041fe809285d7041c14882f9052632440708115017e054c026813505d606347bbcf770dd50bae336817f020e054414882f905263244070810102fa04540a9804d02121b1c3cb86a705d63f0c7edc4891a253f0e1c58515016202a428f8d11072a115c1fe8d0c85d719b40bf810702a204d414882f905263244080817d0a06045405f804d00b600bc0f782eb20b13e867bb86d68be30c040a2829105f20bb466841458602045405f810702a602a402681451976321c03790390d8e1b343cb877f0d621b0482580a51f4232e401781f5199a333c138904f042a17c462a4fa1820e321c0378301017e02a412d8ccd1f5a09c462a82151f1f00b42f84cbb820e02a40f78cbb04ee323265dc15303de045405f804d00de40e4366877f0d821bcc83281eb03fd26962bb85fc8be304dc04242e799d640f466441ff82a602c480f81ad049a02940ee83810aee17f467e4145860205fc083866d02a20514173806f0cda05fc0838151009a04540a982e7207207ac0f786cb0f161b5c070813503fe049c09284d505d6407c67d81fd02f6410a175c22f205a331c65d817b20ae3302173c10703de07ac17341ff82fe07fa173d035191907fe336810702a207bc0f58bab198640b467a4145820e04d408a80bf0202054c0268c8700de038481c86cd0d961dfc3c586c10dae04940938fc300de054c316862109aa33640bd82b519a22a2417383bf0149041e0a980b1015a05cc0b485f1134a0bac083814519a2328484390891996400410982150046009c09883d1026a334c03981ff060a3334836822f0efe315435b808483ff0454843814503161bb43bf86b71ffa021462a41078162410482e81ff2106041a0ffc07100e63f62083d04102d205cc0a9804d020e338465180bf1f1e07fc0524f8fa08202c412b85f919d507fe4d281692082328c08a908c820f26940b4817302a602b40268f8f020e04546548cab20d6093c01680e9014a04c435d81350f2e1ac4042821d1fb5041e7c782eb134a05cc0a9804d03fe))) (q (q (ReplayFast.packedGroup 6 0x854083813920823e6c1028209035633242db907e9fdf0c0c6754fed9e8e0a341584fa188fa1332636cc71189631b47a881ab1f413f6e026811502113f5e05482749eb706c40d78f4f8bb21e1a76ec1392082041c680c61119173fa464e43c98b6e0f222f8c107027241046458153009a17c2663c1392082328c0838c8b02a6013462b81370cfa33a42f8c17918e2045481c85f105ca062a660c24f2101320e08a85f096c3147476e4b479f0a34224f4c6ab0e91051609c80b1028a27a467986e9000d27a60a280b113d20e042fc8cfc93d304e4820814519ba093c0838c8d0596309c7cd81530162013405286bd0f321b5437b873b175633d417a86e919fa16dc581820b04120f1433c84d109ae00340d881af0bb2049438fc2e10f0d0bd612782cb001e004409583c10415086e33e8cfa828b02c42fc871f020e04e48208f9b02a601340038a81028a32ec6558c911852345c6708d1502d6106c63b80a501c21af480287990b6e135436a86f70e7604ac09383c707920b3416284f50cee0044197832d13d2081a0a2c145027241040038a810e3e041c334821b08360bd46418ca3064a0b2c5b08ada8837106420d42f582de1c7c09c800720822a040a2821b020e3e6c0a9804d014a1b043bf87210cfa317467482cb05ea0a447a381f5198d086e083813920823e6c0a9804d196e414c0b78d2d1e9e0294360877f0e420bd40fa8f4a828b04e4820800715021c7c0838f9b02a601340a2821b193a32dc829816b02de320469680e11e9e029435e87990daa3d9c095421b809a041c09c871f000e4104540814504362d1c5b0c5b70cfa422c0b7907288371c8c20d8b6084373e6c4c2821b168f328c0b783038cfa33a210dc30302a602a405682cb0cf219f410d8b470dee1e6435e80a50e462d860b7908a968f097c104421b9606106426884d7014a1af43cc86d50dee1cec1058209002200340d881af042a086410d83c5024a1e1c1e98135012e307a0a2d0411f36054c65d8cab192230a468b8ce11a2a05ac0a28c77014a038435e87990daa1bdc39d90050b6e13541e4832d024e0f1c008812b065e0b7c27a8677040e0b344f4c21b0f0d1c7e5b08269027202c42fc80070cd205fc1928b6104c6410454081070cd633044f48c9d19d63de411f81b3027241040839053193a054c02681e11a160a4415282f519021c7c08a80e10f163d6a4f4c139016202b40fa89e903c241f48078027036616dc82a49e9820e04e48208f9b02a601342f680a50d821dfc39086bb0f2e1b9c0bf829105ea179c4c28b470596048466f818b054a27a2660c107027241047cd8153009a324468b85ed19812d86334817f027202c42fc8007064a41040838d0104be2d2456e8b61040233ac6458ce10cfa048c09082f319d205e4638811513f1340609c9041016217e40038a810cd205fc192810702a601346808f9b04da2b745b085f320a6345a680c3051a2e340420c90049a030c140838c91027241047cd8153009a330605281f50d7e3304680878b1e8e31dc36582911f87045481c4fbb9a2a05e463b4fb58d7602927bcc305059627f2680ccc11a020a947a34a81a11e09246704139816217e409c478985962c020a2c417200904e60a2817702720bae175825504ae3342175ccdb04a6345a09cc789028a05ac0bb82eb015a04e466d8cb71a2e34b45408ceb042606d40f58cc89503041c64e806f02a601347a780a50d7a1e6437b86d501520b2c0d68205042a3d4c7b3812882731e240a2817705d6041c09c8cd91a2a326c5408ce905963de47c7c41921153de65408ce9035a041c64d806f02a6013405286bd0f321bdc1058c998b6e422a540c0ad042607fe0da81eb198d04e60a28177150204e40ff81ef03d6407a09cca81020e04e4610cc8703de3232540c107150218446438fd7020e2ac681e81eb19092a060a2816b02ee2a0433e8caa9503106c3c48153009a01bc05281390d761e5c358814502ee19f403780ad19c2083c11782151f1e317a4d2c67d19c104e620d878902a6013403780a50d7a1e6439d86f70daa05140b58177175601bc20d815304f219f46688fc31852343c26a85b71606081c1e383c9058a0b3433b813884f309e465549918b6e2c0a3c4c14502d605dc1758107017e030405b80c3190632ac65a8cb7194e3144658822f1ed6328c13cccaf059616dc26a8b02828b05140568c6f04f231c410981b503d631b213cc145016232640a28c6f049a0bac63f906104f2041c634806f1842054c0268bab18f213542db8b030cee19f416282cd18ee3ed463580bf014a1af43cc86d50dee1cec10383c7079204e62ec800f065a0cbc3c38139024d0bae0a2817918de07bc6398fe5020e31a40bd8c7703d631b481e8c71059609e4037825302de31ac05f8153009a0bac640820b0dee1e645d586bd18f2106405242eb82f2051463781ef18e63f940f58c6d207a31c464085b720bd09e605681a9035a084c63841458c5a1884080814505d62ac43c482e3056a09e2391c41920e517d610a820e84f30a4c129810702a602c402681ef03d617d46418c5d191e32346428317207a09e44188723191517d60f581ef0526094c0a980b1009a01bc4c88ca720de41c40d682cb05ea1c7c390878b0efe1bc42fa81dd134a32da4c8c1eb03de0a4c129816f13223eec684831719f5) (ReplayFast.packedGroup 6 0x325c7b585f91db9015e058809d02da05bc5d580a30bf217c402b8d151a4234b4165899080af17c40518bab013a05b41dc8b0300ae19f480f40578772054c083813920823e6c051809d02d605b42f880b1006e030c2fc81450dae1e2c3658c8101c2349c0b7804d0c4218ac24f8109074e015c57043b9813a05bc0b586210c56127c04e816d016200dc06185f105960ee468845f1816204e42fc809d02de05b48208f5a814702c45d5809d02de05b482485f902463d4404e816f016204e401b80b7018617e40919041206a05b482482cb02d6028c26a85b70be234a408c89408be300dc061816f1a4a02c41dcc0a9074e14fc22e42799ea2348a051c41b18963dac63d409d806e030405f8139194e02747c28ca8813b00dc05f80b718a2030c6588f6b195e04e48208ca31fca32dc2db8cab013a0b2c1958b03195a0eec1fe8af0813b00dc05f80b718a2030c6588f6b195e04e48208ca31fca32dc2db809d020e3e6c3168621195609e41658cb502f231ac07080a31fda327a051c04d005e06ac34c820a806f04e4058803717561ba476e4037820e04e48208f9b02a602c402680a3006e05ac0b6816f0df2414405286bd0f321b5437b873b0dd20ee409385f120110ee65d58f5b028a3d9c070812b05b60b2c1668c291a2a343c2db83c9078e0044196832f09ea19dc7a78206828b320468b80e1059604aa01bc0a3020e04e48208f9b02a602c4026814502f605e437c8fe5006e2eac1dc85f10daa1e6435e80a51982400c1658b03190617cc65b45f1824e04a407082cb18ed0ee6058813902f61be408390411f36054c0268f370be2029201bcfe5028a05e40bd80a3020e04e48208f9b02a6013409a8cc71a1a2eac660900301c20b2c581812b0be61b5c65b8f4d0f1604dc08a841107721a443658c672072349c57580371e95343609a8cc71fca02c409c814502f61be40bc80a3020e41047cd81530152013405286bb0d7a1e5c3cc86a70daa1bdc39d8f5317563d9c070812b059632ac6878d0d022a0f24002805a9ecf31dc63c82f50791331e7f280b1027205140bd86f920823cdc6634145827241047b38fe501621be41018251028a3e1466f4f679fca04e40a290510146041c8208f9b02a601340528f671f0a05dc1018107027241047cd8153009a029435e87990e76028c7ce8bab1f76003c07083c918f13eee6548107027241047cd8153009a029435f878b0d9640027cec1392082337a7b3c6bd0f321cec37b86d51f36054c7b38129024e003c7ad82cb1a2e2eac1e48d0e9ecf054c05480ad026a3d6c7a98f6719562eac09b8d0f18be16dc02083c707a6024a7b3c2cb16062eac359c67d0d653d4e65b8d171ea60b2c10a812b001a08127adcfef19c1028e083813920823e6c0a980b1009a028c0b5816d02de412437c903520a20b2c05286bd0f321b5437b873b1fca2eac091841b1eb603840924f5b99323d4633e8d20993313a416585b709aa135c17a820904160f14615867905c23d6a20dcc7f09aa31e2091cf671a59028e09c8153016232640bd817901461be40918c6d17561ba480182cb1982320c20d4cc19902106463c4c83809a320a636d0410dd23cda37cc6f9049e09443748d168df3410467086e91981048e0518c9902f2041c09c90411f36054c058804d014a1af43cc86d50dee2eac37485f10246049400680e104163e7464041239932028c2f886bf0f161b2c0bd850302a6048c1658fbb195517c635f878b0d961aec3cb86e702f604e48208ce10be2328a051cc9902f231b47f280a30837106c65b40a38272410479b80a3023e048409a8145020e3e6c0a980a9009a04dc7ff8419175631e46308fad1ea2330c10a81ab040a1be43c586cb1fb53ffe09b80a3023e04847a68f5318ce10441df83b7042a08d46938af10412332401b86f90f161a4279bcfd9083233aa636cc9902f604e4820904b18da32ee660900498db32640bd904b024204d4083813920823e6c0a980a9015a013405286bd0d7e1e643c586d50dee1cec3658cc7175631b465b8cbb195e0bd42db83c504120f4c0418215012e3142636c11f024204d40bc8145020e04e48208f9b02a604dc7ed8c4b1f5a31b2663c107027241047cd8153009a029435f878b0d961aec3cb86e7028a33846758cc71f5a41ea64cc107027241047cd8153009a40d48288c9902fa412c1018251014a1aec35f87970f161b9c3658fff209a31fc79b8cb4a09b04e48209035020e32640be904b040609448288f9b02a613545d58caf18f204547be4fff820e04e48208f9b20a2054c0269035193205f4825820304a2029435e87990dee04d4090904f024204d4083813920823e6c0a2905102a6013481a8c9902fa412c1018251014a1af43cc86f709aa2eac657813718c23eb47ff8f50a09704e405886e8993304e48289041206a041c7cd8153009a05dc82482cb049e029482686bd0f321b5437b8fe5024a0034105904b193234b2828c0b10bf241dc83c504d826a04e4820903502ee412412782cb020e3e6c0a9804d014a1af43cc86f71fca4134696904f996a2eac09b8d2118ca16dc7a8821504114136824904b89aa19f47a650499a2a2eac26a8d0ea06b3f6426a8ce8a03f16dc687501d8bce2c12804c0e118e1401667082511a2d3eee7ed8fba9e6f04540c58f37207140067ed8c749fff)) (q (ReplayFast.packedGroup 6 0x346e20780850cfa31fc2488d2898c71af43cc86f70daa057c0378f4d05ce0bd46314af199b219f466d410797561af43cc873b15e2041c631c6bd0f321cec36a815f081e02ac057805700de3d3417383c305960f4c1ea83db0252346c6338135008a024a083c40f015e015c037867d020e34841e48ce895e31af43cc86d50d761e5c3a286a702be103c055805700de00dc0268005001e016c095812703d60b2c09a8cbf05ce21f4540c317033921f6218866d0cd2152c838818317c6179c2224789999608bc62a4429886219a4336854b00ae34b465b82e70a3a1e221dbcc5f045e338202bc03700ae0edc21480b5017e030405b80c320963e746318f8300ea32c4369c421016510a602b84290da621f47fa800690fb1b4c21490411ffe0edc6798bab0dd22a04801904e8da710a43698057006e3ffc28983b7023a014c336900510fa0bfc1568af10a5a037463e80b300ea1f040a881210f6d2bc6336866920b921f67ff84290bf200dc02b8513168e0edc8018f9488531b4c02b811d209a178c82a906115e210a4769849b1f6e3e0443e8fdb03de0e02833c6e703213f6e037804d014a1afc3c586cb03de3e7463980e11fb5418682a8057006e18b431082fb05fe0c3c24d82b2a0ab41342f183b720aa417e5d59002a09b0edc8268c9ea0af17e464f46d39ffe0edc36985f9193e105482b800719e6092c82750579ffe015c01b8513086219b433490571f064176244854ea0af0edc7ff86d30bf2327c20a8f958df2413a369c43100ae00dc7ff8513076e19b4334904d193e105482a905115e2126c244854f0da63e540ae81ef18dd3e5620a806f009a029435f878b0d9607bc76e46d380de04747ca8c7301c21b4c7cc505585d6413a828c5130cda18b431086691f060bec17f854f061e1234159504f80ae0edc037804d1ef7126c2448c771a2603840ae81191ef541367ff85f8a09734447698caaa03f04740aa8fb719560ab417f5009819e02ca802ced31f063442800c07b07a13ffe215805695e3092c12a8ccc95df19b4335807d07b6102457885ef15dd0ede02b8037076e02d405f80b70186318c03a8fed885602ca7ecc2931f7716dc53a4c6398c63b4c6284f9d994e3b4c67b4f6b9eae3b4c651822f18a13d5e631822f19c93d4e675822f18cd06c636a86f70e7606c21dbcbab076d347e2fc8f4c9a130e442204b4780f60f4419983cf0cd632b405980cf034d0ede5a382cb02be015c0378037009a342420785130a2a0edc24d848918f2347c070811902121b1c36686cb0f2e1dfc3c586e70df61b5c0928f530dd2348c20a8d1d1da632bc0c88137060a318467a807519313d4e207824f19a606b410585f30bf2348a1dbc057168e342401b840f0a260b2c20c8411076e0efc578885f0bf2349c22880b29e9f0c1456d4f4b9f820642684cb47049e057c02b806f009a029435e86bf0f321e2c36a86f70e761b2c68481b1093631e407084890212046468f4d09968e093c037815f009a029435f878b0d96015c21585f9183f013460f848901c2042408c8d2a98473ebc63d4c1f89363202042c15f00de0212104c0ab04e906c6165824f02be01bc26b84d105ea16dc1e2820b10be08241e985d9001a06ac0d881af042a19e4092813505c2020c3c38c1f1846010c04c47778eee1e7c67cc7ad0cfd2d1e02b8b47084e01ec1e8802704260ed47ec4b4780ae00dc7fa8b4719f2106479b80791f263f140f78c9919e933e65a3825702be015c037804d014a1afc3c586cb19f24104673c49b18e2038424481090232339a67ccb4700ae0eec684805702be095c037804d014a1afc3c586cb19f23b76026849b18de038424481090232335a67cc257009a029435f878b0d960b8c24d848903de042e026905919f231cc08c810a9a1301e402b8037193319b4334842b0a2602cc24480dd01b2153a1ddc25700de057c665849b07752d1e02b8ff519d601e47c98cdb1eae0b9e67580791f26336c0f582e68d3309241298ccc877731c4042c0e105263e6202bcbab00ae021405f80c1196a33ec76f8d08810b04e402b8d21010a34541dd8cd9168e001a1ddc05707761a3601b869905f5021609c80571a5a1064037804d02be095c05286bd0f321b5437b873b010a410467485b705963264105800d0249021609c80571a5a1064037815f009a095c05286bd0f321bdc66c808519d216dc16581ad0415021602b8cd9027234b420c806f02be013412b80a5010a0eee0f78cfa823f16d43c3408580f21af43cc868d0d761e5c358805700de0134117820f0426319410a81a9005a2b8404283bb023e004a68bc0ab04ed343643e8cce995b01ec6564cc78666033c2064cad883a037405940579756015a64fc2031a2d2b86016808880af04e426a8d2300ae338c128907702c201bc0268ae1014a02fc0608caf19ea3e0c64f4c83862e340a570c13909aa058401b804d0d7e1e2c36589411a1e0bfc17d829115c2334c641800680af135402b4c9f8cfa343a641c2ad1f06106c7e18cae95c307bc681830f19e9250633e8d228d330c3c68446918aee17da2f8c0c1016e316a214ccd503de33da1dccc61048207fe10c8f78827310b42fc41079f26084c0ff8cd8814710a42fc409d80f2084c013842907a1015e03c8f930426334c0da81eb198500de0588107006e02dc0618057189a) (ReplayFast.packedGroup 6 0x95412bc15f02ba0b1212ac10b07ae04e4175806f009a029435f878b0d96042c12a867d03de3b7466c425582723dcc0854251993e33843028bab0599086e675905304a9042e072813900ae01bc0268cf319fa09440af825700f23e4c0528ccd0d7e1e2c365821b09361224085467783e633322f4ccf307b3086c67e43d783de3342166cd0f0b6e2fd212ac05700de04ac582800d04c60812128d04304aa33f20a2cbf50bde2fc2072c057006e03948208145081e094463685f920ee0b3464f8419055a037405985f3119d0b3683b8057006e0f5c19742ad9a4a34745a3851284a3103c20a84110dd23d320a2c0e5006e0514128815f203e3e0c802810684a30514072904100ae01bc08e8037009a19b41668f8305f60bfc1808291055a17a42fc82030cee094405286bf0f161b2c1ec80dd195a02cc03a88cf02a216dc3f78caf026e318233bc03719ca328c63880dd022a038405989f900ea04dc62b45e980de01342f4867704a2029435f878b0d96107c1ecc04d19623f0c63d42cd828a0394820805700de00dc02682e70bf21be405286bf0f161b2c35983d9059a1a32359cd11193e037465686b28d1b269467542e7885610b433b82e70cfa0cba33bc42d083e349a2f4c41f19c910a60528cbf0d790b3616588550cfa02cc06e8d26828b039401b814502be057480f8f83058b041c24d8c76828b0b14072803705fe0ab41488f851f060b8c0a29041059a415a162c14501ca015c0378037009a1be405286bf0f161b2c16285f907b2327c68a8bab193217a468743d9a082015c01b832f07920f5e165885519310f260268ce6865f33a46968bab0596264469042c580de01340a280e50df2029435e87990e76410402b832f079230a46708c9f17560b1468743c9828a03948208057023a00dc1e480d90166215433e90528793140c33e8428865f05142fc432d87b6226a0a2c0e5208200dc0a282e31f060bfc7c2901f05220ab42168203059b01bc0268cdf04a2029435f878b0d9631d481c8115195105160a2842b020d05160729041085a32ec02b806f009a029435e87990e7605146148ce1193e2eac2158d0f1a2a0b162db83c916060f1c196832f059a0b1433b83d707b21e1a0a2c0e5208210b465d806f009a029402b8c630cfa05141658255a03a2c0a0a2c42b19d1041e0af81611a29039601b862d0c42039417d82ff061e0acc083840f028a17e4101907708323ebc656849b1a410516207843120a20512083c0e500ae1a3408385f9040600dc17d830f1a0a2eac06e8d03016601e446785b719bd041e34680e5006e3e0c02b866d0cd210c4828854b020e328466c851d17c617e45f285e70405041e7c1810705c6095482b468d8d1a039401b82fb061e107c682468d815e039401b8f830d1a3264083468d81ca10b410180af006e0bec1878ccf006e326412ac52d086200dc17d83011f0619b4334854b04aa1a32296c03705f60c3c7c18ca884ab01bc0268255014a1aec3cb87450dce015c28e8be30322179c02c9068820f05840aa8cb481cb041c0728d1101ba015c01b852d0bf2327c5d586b39a1e02cc2f4c0791f96233a296c10701ca0b9e20f8d1081cb041c02b80370c5a18840af80e5081e0b9c28985f90a2a2eac24d8489056a3304379852d1f8a0a4c2f4452d80a6349c60f8d2b1da61b1c6598cb70f2e419a173cfe720ee3e3c69640e582be01bc02680e5085617e417580a50d7e1e2c3658edd01ca041c215815f00de013401b80570bf20bac05286bb0f2e1b9c28985150a06014c3168621010a308c769852d09360ad46358c7d0de60642072c0e50bf22bc408380e50bf20bac02b8bab05ce346c16586b31605346e01b871f8cfa349467480dd15010b9e0af806f009a029435e87990e761bdc36a80571a4e0b9c7a680dd059606b417a83c310aa04a410283d3010604d410a809718cd0ca67c88c6681cb041c216841f1a4a19f469340e3878616cc2dc867b09ea0394071871e820f0eec194810700de013421585f905d63dea65fc7990e750ca619483bb881e10542088d1e8653057c083843100ae01bc01b804d0cda19a419485130bf20bac05286bd0d7e1e643c586d50dee1cec3658c1f1dba2eac24d8489010a3d9c2a783bb01b22a0603c80b290fb01ec1e743298856041e0a2810703e633420a2c4130822422a083c1070bf20bac5788bab00de057c02680a50d7a1e6439d805710fa0e6c1948cbf1f02057c03780570d7a1e6436a8145092234aa194c38b00de057c02680a50d7e1e2c37886bd0f321b5402b8329001e00441c48d29025521f65d586bd0f321cec36a815f00ae01bc43e8d1b059604a409a8f81006e10a45408d0a9a372eac65fc6bd0f321cec02b806f1a360b9a43ec6bd0f321b5435d87970e8a1a9c0af805700de00dc0268005001e016c095812703d60b2c09a8cbf05ce21f4540c0d915013e5606c819e820f015c037804d015e103c0838d15185205845d5842d1a1e0bac64f80a50d761af43cb87990d621b5437b873b079200140078011065a0cbc095812705b63e5467082cd0b6e081c1e386770bb20f5c3c34f95845e083c62f821507b602221e4c3c9078633841ed822f18bd3e061e48f509a3719f46908ce9078608bc1ed8c64820f0134216840f00de057c17580a518c62bc4083839b1a3534a62bb82f303b9)))) (q (q (q (ReplayFast.packedGroup 6 0x4c00382e7187d004e0378139002601e41078215045e40f40af832d05ce0e02015c66b0cda102408483b7058600ac14981450c063352161c2c30bde2b1a1dbccdb0526349c7a9812307b62a6a1c0c00701c63102196c0dd083e02ca173c01300f204a6094821281c7001c6248419186e014407142c3955e2b041de8a9c85830b2416186790f0d095e06e86d2825303540834125800e3124085c67d188d0426335866d0812106c63d8c4b07b62bac1798a9a820f006402f40e3800e30dc6218c35185a094c01983db017a01567d280888027004c02a825704f101560718c911fea0152071cff5020d004e7cd800701c6042c13c82c100260c0a072c007187e41247d582e6802718b431082b501ca0b2c0098cd318f2348c02881ad01c20a4c53a85ef03ba1bd43b686cf0219004e165862d0c420ad407282f501aa004c09281091606086c2db829319b5042616582f501aa004c0158513091204a466d8c6f1f8a335c2db81b1009e03845448799199e2b6c36483170212045c650412981aa0b2c336866900a20a4c640821b198231d40d88a890f322b6c35e8317014a153c63583a90172018c01c8c4a824b18b431082b5085604a403fc02b065e0eec33e83171a1500ae26a841b05263362009c2cb105620bc5368a75077e086c2db83c101c2336c0d68085021a1b34365877f0f161a5437d86d700260814092802b00fe085409a809118cd0c0e80a8c3e85eb001c61b8c2f1fb23122160c10b04f2038c0728007187233846718ccb18e233ac06a8419060602141608ed30752328c05c8c57058f00e403142c18856122428980071872035433686690cd633942a780bd18ae00e41608403074a018a160c03900ea03540a5809284070b2416184d709a219e42da85ad0f0d042e316862101c60ad4003866d0cd63fe417a8985192232546188c8718d2325c06a8293085a02cc03a82030215094633d82c1058e094217acff90c5a188407182b50cda19a433582f5085a17f41968c990a2601d424483830812153c0bf83811a1e412c62f8d1307b60e644424381859620bc42a885f109e0bb41de8c8310990cb67fc862d0c420ad4336866b04aa0354059807508120e0468790491a220cb462f4381859620bc42a885f109e106c1de829319a509563168621056a001c61b8c2f187e3b6c12a42f59ff218b431082b5000e19b43358c3919c2338c6658c7101aa0a4c21680b300ea20fc41c820388120ef441940e3840604e4071827885cf3454655866d0cd2152c688851d17c5082e696866d0cd2082a071d01501c5082e2a5820b1a4d09e664589848253107c09486690cda152c20780e504f2345466c8d2d196a34941978051018e411c0d8427989aa0b9c1058cab193e14742db8be284170b2c33e8b010a3a32da094c2791a1d038e0038c3f1882312416585b71606126c76d40378e761bdc36a84d5000e30dc61f8c1d035a0b2c17a820b006e04ac0718128858b001c61980c7188509363018ac2840704e424d8f5a80d300fc034416780723f1a072c0e5049e093466840e581ca338201bc205001a06b40958cd309aa3362003c1671fd6059c101803705fe0a7c0038c8e84070e041018167000e00dc316862105f60bfc18790190565059e5d5813902ce41041c082c48437086c64042ad99ea33742db8cfc82cf059c01b878f0405094626984cf0f0d080e0038c2082cf001c01b8167027200dc336866b04060944820878f055a0b14218807b079e0f4466380b284a3080c003803704a201ec1e880251e72404a128c03702721e3c1284381806e1e3a162c0071a010ab60038611006e325c64e8cad1fd109460038611193a321c5588fe8840702bc09c8037204e080a10dc5b718e1080e0038611193a080c820821a8407001c64e8611190e080c10dcfe9084e4032101c0071561059e3c78c90821719b4335807700ea01ec6268409065a3252072c2531995015e03b8f6e80ab058c0b38c7f1eaa326a003c037000e02d406080c300aa015c2f88cf700ea094421180b280af015400380bf0a59015600380c3018202fc08582ad00ae001c10d810b01ca327c0618037018202dc1018cad1a1e16dc02a897081cb039410dc0070182030c08580bf04360ab67ce85e88437001c05b83b7000e02dc05f80c31ed6042c7a980370e3e00dc02b8007018202dc061810b083e080e67b8d111a4e3d5c165867d160634942db8d1d084e0ab2085cff9000e030c05b80c119ee34447ab80e58596001c02b80551279001e072810b04360b141018007059a07bc7e2421b8216039402b866907020b1483b82cd04360f5c1658b030be634b47698325196e19de1828ad287af042c162905e8793086450143bb8de61a4a1c0c10b01ca015c31686210cd20b1483b82cd04360e0420c8f3700f23e4c8458ed3064a1c8c5d5849b056a343c1828692870333ac03c8f931ee5086e085821b1a4e10645d58d1c859b0e0467e42c59fce042e0fd80e50216094408582e30436039467b85e30846415a10dc3bb04350956165829314d9086e07281390436001c12a81ef1a1909560728139043609460038676843704e402b806f009a042c12a9041197609440af80a50d7e1e2c365821b0c0a19f4582832f05960f2210dc13904aa410465d806f009a015c085825102be029435e87990dee1b5408e821a84ab) (ReplayFast.packedGroup 6 0x30cc2db82cb1e9d0b1e3168621055a410c67e8adb0cfa2a2467d849b056900ae3358013005601e41078213036a091400c82c71f8e01e410981b504c10b1e0038fc71875099e0f48cc284c3001c7e98c3680573f9401541ff994207fc62a402b80261a640af806f000e00ac6208cd319c601440d682cb04c20cbc6718cf5000e3104336866b0482318410c80bb1406081437b87990d7a02942848d211da634742048a0108660f844ff83a51a31098667182cb000e310467a866d0cd20c946578305006e032c01c812b085e144c126854f04ab0ea4031412b95a6001c620866d0cd234842828ad5049a152201bcce319ea19ac1dc402b802600ac1638ed307ae108c17a832f05963b4c009869902be01bc0038c3704aa3b6c6238051035a105c01b87990d7a1c74052812b04ce2b4a095c2cb02be01bc1808f770522044c06f812b0db21dfc37d826104090bd616580130d32057c037866b04820f2417a82190176280c4038a0709aa0efc66c80a5035a1b0a1e4c0071db60f24616442385963b4c003866b187633ec26a82eb047e32f4501821d1f22316a1ebc007206230e2163c02b0846004c34c815f00de001c334832507ae30dc6658ccd1942035c1658305018a212456d8ad3077a0efc26a8acf014a336435d85130f2e145422686e7031e04dc1638c5487af19a400983250056108c34c822f0a2614541e083d70596133c0b3852c8af31134031452d800e30cc7dc830515b62b4c1df84d3810a126c61744cf802600ac11786990cd20c9421185130a2a0f0420dc00702ce30ea1ebc00702ce30e21e0c05102be01bc336866b048205441e782cb035a0f5c1e0841b18a2086405d8a07040a0efc7e8441b88360b2c1e0866d0cd60c147bc8adb18a60ef401e8acf1d9e102a20dc007186607fc61643d7800e30ec1e8c0d70d1d0f3e0af806f19ba315c651813701760c140c789af13561bb41df903285cf1b04052422f8cd2004c192805502ce19b4335824102a208bc16582e70782135465a81ff18c90f065698a03060a086462842e7994e316c67d813709aa2682117ccdd18ae328c6748137060a13544d54055800e30e461d8c331db60b2c33b402b802600ac1178ccb059601541978ccd19963354336866b0482102462a83db0432280202ac22f19960b2c0098ccd005619b4334832500aa32840658039060a2b4c26a82e719b108be009802b045e3fd419643b788223efa196c32d065f00e4773432d8cda19ac1208409065a0b2c17a832f19ee349410c84d514050bd6335824118b6319426a82f514050cbe1ed8a0115d6086426a8cfa865b19ac1208cdd18ae33a467284d507b628a417acc5305d700f4773422f802600ac34c866d0cd20c9402a80cb007208bc173c42f0a260b0e2a7824d897e0182117c05102be01bc09482cb035a093435e87990dee081410a822e849b093467b8cb11a4a031482d424d8822029406480c7194d08be01c80cb00ea19b433580951f3e0e9420141298cd219b42a58cdd194633a4672830509aa14745a040558cd2004c192866d0c5a1884335840902a2015421781098a26153c24682b50659015633582410cda19a42a5805505960f0426a89a115d62c045698a030106061462840558cd219b42a58cdd18ae328c6748ce507b60c1428e8b3080571a640af806f000e30dc6218c39187601440648411059606b405286bd0d821e643bf86f70e42081410a8219185a3e44165815f000e19b43348c3307020c1421785131eee153c149848d185d004e00980ad02a600ac6488c95190e01cc02882531fca09e464e903d045e083c1098419190a313410a80190066042402a80b90cfa3172084c00718620f7c1ed8c931d9e325a015c01300560bd203fcd111a1e19b43358c5f081205441ed8137138500ae00980ad000e18b43148621076e00ac6208cd31a4601fc15a8c79052604246718213004e160c7688579049a3472084cd23059629d4071c5e714ed01fe1db802b1a460b9c009402b876e0bac00980ad0cda18b4314862102520ad4015816f00fe40f4117821302a2009c071832f00de001c61b8c2f189230cc61a8c2d00a20a4c20c8033026e02e44cc8fa7077a265a071c013015a01fc1098027041e0854336802b02de08bc0a8903d03fa18b43108129056a0edc0378153016218a4334866b01c610242c1856f07120eac32b810905860bcc1eb829319aa2bbc3c441099a4e319c1ed8ba880ff004c09483b70c5a188415a902f021100ae316862102520ad41db8013015a18a40be807f03fa08bc109802700560494197c5831da100ae31486210b0600aa03fcfef059601fc1974129876e004c054817902523eac092432f94ea29b4091c5b7024504a6009817902d60edc1758153015a0494088812900de0f3c165820b1a5a0cbc65a8d25083216dc0d880c70f321af442d80a48417135433e820a876f3f94009432d8cda19ac204815107a20b2c19683d70526335465083b718a90f5e6358c7b076e312a1e8cce51946332c62b8c7107b604dc1498994879f19a4336854b19ca328c81a8ce90a3a2aac1798b008783319465a8d25076f04dc1ed899e870319a4336854b000e3b6c6238c4318661474580432d94ea29b41de8a6885eb001c8178c3e85cf05e47a8414585963eea084c00718720b2c17a40138026001c1738c308027)) (q (ReplayFast.packedGroup 6 0x3122008d0150056004c0038c411fee3124008810b00ee05d412b4011800e410461c85b70832093c7aa8c2f009e30cc0ac807318860b1405286bd0f321bdc39d82b720560854103801103560f1461a83db205a30b2015c013202e00aa01bc007187900ae0158007060500ae0098f550c5a188415a9015023a1c447aa8077000e30dc6208c33185e094c0ac8293005631242db8c390426008c79c8175021500ae0398051000e3fe462182c50822029435f878b0de21a440ee81a9035a084c61c40138056004c8208ff704f100ae01b802b000e40c461f4037805640c401b802b002641047fb80071876310462482031da6083a01bc02b0026410433580d9006e0bac071807f81b209d201bc0d9006e09da02ac16b016500de0038317187900ae003802b187e00dc06b8f9f000e0ea461f40378056343c009904119c23fdc64f85b71956001c61f816700fd00ae334802b064a004c820800700aa310467a8caf19c600dc18282cb0072032c56d812b1fea07fc6914055802600ac334832500aa0f44083410983660752083c013005619a419280552082041c01d810900be19b433480a90156144c2a784bf00c90426094820b059633ec65a83050245041e7fb801280ab41040038c3b00aa3fd41dc402b8056004c072c007020e30fa015c02b000e310408380128057004c8208f9b0056041c0af90411976001c6248c39186610642db82cb1606216c0d887990d7a029405a80b9185a001c8208c39059616dc58c86290cd609d42ce82350ade2c42015cff500264104003802b187e343c67080d51fee327c2db80e48057004c0158107024900ae00990411ff200ac083cf0301aa4104335827501c73d94121402b800e30e416583808027004c0158c8703e23232015c02b002633440f88cf2810b00647e3402b802602140158cd319ea001c0848c4080c32b741798a8a8057004c015808501c605bc7698107023e063c0bc84190d32057c0378007028a081461b8ec319aa034c30281a500761454030838b088a1d3439286c5076e0ba4430420580de057c009802b010a038c769811f031e05e40a290311da6001c31686211886181424d82b5185e0a4c1748a76828b051410d418f802600ac04280e3020e0b1c769811f2062083a08fc69902be01bc67e8cdb1a4e014420880c9014a1af43cc86f7023e001c0a28c48823f01bc6759053035a081410a82190651041e769815f00de0c0408f818f02f2086c0b382eb01a601e43358106843701e40038c3700a21c2410a8211036a3f4a0c7c699023e19ac769818f041e0bac11f821b199632e466a82cb042e1814504421b9da6083c175830102be01bc0b3805118a60f02107c0071872310c16585b72021063e0b7800718760ab482180d310be3fb20a2c0d300f20bac0c7805e823f001c624814519f9038e0428013000e038c6208cd319ea0426175826681c7004c042802b01c6042408f4107848a041c1084203800e042a0a2c2eb028905e603c80071876034c1758179031f006401c872b042105e6003805f1875038e015808501c60426197812481c7004c04280e300560bd47ad40e3800e30ec66e84230659021601580130d32057c037862d0c4219a41928109015a02146698cf51a4632bc0288305018a25046908179056a31e4807829314ca0b2c2f985e719c617d41364085821202b43348013064a00ac0c78179010a083c08f823301c632847e78ca681c708543168621056a0eec34c815f00de038c18280c5201e0efc0a2821b18de013c101421ba01e0144101c5e704d905161178cda81c718b431082b5199a309c67e9059028a2a2417480e2828b0eec26884d70582403a042c62d0c420ad433483250d32080c0428ca1194632dc6358293028902161dd815f00de0c14062900f077e086c02780a50d821dfc390824d0b6e0214665424d82be336c67582931eed080e15690430df9063e009802b04060f62091cad302462b6a084c669002600ac34c815f00de001c33681091882334c67a8d23195e014418280c5058601e44a08d21023e01f401c80cb0792144c126854f031e1bb43bf86c11fba0292161ccf5195e0c146918669064a338c1658adb03ff179c56e4109802600ac08481ff0406047c161800702ce30ca160c5b50b5a0b0453242c380f21a640af806f000e19b43348305018a0b0c66d8c371f8a00e4065842b0a2609342a7818f0dda1dfc36080a5009e126c63742c3818a0c1403c815f00de19b433480510592106405286bb0f2e1b9c166803901960f24289818f05850f2602880790842083c10a823307831a6c0f48cc4859b031420c800709a5063e28a80cb0072063c09a857901250b2603c820f046608be0f48cc88407004c015820302ce0492101c669064a19b40a88203196e19f465a4203860a08bc33e8c2b18ca04dc4d5899d040626ba117cd2d18ce135409b89aa83ff1a646668ca7059a33f433e8cfb0836316c05c8085093631ca08fc0790cd63e2410741098cd2004c192802b058e08bc1dc810900ea032c7f64109802600ac3348325058e19b4335824102a2047c0ff822f0cd2004c192869902121084289851507810426334866d045e18b4310842b0211047e33582410d3233ac6128ccb1946315c0288305026e0f3c4d5898b133a26bc27184d70b9a0b641648679023d0ee60038c491872) (ReplayFast.packedGroup 6 0x19c41bc869084db2234037807300da0d1c46d83e709c20d1445984fd09fe22843fa88c908721c6c3b2876904da0b1c1f2866302810f9e1bc86ed12020f9c45984810c4a195a21fc2bd07c7191c32d4347911a1bb4480806b0dae0d1c40f872305c20b743fa887903320af42a78549064e095c1914347911a1b5c1bc834711d6177433a83e70c5612044594347911a1b5c039806d087e19d42e285df114223f447c834707c51c8e039806d00e223f42e98263044e1bfc133874c8daf13dc1a288b2887f1bb448086210cad0de61bc83e711660da4475876b111910ee13c875487cf23240378073087e065a1bcc8a106f20f9c27a872287c710ec36b872b07c50f9e1a0806d00e6228439d83e70e7e099c03980710ea90de6450834100e601b445984f106f21cec1f3437980de01cc39f8f150eb90dbe1b7801b06f11dae2cd88fc8ecf18c42b946e98582081a21fc8fd0eca09e403980710e990d16270843f11b61ba427c8763114223243a983450777118c1dd443f80de01cc21f875d832e232221fc8c90ec21dbc25184e10a0a10fc290475b8a0a138c29147598b921b5a3aac8fd0e9b23e439ac5c70e691d0617482d28b7f173410182670b7d1cf632782b08e77174447e473985da0a6239bc1ff04f2170238ec2670dfd1bb637688c88e130da42b946ed8dda13a427287368ddb01bc03687090cc61bb40a087388ddb1b6c03788c900e63c5426f81971166118438e88db0dd21bb447e47098e761c243fa82db10ad1cee464863700de01cc0368203040e3c54156819702821cda39cc7f50e13232407d88b30faa12b438447378fea03ec45947358bce16fa399c7530e291cc6344819906451cae133873e8e3b1c7425987d48e4b0d8c785472381f61fd238ec71d11911c86446843f887e23f238fc55b00511c7631e806f00e6141436e84dc8e37141426e47118e122322387c2c10f263c62384c06f00e6065c23187630e0f1d4c1dc47038c7a3c62380d0210772185478c46fd887a17441f246fb8ab6156401446e389de1b8a37cc26704051b4e2188520832f13943694193832e064c05946f7a0423ac237ac265044d1bc62e286748ddb16942cc888d11d6131479d46e980de01cc27084f711921b4c45946e59f7a1b6a36bc07300e21b5a114c1c704511b8e037806d05be061409f46dd8ec61b668108f188daf154c2e046d58d1219d2369c46309bd06562808195016601d40a846cf808a024a01cc039012515362ef840a8a8f153433885468d9b05c408946cb82d21b1e0a1812c8d8b02f401a83e101110c4e0b5831303491b0e0b681a48d83037413a46bf8ac218d214ec29d05521af619e86bb867618d234dcf910296010411c869a8d6701c4127873c8d37053c2998695034102160428e8e8d3314cc0d04695863a19d2349c41f07111a4623284808d1b0c6433a467b84fa0a3a33cc3ab00c519de06e82768ccf104c1824611819e09da301c02d07220f842fac05b0be740ec04345f18e160c1a2f4c4fd0ce9095e0bd82568b7305ec77745b581fe03ac14745b38976119479945ad87ae0dd22bcc4f1041514b61f0808689af147c0c644d39e863f2222bc41f08ad0ffe05482fa847708ec33a414f81a2053c1ff809289a33ef410144cf86620dc223bc02706e511d60db81d4885b10b476a4473807a017a08fc093023e068a238c2f5041510ce2e78204884703441fe809488370cc41ba441984160f6617a830887af0cdc19a863487a3081c1628520879f193c15743cd82c23df21e4c0c31a110f1e2099068878b01b4570405b809a016a044c06d0111049e037812683bb01cc1e2405180a20772086c04f02190f0e03983c2878301cc1e3408780da021a1dfc63b08ed0eee31d8474877318ec23943b78c7611c21c0c7910e1d08163cf8204865f1e7c380432d8f3e1b72194c78b0eb10c163cb8fb486071e5c39c42f58e661cc2166c7330e350b263998706858f1ccc37242c58ee61dc2161c7730ecd0b063b98754855b1dcc37142798f0a1de2136c7850e81099e3d5877484a31c943ae424d8e4a1d32117c7250e6d086e3bf876a84271dfc3ad42118efe1bb2107c7990e69082e3d38666840f1e9433342058f3a199a101c79b0ccd07fe3d1866683631e8433341ad8c8e3cba04cc0750131025603a8094835701ec1e641a980f20842049c0750125024603a8090812f01d404b412d80ee04b2098c0770261063e03c8212800f001c6224179800e30ea0a2c007187104ce0038c368257001c619412982360632092c16b1ed1048e3c28702823f1004299410b8d123ae2083c5df047d03962618ef081c71a2475d40a5804a0e22042ce63052637ba015c03700220c3c009d06505f500460098011010a00da008c013202e004c00380e30026001c0528011005641043348325002602140038c3b18660c140038c39187630743358ffd01d230b41208f390432285c508817513fa16cc2dc8251188d038e0428c3e814b0214620402b80260044015808581d240bc79c402b800e30dc61d828d1fa5004601580131eaa01dc3168621002205a4099802303c23b7c158401180560394015904100263d5408e862d0c4219a4335801106460ac481587111e8e07841218085014900460158013023a004438881e10032008c79c80a900be02960159041000e310461c8ff70b6e))) (q (q (ReplayFast.packedGroup 6 0x16be18d83b90102149c0ca82f111861f3425c80750b5e1e7425a888708ca20ac799882f1b8d16be05682fe8a4f02040ca8796858b09ec16244e1889a153a177c2f30e450b1617981c2832b03ec37b88af0fa220f431f86a3118502061dc808105de065416c863701f61fbc3db84e31b9a1e3410285cd0ff1065617784e1032a13ac27188ac832b145416c81950a4e129416245278f96173445b42c582fe0b6431b807b00ea16bc162852708623ac43c682050b8a176446485258a0210220cac51505b202bc0568077032a1f242ec87010f95138617782f1815e02b403c82ff0bf21ff417987230ff10bbe16c86370f4e1f9407d883509d6081c16087bf09d621e441c40818636020441c8121026a145405680a700ee13843df40818f360c6c1dc85b10c6e13bc16c80810bae08143c68dcd04160b3413d82f305a204843e640818c7e13bc28a82d90c6e01ec03a806b00f201dc30f8207040a0b143c68dcd1e3212bc378827b09de08040e18e091bce36dc73b82f105de020409b8f7d0822105c29246f1894204d403a80770f3e224423287d51e6622746d1461f80f601d42e285d90b9a232430f88b709fa0da4205461f8a2a02bc0568077118e144c09085051c2d16c61dc84a509de0b6431b85b10b4e210a2d8ceb10f1a1ecc10245af85b218dc3c982071d621e9a1dcc31b114220143dd881307721f8427982db04f618fc2d7881d0d1216c44098811120225022d8c81d09e60b6c27c86f1126d16be31b807b00f2129478c878d040a24f430f88210b5e16c473b43b98c7e1bdc40e893d094a13ac78c878d0ea20ee23ddc31b0f36206403d807500ee1eec07d87e10242368c7088dd508ca238425c865b1c2a12d408c880f1a823ccc1d7881107b6384a470c7e10f7602b40538077103a13860cf81831bf10c6e15e84e1063623842d3882492830b6c27989379032048431b8936927b118c40c493784160b347fd49018b962082470c5a711c123f603a8079100f177440348e180ea01e447085dd1fe523e62d388e091d7131424048e18b4223ca46dc67304810c6e15e84e10636229a37bc07500ee1bda453c5a710c9227604188a68db31b640d84885843a085c6e1431b8f360af4270831b110a227409085a711a522762d387fc910b238444e88db051a2212470c215014e01d403c80771b3e0a346fe822104ea381a46dc07500ee087410b8da0919f36b410c8e48914302b403d82ff0021227610a87988fab1f543fc431b80ea01dc18d86f789f606640a8431b814e005402f801f03c20b6405780ad00f601dc37b87c90a020654146831706220c6c07d80110cea17142ed88a10e0220f444e88d89143007c0f08835116222760e388a08e0313ac38048338362408438146f79066176416c863701f61f2c38087d1107a12b437b81b08e0318dc252820703620b0438047cb8c6e1f2c41a88af126e3732419c4f109da03ec45747c985b218dc3e48833113a373481088c9036213ac07d88969193173445348a180f22282459c3bd0b75228644288a1059638f46ae81ef1c9122867218ddf052638da446c3bd09b121e6253884988c60ee2270c79b10d2212427088010242235a3cbc01d002a03fa270c28d10f220a43cb84e109fe140427d88bf1156235c474863b111a118c1dc84a70fb922362ec82d90dd11e5e43c882905b201ec03a807702a20c4418d81990fba004447480fb0cea22fc2e2863b09d6129c3cb88d6910b01d403c80771b3a37f410c8dfe90f301d403c8077047a090c18b88618ce60542424c28d1092218400f81e1014e01d400a807900ee1f7402f88791b3a38046e98dfd1a7a08641878311022a37da43cc07900ee24341008d3f03d6380a430c84710520bcc0538075002a01e403b87dd10c209042ee88f70b3a2442430c30f062e375c02f8dfb022a350a42dc1010531215e03c807705aa3224268484d84f21c5a424c2f3108d20be041889a90570bcc41c481f8482029c13b480783a2090a37cc6f90b791fd63d4868083870b640e147d58242233a3d9c7b3120e174c41047b38b8e1734412469f8d3e1eba3d5c69f0e291e9e2e6883e8f4b117420447a38a0a136a3d0c02d00b640ec1e2479f916e1294470479d80f201dc70a8e7905963a4a3cdc01d015a044a3ccc0a704e91e5e23187078e0e06c23c8c6e9076d070e2e6820104063ef416741c18382070c31a478b81b20c5c138478981b205bc0594787883e11623c2c59f0b322e423bfc58d0b26161c5c6477985ba0c223bac04b0b591dc63b882be8ee70b741328ec88ee305b432381a508bf130422f429b896e09443574295852a185c14d476d805a0f6c043476b89aa0f0a3aec04b00511d562ae84258c9a18d21a3c425068d1d3616187b30eca09e42f385bb0cff184c33f4741897212fc1b8473b819e0252391c2010bce39f2390c323029a19d2388c32704af095c2a746ed8a461b5e16287b28d231d4c3d7466389ee1b5232dc4f7090110ee31e86a287cb179c340426d8876236c37689010d0a0f94072826c88772324037807300e2138c38d843b0ec90f9e240862f0ad90f9646483e511b6141425084e300e601bc38d87610ede1484376890109861c821f2c6ed098224021bcc2d70e810d16068845a84db1bb4480826d0d0a236c1a288b309d622342518710868f0ce41c4434584da) (ReplayFast.packedGroup 6 0x1e8a613cc27184130a625284a9095a2552613c4a709562e1a612c1251db12f9e27584e517cd308e12f8306968313ac2728b40984325e44af84a312d51e9603a807b014e02bc3d24c1f89c62f0a2f2c5550bca16f236cc6370db1307628285ef077a3aaa607c1a502a12806500840a97fb0ef43914a5f94be172c2e685c7146129165228bf50b9a291a522c5c70ba629125a3cb470b9a171c5314be397c6172c2e68a3297c729842ec8bb68fcb1f943404bbf8ab6155c3e54bbb8b8e17345274bb588ca12f4240499d8bb626725d4c73705da1f925c9c5e70b76184c3404b89840a1ca41864b479836174c5304b1989d6138c5df4a5f96322ed42ec8a5e96630ccc1e54b198ba2174c5174a539632174c2e78a529633303c2eb8a5e962301040484b05956a0bb45a54b038c9a157c31a4af195e22f9c27489e095e3138c27789d895df2d5427789b2906718dc4194aeb8c9618d2570c2ad1e552b6e56d89c709da278256dc4f509de2e9a563cf2506112b061768ec8946b097c764498b931606a24e5ca3509c628da4e4c9c909c613a44e549c9977613bc4e44ab18bae081254dc4f315350236280808c9317156c4c54a9d89ca13ac5f14a9b89ca13ac4e8479188c61e4254ac6470c692a2627881fe8e3f15d42b7836b0e3d29d63f2873694db19341594a6585ea408a3c8c63b0f2128a60c28418942f0bb41844561867e15821ecc3d90f69284618b805f006d281e20e845c9403400420e840c9233061448c49a5816226924fcc11d02a1270e23580288f3f2a5478c47378c820bb434046198c32183430785c10f3e137a30cc2030e6e3c5430c49a5831e009c80046dd8c7a129436e86e8933b0d843784171856204b60b880ef0259266606d845c8dd3118c374499788da18d2387cc070a0a2fda1dfc70f077d265613782448b8715542f785c293230ba4589498b836a15ca4c2c44d099615124b8c3610ae5250613c87b10d0124f62e7820a926f171c60948858c722212480c5c70b922ff2467c2f31ff6402c34048858b92154c39b48799836173c60846b382be1aca42bc0c310ad0c4e44288ce825302fc094413d85b604f2044c0d9062500ce01980888f0b139443c47238bce1c8a3a6c5c70e99161e2c387848a5b02f4296471b89c61c6a301c0bd0c050f1e06383c691d713dc47543c388220f0a41cc175107123de0ba812c8d2f140434b48e985da3c72366c0ef0d990f1605b83c491c301bc0398bab192923260988025025e02c48008173002106563428194829f01040a746198c32137a461c06f00e6118426f88c08eef06643bb48bf9d7a089a45bc4bb090122be1978226914306cc0f2477186221dc22cdc17b0a25163e2cd858f0b4a303244ec5a70b222e4a448c5a90b4e2e3a42cc5850b3616645c9477f971e1dfc5c448578736147c2224039819600e2424c03b1dc9211e0ba812e827b13a409e48438abe00a21e1c32b07aa0f0a41fc1bb035120f60b580cd1f1520e62138512906b09f43db417782ee0bf21dbc4e508c60eda29ec269032114de29e85370ce91a7613282dd06190226110808888871a74221482f89ca212222fc64708bd20ae2ab856e8d2f177c047840c8a4713ac29143518062016c1a8820f0d5104162718fb08207041408186968577192415d81ac9027177433a48118c8e0af40d6443f8d0e10fa407c269061920160f481eb1aed1fe66c081171a7104360288f5d02191fbe1768f1d0fcb0c1c3f0c2f50f691d9e2ee81d10ece0a3a3eac03f1eb11f2e77983888f9302c405581a48f7f02ac2fe47bb837a07823dbc46b067e18d23d3c1930eed1e7e13c87648ebf1d7c09f479d88ca1e4e32786348ef300ec032477789f6152a391c5c70a0a1c8c30c86150eee16ea391c5050b8e1d34374409582a2010404a46f18aae15b2374c4e30a0a1362351c5df011e090230fc35706ce00a22d8c2ed0ef1149e32381ac8773395473185b71cd5021618d8085077206b429385a70b5f1644481452791fe165448843b9810a0ee447f85950c8e24421dcc5a7010a16a42c88903111e1a1c072408587720c6c3cd80af015a149c32282ff010a169c42382f3121a17e42f38e94810b007c0f080af00f601e4421808505e639d448385f90b6e3a52293c081063606b429389110b4223f447945278b4e0c6c0d680810b3a23f447b43b9863621942c885a710b221a4177c645035b1a1c32c408181020ee4453886881030c6c2938689032a06b404080af015a01e4414891105fe17e4177890c8a4f02041dc81ad04f6149c474890d11ae138c41485cd0402235c16c8857024203ec400452781020ee441488e9035a22fc48682c589d618ec16244c18ade18c414743b98d0e0c6c05680a705fe09d419042f189860f8a10fc0af014e11720d6c0810636211c10f8839035a1f9407d8805106a20f43df863b09c61e9c16c86e910f106b6343801d002a04d40d680fe843f020442386870636065626083e281030c6c1dc8081032a087c3f28839024201e403b8e09040220fa10fc79b11420c6c1dc8081032a149c17885af043e198c461421f8c6e01d403c801f00ee13a4090827b05b238246d18dd5043e082c16682d10526078470245af8772020418d819505e209ec16c863700ea01dc2e2866f0b5e13a4090820b10ae368c166821905a2383c171807f0645)) (q (ReplayFast.packedGroup 6 0x13d44d14dbd8486033c0494db99e060c9a6d7c1990a9136b61fe86ce8daf030c36b4967978e12cc4b344a5894a12b44b94da1894a12b44bb4d9d8c9a0ad26c0c2e51aa70b5c764422585b2089223bc01908ed026602080989a8707847a38d3f84fe0a3a69ec2731a7317740e8882a9a6f17742b74d2d81a6067a695c4fd06d2120264dcc9b005110be21787889537076c54d4d278182349a694c2691479349e06280c91aa50b9e02680c1048e0b9a692ccb306660042691c4f709722b660248480950f0bcc13d82ce916f179c2de47b18bb615d23d4c465116d1a0656c82f3150d16ee2e3868104f216ec5c9860d0f511a063d881ff0c161a02352ceaf05ca1a92690cd2103ee07b472b4d219c8e07c471d40db8a8a036c2a44d1f8c7613cc1024d1d9a3a16542d085a71815347668d8c130b22303268dc58b1a33167460c4d158b46304a017c02f00b51fe63fc811b022a37ca689cd13023604546f54d139a6e045c6bb42a783ce078c15381bc9a2303847e44d0f8742153a093c0e1024d34360e0818e9a1700b402d4d09815202c422c4d0584f60b424d6c07100de367a48bc9db122e06244d644d7818e135a681c1bb03c13406073902f022530d60238108985f345c2fd4a31866630d2516c4ad09e61b62515c647185d287667d8d01145a191477486590cde28c42ce85a9145628741d186f09a0328b451885a70b3a16a45198a2b143a155c146856f0cde0392516ca2d0b2228c267dca330b4e28c250bc2df142d249e3198627093d249667d8927094a249267eca3f14a2129c4964cfb896612b451b4cf985b6081262fc2b70cf50d161f883448d3f190434f8f1c956306f40f245f5872a0f7c2fa41298a36056c0944315862a19d254dc27b052d062e05f818b1f82016a4c2c4f913091536047854c9393172462f47778d121dda384ca9b139102ee2ed8708806702ec01941cb8bba072a203cbab0021040e0278102823f034408f43cd80de0f32202c4070ce6101236bc3910062016a341c6391561148629086d70d0533de27381b099eb012478280fe99d709a47644ce980920dc2673cce7183617445db4ce78b8e172c5dc49958a0a3c72045c08b1329303e03b8075181d339617487e499c701d403d840a99c3043c66eccb1093d336e08782b29937108c64d4cd98ab20d742b6489b89ca13c444d479189ca1e4266bcf83002124be174892e988305ec17d41cb8ab6072c2b746bb8c9e1aea374cc410dd133460a880f119a10896100822499ab3f7c0bc4cd383fa047416949978c96265a668c077005133360b683ff03492e9e5d38bcd09da2e725d3c4eb09e22e9a189c3131ce236e41108e42981f029c0568c0e9997332c7398dc5043a392a665cccb042e08846de4ccb9b5e086472249ef85da0ba44f74cc985d20b42663c1791fbe0042662c0a704e1330e06c81a499831e3c0a84cbd84020b3a65dc03f00c914b601a852c99733c5438d4cb782a201dc65a80e91fd601240088333005132d601380231e723dc40588cb3a0020042625c7931936312a611c2dd184532c62158388995f0b5c1748308995b09f41e74cab85ae3fea3c9c27d0f2532a616c8ffa994f03c47634c918c9a108c31a4a8d99222a32533c2e914cd328e2ec822a99430cc41404c9f85ea06248114c9d967e0ba457f4c9b8c9e265a626c56f0ab2156c5b6c0f100510a0613f82810051108e1418b6c808b01142114c2781620e22249c493090e18d25b6c2850051254e613895309662db2613c4ad094a2552546cadf05e62a320f5ce671ca207ac6c04c21984e30846268bcc99330ba416b868320160b4a64bc64f08da0a1431a4c9583a20912292c08f0a4932360248c8d06e1324e56882f314fd324617682e914f1323613e83d68f5f0e043d74c8b81d6265a644c16d05f531fe63f8e5703e635ca2a6c5010a99321e44e8b910b2a2e62642c2e91cfd320e13d81db1e0d1fbe13487ee990313c47644c7f83e231ee0fd8d64943f13ec36a44a9943e12a42568922943f287c25a892498f30fbc33a4c7781520bf22c4c58918310d261a5834889c312fc2704c7585ba190417685e704ca1f9238ec71d044d0f6633282ed07b21cda265c6450d0a132c32b445188a213942738b9c88a32f0c2788ba286930d245b5444988a211240594c738aaa16f2638c64b0c6a210e2ae884298770b7461d4c6f809611d262bcc57060d31b62ce8c1a98d711ac2ae8aea98d316745fc4c6788d61d52632c5d70b9229823a7cf230e9d29d62f38bdc86070c0c358450d85da179c53a421b85ce086c2864a3585ba28d2376c6ed0d0519fe33f85bc8b630b7423885b098c716745a44c2f89861972616c2dd185d295610287291859294e52985c70b9a172452a4c6189d6272a4a0c94118bf154c2de4c5d89d6138c5e04c5b89d6138c5de4c578e520cbc1124c5587ae0dca629c49f18a310ac2894c4d89622dd2625c46b1d8d31261348a0c988f1ca481147638b2a2f523a9c7630ea61e12532c2dd031229941054c458c8e0ae432e4427884e21f2621c5a716e5136e78a84da98831d8c3a983b6987f179c39b4c3d86ce15c261dc25f0fdd30e63378326986f081467c4c35884e06aa619c66f0ae930c62ab85708c130f6c3044c2f83120c32616c265061930ae00c802706e110962ab84248dbb0ef436e47a388c6) (ReplayFast.packedGroup 6 0x346e2d08d1a987b1a2461e4d3184663c7a691c0752011342e05b8d0a868b10741a249858d0a26122c9c14b0b2526b603689ac9a2311946914cc981a236b241ac64f106925062e489409727171c5c94c6185ae3322270c4f909c11bf627686fc977f14546304b038ab22efa3d1c4e50f450a0e1418b0299fb0e8422b4ceb808e3c9a668c0b91ad926be0ae8d10929b08d47af491982e62a023c8c0f901e6210a201c4f90bb611341b0840289b313640c18189135d136648c894c87a3081c3c882c307a2136254dc4bd06e51a3632384bd0cad190e3218a9a87f30fe434645218a0a1482639c4ff0f511f860c287e08a47062425385228e0f18ec38347118d1213ec3888730989713ec7894c3d89f636ba610c2df19d523a6610865a8fc323a43f08a1681b7036c22c85448bd717ac60c85ef183517ae2f385eb182d23be4778d7a84570b8404184f51d7a08aa5b7c6390c762dba614c0711fc130960248d56984315146128548983f155c5754c1d837a0aca605ce251bca04546b24be785f239fa5b0c2b90cf5197e263865e95af0af40ca437388ca1204024833106e52a1613e8c4a94e717bc6394a71851a0aca533c157031928761b087b093fb006401180fe93df008c0138c2b0e3e0dd24e4c0f701e2210a4e1c0cd012d0f762f389c8835710740d543d187aa0f741e84991872a259e0948fc100a11dae20b876a91bb08042f240ed81da270a426c5bd109a0b3a2cfc6fb03a223722c9c0cd0b1f01040494589850232cc31a45879746176452445638b0e163c2b1859f0b26302a2b1c58f1826158c2c7858892cb008c00b81d492a700f4032493b8df615c2412c8251ad607e472049318aae30f2497c04718bd249662f83fe920f0b7c16b89a091ff298c528843d146512962528966834f11340d348f98c4a18cc15848f382d2067a44bc5df08b11fe63fc889691cb119469545e58b8e179246ec5dd0ae52366100827b05e60b6416748d385ba1a0a42ccbe7183e2f32292c5df0a49214642882ed05e624ea33cc03b0cf1199e06386668eff2eac20245878efe161c42c8b9891970a1c3ae48c788b2160422e85df0da91a9662f81e6837b06f40f1458188b213e422e42938afa160431a410d82b6231a028c0bf0236016a004c2530011003616b86a48017036402a400982c6013c14980091f2e3e647ea800d00a10026004800b0219231e2098b609177056412483048ebb0f5c3ae40c98192181c22244b5874a01a2257cc2112a630a425a84af12c922c614788ad808e03fa454c99116b5229e4538a8505e62b5a453c2ed05d229c2340c68105da0ba453948a3891e121431a489f93de27c417989fc9137125424c81bc912f38cc6a781191bb5221e54182f315a90fce1f9868c90e7249467e486f980e129c5ed47a1816e1e82432c86503e607b46ad48659c7607e46b2485f90be34d40f88d3090bf07cc0fd8db090a324bc498482583da07cc6b04819903238740f98d48903307e40f68d4a8f670ba41768a6e8e031ecc46c87010f6623646ac480d83c60ad23fec0d700cd1f661768a668f6707dc0fc81ed1ac51c060f88d548d231a441db45af81aa019a2d2c2e91aa516362328aea88771c043ec843b0b5e01d400e801500ee206446985a50b1a221c465882b186221841b180fe8e031c0445385ae8e031f6421d85af00ea008400a801f101a21443fe88fd19a203ec3d9882509f622ec16c870111c921462d385ae90331f6447e828d11b920363ec85af003a005409a80ff11fa1f142d3882510ca1f4c45447c58bb61f123ecc819113e16ba3e9c07b00ea01e403b80831b76367c1de812110bd1f1627e836919c51f061b187a88877228c05680a7033a03ec2d787c10f8a16643ec88d3087622ea3e2c7d3118e10ec45847c1815a029c451819d034a03ec44d885111fa1ecc3e085af0c6e225c3e2887310de2034256846305b21c1a44dc0af015a01ec03a80210bb63bb417d8cb30a65225e45180ad014e067407d87c111fa05fc2d787b305ae18dc42ac20b05ea32ba3e0c7c10b5d214644d88ad09ce225a3e0c8510f8210ec42a48a3810a228c15b88dd814e005402f82750b5e01e42d388651ade07ec73748a38b5e23f447c489f8b4e23ca40cc5a10b5f16bc47f80af015a008400e8015003e20643e584c301ca19c428988a30b6611942408363113d228e00a801d11fe008440c801f0f96039407f868717f9206647f864505de28745fe8659070623fc0538a1d002a02b41778021034a01d400f807719a21404483886100c601e414681e1048609c440c88dd11452ff63388c0e943b0bbc32288ff015a00743cb84bd08ca314c08989078c8a09f415c88210562124477442ef857a0bba47fc45f0b5d23ee2ef8ec48b5f24442d783830b5222523b9c5d30ee50fa604183e891df38bc08a8dec91bb029c13b88d983e607ec0fc8e38904302b417d481d8bb61e941b08ce290332084412881d10322ff450e45af8b5e2442451c07500f2085e69988a31a5e085c69a48a3843208746ac489f8bee228c46c889f0b0a22a246cc07b11b223944838c1d11a523662c288d911de2ff446348a391fe237447d88cb17fa228a6b6c1370319355e23e837490cb2094483820110c934ce6998d57044235b238fc5db0e3d3736313828e9b8f0d1c34984089b8b176c2b649a389da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5a520c4f309e227124e5c6510b4125a642185828f8310ec1c282808f3f17740e885748f2b2efc4e584e514811c0e1ad8dc48d77322c07f45678b2a159a2e5c0290df61aea2b3c5671e4d12ce2ca84b3182a172c5d846dd88da3382326c3691b8917462ee86d48acf171c2e98a588967171c2e88bae864736845e584b312d104e636e832309ee3ac421d864f0f82119425c8d11113a34ac32d855706ba324459880111d8a0a7c09c43239d620c8c2ee85db0b8a193421d856718be169c2ca8bd51302296c5d88b5d0c7a12b416e8edc8acf19ac2b38a848647193444e827d0dba3ac431b864f0b4e16545ea89810c7a12b478c878d20421d4438181d1039a074c52d8f251dbe30545ae85cd06462fc416e8cf717611c0e2ba8341076e2fc2326ceb10e0619ac1c1855708762a14326470387063ac4415843b0aae34e478b8a85028b08340a285a70b562e545738201144d0c8e5d5840284af0c8c12b85488a9730c438183ad105619cc337854f0912152a381c82b0ce619bc6878c308dbb3ac421d8c8d113a1b741b18f2b1ddd1b766468eb1094a1b740e885a70b2a300452d879f056e1c0c4c08b5d193e1e523cfc6dd1d6232343cf8db11e5d1b76646889d1d62287436e4c958bba3252784c59514b51e7e646889d1d6210ec3cf84a1094a0d8c79585710aea18bc784479f9d621e7c646889d06c63bbc21d8f2b89763cf407a8f069ddf10ec2b888338ab23bba3cfcc8d1d6220cc79581d10b4e16546008a5b0c7a3ccc15b898116ba097c16e879e9e673ac4797c89d03a6073413e843b0c9e0acc0878f070cd63c92795c833191a317c79585a70b2a1c046008b5d13023e0c0c488189e573ac4646889d1e560d9c4198c5f162a09f42ee81cb1a6e3c9431180e705693cae758883318be15d42ee8b1584e61c02419cc8d0f0632347958eb10cf60adc41981cb03c520ce44e8a1d14be20cc2d38595162a0b5c5ae46dd8b4e165460a8bb117aa300436e8bf09e57169c2ca8bd509d63002793cc150b9a296a791c55b03c522762d58651113a16545c84c8d87063ac469c8eb10aae194421d827d191a1634335856d1e2e33641b48f2307963bc61398cc6991b155c21d84cd095e19344a98ef08c9b155c326856f186219ac2ed8c8c8d2b1a542a54f1f9e3e336421d856d0c5e18a43118cea9da33b440084f258876187c37d856c9dbf0adc0738ede99c3193c6704973922e06040c289729e47317c07a8ec69e3f10ec2ba856f06da1bea78bc953197615d2789c0e71d8d3c1e763855915093bc60038a849ddf156c75e4edf9dbe0aca776c5591ad93b7e6f581e29dbb13c436c4edb9dae1ea2252c59509493b6678080109da300ac66a479f83121e7a767c2dd14093af607e8ebc92af255c5bf4b0189ca13ac5804ec595b21de401b8c909d8703a409841398272160a115c5d904553af607a80289d6f097c80d4eb18ca234743288eaf87061682755c5d304ca169274ac2df1a3d2bae0768aea9d1f11ac6384e7d81d203fa73bc4ad12b91d8616d82f3132a141409087610f5923a623284f711d139d625c8d4e91d312e44744e7389f2153a728c08f0a020542082c5050209391634490068e23066437b87111879390e71c8df59c862e323ecc7d914f61f641798acc822b37d46c381151c691d7e3af84de96cf11946384993932613bc54749b5936a13d42778b66936b26dc27689b49c8738e45c5c5c7171538de05580b103392dd6100800c93ff309c7b44611847e1844121486196ea2b3416e89fe8f4f02b4058817302da38dc3d3840110c1025e06780969c5b0b7c0c0830c86932e645b583491c5a2e1a71cc5c90b9e2e5271bc0b11a121e9a4abc18912ad38ce20984409c5b10f47534733824220bc3998d049c2f177c0478242997b0b6465e4b7585b20b5c506434996ea0d245c74e09830a2552701c16902860672700c3591e612db607b8b6c898307442ee84c08217176c0854dff8d123ea26fec8130b4122ce2e588b29bb3190417986ec9a9b35346ec81191c5937ee0478df98bbe091240ac815135d37de0ad818c9be713dc2a24cf989d233e2264c1f51ad10f9e1b184c90cae19bc33883e68c4b188c31284c90e4937be0f28deb8ab606cc2b74d15a08208f2448cdb10cf5168668a85a1112216ac5c64d159bd634545cc4deb8b3a22426f3cbed0a0a2ffa6efc37506e2176c4154db19b62254a6d3c06d00e6369a2ddc5e70b75376e12f826914c5375e31c863b17a5374e1798adc993717446a94c798d76326a1f6c3ed18f136c61c187829b5f0ae45154dad8bbe069a6b7c0a9016211726b6ccb11dd5356e06e845c9467189c31885828baf175c5d685d914ad175e2eb85d5146531966328a570b9a304226dc4db0db5320e31c85cf19f117c617285f11905356625e88e48ec31c4c3b082d10c3a3ada6abcf170e352b86570813c9853091c0628c289aab35543754ac785da2b1a10dc06f09aa105c10d4d559f4626ba6a7c4650cb5352e2328ed90cb528a62778a2895db0ba41018fb11f7a185c630499f95da13bc4cf4d4984ee08f24eec185142d25d60c48cae84a730242538bdc849f094c1278e5489b313645a889dd030225d24bbc977129e061448d4d35935206244db4d3385e63c72668c15519a126460188990916f171c45b42258b9a0892173c07105cd) (ReplayFast.packedGroup 6 0x37cc23b819b056e27fc2ee828919ea312c1ae8e4b84ea02ac1c449ff8ade20ac4ff4df39c96132418d82b708ee37cc14381cd03a60d2415e8c869c970adc23b8df303a21b040cd4df38ae230c44ff4ca385c2020c651419b851a066a099c1f10265362e1988ef89ad335dc0f88d68899f321c26784c989920e7c1c983991b1536560e683498aae2baa188c4cd095e11541b7834883370c4423b819b02162eac663419b88ee0c4415b819b097227f467a8c311c95066e144847706221a2418d82b71b2a066c0928b190ae215bc3c38cf50cd637cc1ae875119613656188847705121a2418d83251efe2c642b8856f19ea19ac23287511b29085e1cf8216895312a451f84ab12590c4618d82bd062211dc5cd84cd13fa176c3d8835b06d600a40738b190add27fe2ac89ff16312d9e0588f6888ef0af42d04373804a0dd2188c31b057a0adc14484771d620c4477d8373099a03f407a870103c2079c0138cb316cd0dce15b82bd1d8a11dc7588efb06220a2418d846501ea03f41b986fb1d9e34947534ecf890219cc2b9437381fa03d4144831b056e0dcc0f3870086e72d9c336837288ef0a2418d82bd056e19bc334867108ee13347d080f501fa24ec2d0447788aa11dc2578cf50aea0d26264834888ef119407a80fd090231c423b86fb0add11de23b8e4a9d630af47678eb109993b3e15e82b71d623b1625789fd03c207ba758c0fd01ea1194192828906363354753cc711b2b0a9c38049cb98be0bfa3d3c17b0f4d257e4ae85a712bd0d264e58348970f107c22e434988aa0d22264c4c9071e0e5c6ca4b6b97322dac21e8b869d3f13fc280836e9c9707943804e3f81fa24ea6e6c1c704550d6623f83590f4a3af26c6c4fd0815201673381191bc90c9e15e8687064d1326753839d1b1906b615e8dcd035907be26488051abe07bc72544c99cb6132471f4e9780920dd273bc047036e18d4675855903a9397671d8db3043a39526ebc40d10f936e6012801b01fd087e22a821f0e3d364620f8d5a9ae302fc0c845b79ae236442db8d889b4f3354190431b856e0c6a6bec5eb10492f865f0839d071e35f26d0c36908a915762ae855f1d79352e1008a3e9a1f13cc27289d899ef10e45dc4ce1851e33660238ee4996f15f41594ca783ea3972399c2db0e652f562f58bd4993f228463f4be19afe0e5c74b4a418ece074452049db978213a44e644ed89da139c27a89d0938313a427389c09087276c2748be08eab1d544218c90903f01e403a881e97f7173c5fd4c5b80f201d41214a5994b20b5c76744ad895a316c2728bde85cb0b948124c8d83a223f43b3828f06ae0d9c1404c5586b60a0238fc7031d8e1c7a52cca591425167e1b1859e9897155c2c64c4391c61b8c3fd4c15830226c207cd0371bf503ce07c80f30df530060f78e7e97ab17dc74f4bbf86f60a025d8c8fd175f177407b8c4c973702ec3e2883295732ae44df49b1936206244ef459f81ea03f42cf4b9591fa177466c81cb1d7917d605b85f49633155c7764b018972352a45dc01f11751c7e381871e95eb1a24625417382e604ba561c66d196d1c0e2ac8702954f01bc6d346378c6e375a4f7c18f048522c613e88b08beb00d42fa48bb803227ba062c0c51175199e0ad86668b3f23f42cf4a9d994e1f02520c0490b6928b61a981a693cb0f5c0248376923703f462a47638c6a0f5c23c8ce88ea3119468880f518e118fe55d84eb154d12ce6508c70877f1e541df8a9d04022c021dfc3bf04022bd42718af6895b316c5e243bf96322f220a2c14509663ac43a88b9b0bba07442ba834106c6169c5618763172a18fc25683be8ea312cc5cd875105b2169c77f48eb85d636e23a8c5a71e111cee0cc84fb01d205421dfc665077d1c961c18d1c8db31d4441744b38b4e12ca2b3c43b06c623ac77780f508ce3b1a259c56701f612ca2cac9050eb223c2259ceb1173612ca11ac2350e7512ce3b18ac3172a18fc2568567028a10ec25986d909e216541b08dc5143a156465345958b2a2ec22b3ceb10ace051431ec3631dde07340e9843b08d311a425d87250ab23af22b3ceb10966051431e8567123627344f284ad133a290436c45678c7a3ac42598567173628b43b14567828a0e0c5ca44b3828a2ebc259856703a228725d7c99d1a72297a5cdc38302890df621d837c9263074c498437d86fa0a024f2c5a713c92e562ca89809573138c4e04a4194822ae24f2c59513c92b0e09c859515852da66f681191af52ae65cd84f5139928ce31986270f7628ca552c3a3093d2236231888c94b30b6456a48ad86ca0d54140489d957213ac55247c1851e03dc140464d851e25944564145913a19440a285ab9a7216821dbc953006d05160a280fb076d05161db85ab0ca2168432681450b4e2da427a89bc828b16ac1db87c114b218fc51281450db11f062d38a2705c226f20a2c6510b42155c25084651e160db465d87c10b1a19ac0a2882a94b316ac52c45e98bbe17a24e2cb95138a139c4eb4b9589ea13a45d0464d8aae193256ec35d0f1b09fc75e43b7939634e41db85ab18850ede2d381390b562a5c4e5863f0aae39dc5138a251e321e343a883b716d213c436c82d915cd0ede6e28341076e2df252dca5b05ae0b745044a5b94320b6456e4a25944a2e542e68a2694b304e452c4a258b8e174c5124a598b4e)) (q (ReplayFast.packedGroup 6 0x2b7a43cc8790b9224da3e0c9e709ea2eca057c0af1771158e2b18c108f770b7c16b89a68f670a243b140ed805203b4073849e8f630ecc1bf845a8f4f010407f47a593b613cc27289d68f332c342758afc8eff2b542758ad08e7731745f284e5179517562ea820a8e071ecc44343f387e61c0c0c489e08e0725441f989b28d830ba41768a768cc7023c1a98dac8c9b193408d81171a7519366a881191bb9189e23e86268c97261c2f3898886b30d6448e44fd8aba13f2313cdb91d2d1666229854e8b03160417982ed159d160653482e914f9158e589820114ad15861b58c548817281c205455d85b20b7456f452792a20b5c4a2446b88d62a5227eca0b05ae286a268cbdb1a962bfa267cb6505ae2c72266cdbd047d13066878bc309d2273a245cc9305d20bb453544879052080443444839d5a2daa23bce8b03e239b2224cb691d250fce0c1818116a90d664bc818512a10d2675183971b0d0c6e2778b9e862318c43198add1d9d0bde7048946857b32c4493425392e6252a10fc6390c762f420cdc253131102be1a58bdc810319c418e8150802b298c60d8b1d18122b2c1628bdc800f1de40cd80150102317c497800703321bdc27d8dff0e620bdc66080cf046a02cc224850f0eed001e040801501f602bc15d80068217121c15940af8102317c327801501f609f4497810b03a216b418880a7015e231c15d82bd043d0c46040827d002a066c62f810b03a207bc63382bb0ac5042e00a808101e2317c085843b1e0d042e040892f18be042c00f81d4843f225444985991115042e040892f04fa193c00a819b01e2317c73b81090c5e0acc2498f2d0b41020600a819b010237fc01580150102066c3988689032a13ec50f87a71bfa1bdc6ff87310e2209d406e80cf0eee1cec241848b13960a2c73b4007899a001a040c0150336020408581d10ece23f419887c083df1f040e48b6c8103066c2938081002a066c0858a9d004a1c7c012821f0036005407d84cd070a133a085c19b0a4e1682052c2d909a232a200ac19b014a00543448da700572eac01540a5802a1a240cd80a518be24bc085864f04fa3aec0e881ef116233842368349183907be48d8e74821700540cd80a50c9e09f44978c5f02160acc0d981ef03c6155c2c686ba83df029462f864f033609f400a810b186a0aca085cc5f0c9e09f44978ce108ca39d43ce81b70ad20752052c19b002a06540f780a503a21682052c19b014a07bc7a38c7e814b08240f780470516020400a819b0622042c6ca80a50ad6198c67a40a59cea029407f4311832a16820f7c19b051e189c31987bb10c900560cd8037002907ae336866b002234946eb40158336149c00a8c5f03de07440e481eb0bbe193c13e892f03360c6c2d6831101da0fcc6708c1c862301d418887a48637005462f81ef03a207240f585df04fa066c27e879d06b2338c2ae85611b1a3eb40f18c7e83df00544978c5f03d6066c327827d063607bc67084c10d750c6e23280f5036e39dc3e281d4862301ec05380af0b0210120f7c27d0c99005623b801503de066c64f831083df07ac00a81ef00f201d404088db063507be0f581ef008e0a2c6ca85a0802b07ac23b8d91002a192c1a383111f5a011c3608404802b005403a807b0102101447e841a8d830cc420d838903a20822188c19b051e18cc31383108c9711dc0f5819b0c960e1c6ad81ef1f5a011c14586c103a216b43bf46c18516192c36041ef83360a3c0f787b10b411b06326828b1d9a39dc31a80e70983133458c431b8636020223bc1eb010a03d438f85a08637177c3d241eb83d60aec0f5864f04fa24bc62f819b0d7a0c6c23b8cb1099a1aec6708eea88ef066c0f58c5f125e0c6c1f9c64f069309f435d8ce1196d0c6e13e864f0d7a119407a843b19d507ae0cd852703d50c4626685b5003632c41c48b67093d087610e88fe83d70c6c0f583f303360d2402380ff062229040128e4a83d70c6c23b855703d6011c14581cd03a21e6457541eb8c96066c14786330f760fcc26684af03d511de18883f38636066c07e80f50b4213043cc86fb07e60a2c56e8e3e87e713043cc8465051e3b1c1ae88a31e150d260cd8d4310c90c6e0cd8d4318fd07be0248ca0800f03ec25780068337066c15b8bab00220c3c0bc8ff11fc5066e18d847703de066c078871e857b03ec26684c883df066c18d81ef062e0c6423b82bd09f6204c1f986c10e050af615e831b03360d2422a80f101f603dc1448fa119d23a3c26747038eee120c24580f101ee0a2437d863487f307445d843f38a9e152406e842108b107be0cd82b708ee0d240f780fb143e30ac0f0856b0e0107be1a4847706360af40f7828703a607342b48aeb190e05142d48597183107be15e819b08ee03ec26682b706360d2425780fb18563c1407b82890df62bac0f281ee8693066c23b831b01e203dc146893a8337066c187840703360af415b83490e060fe41f984771e1e176c08584cd051a27fa1f9c3f507e5312e2fb882487f30fec1fc47038692066c23b87030f6237147d6855717561a4c20243499896123c1a44d7d8bee05146be448f88fa33d21a4c4770f3e11dc625819b06363a9c14381d3039a0d2424786bd1c953a9e23b819b0ae230c42ac8e4a9be718e46e64c4b83360c6c23b8df318960a1c0e981cd03a20d241988e4a9897) (ReplayFast.packedGroup 6 0x20c18180071306098c0c187ab181a0d8c3d789c31fae025c7ca8c4e8f5f2a540e28eee8f5718e44e047338e660c0c3aec3690bb603d478f47339832167460646e58c820bcc2f587f48acf001c68c8c0d0ace0c0e5eb85f1158a190416289e714ba2c5c13d82f313062fcc3998121060632a408b87aa8607048409e86e519510b1652e82c505b22c5a162ca5d058a0c0c5d985f101f62f5c278863b0bb22b14320875d157230f23aec2c50e1712fc00342c5980629742f88ac5182e2c5c16280fb17ad1a4634889948cb313a45f945f18bd6317c15b85bd182e2c5c2f88a5d040217dc73d45f183a234722decf8718bd0c2e17485bc8607066434484e1000d04ce19583df0ed60c0c043402b80360c2c015801b061617c409981788be3009c0f0430b9e7e018c05580d71e9207aa0bbc177028a2e620bbc30b137a001c595845f02ee2e12185c0fb061505de2f88177171a18e471c891a8617117c5c28b7309d6001c22f8b8512ba2cac0c485f102ee2e3431c8ae7061638e420c430b85ae0c2a2f8cae705d20c2a0bbc17712b90c2e0038b2a85fb191432c417785fa2a5c0038b2b15ce0be416b817704b209cc2f881d10bba20ac5c84177800e2cac17e8a9705da05dc73f825f144e07442ee882b1142278217ec007165605dc5a08a2704e6097c5738643170a06247148ccd19090a5e32082970f5e3c7214ac4a70eb505de44982b90c8e1f5433786690caa05dc2ab882b0de20a1c0e689970eb905de3bc8a9717220a340ed8def000e2cac54b82ed12ba0a540bb8e6d0756396a14ac2f91ace07d471e417782ee419414a82fd1acd0a5608c811b052a1c2c18541779cb2358c08c81771bc51f5615c8a970c82001c59582ed0c8e257432b868d08be12845b98b85031213ac376850516f9190e15c819489db0bcc321440d85e621321d5cc7704ed0aa65a88b5904c62852152c25f148d0a7659682e915d1088600382be83d307a40f881f711221de414683ab192638f20f4d0151f9a07a44488cf3194a0aa41528e590d1e039c0538497053a33ac64f41e9912230540b3817f057e4054192866f0ce20a343478d0101ae07a47248e891b8632943ea840d0aea3a140a2856507c22eb20f4c891182a0afc00383ab1122305414682bf000e13b407d817f202a0c940b3866f048a340434489731b3207a411088731cda0e0c0f344ed82fe224460a82bf202a0c943378167051a09146808689194225cc6cc8ca5044205142764ca59d16045c6f44ca19122305415f83ab000d327e0f68e4891233f3474981171bda40bc7b4868f01aa39fc0f888911cbd305660a8c6794561de260ac28d1f9a40548178c1518ce324e7298973022e0a946f04c6783ee3a2c08b8de905723da260ad015057225cc0f681f71cb12ec60f68e5892e72ec47294917922e25cc0c18b4e936326c40c18c1498bb19bc62bc28d1055305660a8b52848719bc13990651502090a4e1cca51386316262ac4bf18792a2631d8a8892e3271c2ed8970986f0be40084c35925a08044a24bb1822e046c6f08d011ab91976323865c88d7322c763828b08d51936326892104d2097c4954a0f976209a41318a0e976328f412f8b3c8c9b098c12f894e822b193408a4b7796ee35d40fc8e488b7b097c2de4b7783ee07ec6ae4373802e0dca5b5ce5303f2361a5b4c5db1d7125e669a818303022c92486c2851e21220e50a8f29149521a66628079110621a4414848705d225e2243c48712192d9e02f8db11e8a0aba5aac047039a2cec5424b5184be3c825a0c1d10cf52cee31786290ab229f6327842314fa00a259ac1b709991d6e3ad882f9e3620ba2cdc64f0b352bf625c88e4957317ac55c4a518aaa1be2374c50516ed0dae1ad836b0845149660484eb17b90ed634b852506820ed437446dd96a613ac59e440b881611522cdc28519b513b6528892d0306263a241c483181233dc5cc44cd8382133218dc4ed0dba166c18d444f9682113a561cb3b09d62d42120c07900ea090247cc2fb11f118ce3198c78889f2cd42718b36834f023c2ef80070d123aec0cc8ac3034d0236227808c8f4704843d14aed8b66001a4efcaed09c613a44ef4aed97ca13bc4eb49db93b627ba55cc503186d27061318dcc8dbb13b455c4625804a1b722cdc4e31381119e2338e0087cf18941f342579756335c008842b0b3619a4336848918820c3c21d82568d2b1a2434a4ae185b62b823afc2d715d9086e274875e82c3058410d410d818e0432568c3831db525ce1808972959f3fac0a84a9584c608aa130c26102f129f60878c1c94ef17645d049db8082276a534c6290ae513662f784d8948300441878036812b066427d809494530d8c6184a078bba09124ffc175016527867278e5f03d239fa4edc18f0999271e2ac855b16d9268e25f8af4933f268c4cf497984be39c20f9c1f31cb50f5e1eb84d092971214149493b9202301249bc07900ea029c6a445998b321de2493c5db0add246e16f8a2891ff376c5b28ddb11fd1afe5d68bed077a30422dec2dd18ad13460db86be846b3d8c102863b0c1a2f6c26885bc8087010c11a48ff84c6286a46dcb1d0b3a2c4a463c8c713b2139c4e348c789ea13a45d141a993fa06a2450c1e5114234fa44ac3171d6a153a445c28f03923af22ccd0310b32017a443c44d03551eee3dd89b305b6))) (q (q (ReplayFast.packedGroup 6 0x13c05680b102da066c6b28805009211f419883a31d2e3be41c484850aae16220cdc079025f398405ec00b0969013e0af80791cc20314712804f100a35941d28ef6809f04bc0af8de5009e36cc05e80c51c4a002c6678f831cbe06d40ce8cc31c0604d40a685310a82381433a8e6901c2066a0dac0c51c4a01e4730812f08623e0c23e8049199e06d429c85310e621a5407f85b50ad608dc4b241b5825e0314712831d02be37940058f831cbe013c6d980bd199e067c09a81430e42381407084891cd2066e20986b31caa08c47b6415f818a38940b5815f1ed1058e667816282bf01e4730812f018a3894667843b02be058e19a83370f25057e0248f8307790566003819c825f002c03c8e61096a31fa08dc323033503be0338d6480f336cc1f083410862031471280d9023603bc7c1807881df031471280d71aca01341f080bd00da3e0c72f812f042a1b1435c8fb3049a0f2428a903701de3e540a99045049e08b443240ef818a389418e82150d8a1ac472f80d7199e03bc12782310e4103be72f80bd00da0314712830502c6057c6f28e0501de1b2a097c00b04e901e672f807700f201ec7028e55080a0b2c427411b81b212b2086c3e10d6a08341e240d98076033206bc415082639ac2178e68818b002c06280cf8d1e3592066c00b00bd032e0058066818b05fc029849c816b09d472b40a1809a056c28e841300e2091c173810d042214f204bc51f02363d2c028400b8016033c6d9403f823601340ac80c5012d002e05380ab001600fc71287891cae028463d405d8822398a01fc0a11aca00b402e8e67001600fc06b8e6500a21aa47d980b51cc206d406c40b58142359402e8e67005a00fc02886a91f66035c73280a9025e14b2050c0a90196034c6d98e25025e032c6d980d71cca033473083e100ba399c0698e250a3e002c01f80b50a5a1adc35c8211049a110405084d7022e092e24d8de4819b035472b803f01ae39941d280cc836b0f4c1ed81739462398a06cc0b5015204bc04340cf8196033c25640cd8c0e05da02ec4890017035c7328e690016147471280d31aca03641df400b9cd2002c02e8bab1cc5032609b8e0480bb035c7328413007e01743a487470d5632fc7d980c91cae033c06c80d51b6638946b2802d1a16014422140c981ae399466782490496091c72f8e6b1caa03246d983db006638ec0da81731cc2012c0fd80cd1ac905ce1e1852d09aa04d40b98e04819b02ac0538331074a00a41c48ef90af6322a064c259019631fa02ec03f01ae399405a844107b636cc06780c91cad002e06b8e651cd2104c0058db30196033c0668e5700ba359471280d71cca00fc05a8001093b046c221cc0b036f12447334001809a1d243a286ab0cce000402d405d807e035c0648e648017035c7328e69082600fc05a806d001637940278165036d002e05580a700ba3894069800b09590176734815b00da035c7328413007e02d402e81b7860a1d14310844080bb05fc01f80d7014e333c0268d6501aa110c02e8d2107060dec24e8497036e29f46804443911212442a3403f81ae399401f83991ccd00fe1c580d71cca02ac0538ccf073a0e3c6b28e6101aa032c069803f0662122472b8db31c4a0e2424884851cd2181c28e815b1bca013c221824b1cd615ec64885248887035c732841300da02d4221862187a60f6c2f8cf011cc514961248f491cbd12b663d8e56825f04d409b812f1c09113e3d0820d8066085410c8e3b041a395206bc0d71aca03741dfc1fb1cad064631c85cf0405025e3a286e70182147c0c8826910ad003600683bf012e1b72006c525095a17c4100844f04be00322f8c3bf0e1114963cc83bf895a113c04b83bf0efe31d439943bf889e12b410a852504ca0efc0064525889e09ec25680970cb217c4292444f889e12b410a86e50c420ba404b82f904e618fc132889d04023db47384621889e025c310444f812e12b410a8273095a025c227825f042a0efc0a2885905723db47374659812e2b0a309ce49051a39fa04bc145012d149610082ce812f20445d38525000e164404b899d0b3a1962167c5e70cc21994167884d059a184c3da83e48e672bec2758b0a8e132f642758c048dcb29ac2758a6e8cb32f4c2758bfe8c4329fc2758a828be30bcc176877e895b1e5439d870907f2167425645538aa6198433289410c2e21322ddc62d0c420ae45b08b67006d159e3228656884726c44bb4253922e094a1dec423079d0cbe31481d11a6d026604c8c58844b089458b4303877a16ea112c09716be240c1748225038a0c0c4f3832f14ba071c60680fb138e2f5c31d8c190ee613c44938bb2865f347418183f913cd0c0e09a83030f8217c4394832f14ba30642b38c8318190cbe2f88729065e0c0c5d9809716be0b5c12f85d90106089c1008c168be3025c5af82e905ae409460c43039a3a0c0c2b38a5c860708940e2809716be0b5c75b81c70e5230345cd8bd71a3e173460b4225844a0c0c4f38d1d0acf025c5af82e905ae30648128729172a2f5c3998d1e86070c0c112ca5d012e2d7c12f8eb70e520cbc1128c168a4333c46a94097812e2c5a14ac1830529025e60c80971a3a159c29089e70cb20b6c2f88ac50dca1cce2e38c168acf18ec5ca8bd68a43025c181c3f91a390b162718520812f30642b38c030e662ecc52e82c513ce) (ReplayFast.packedGroup 6 0x399428c80cb1cc201240278ccf02860534092816b1c0a1f4413e867b02c63c1c1e781a512da0ddc18a84d507ea398a04bc5190716013c09486eb0dde0ca412684b70b4e0f1a001c001026a399408f8e6701120e2c027816502ae359404b8f4301923f24712800312cd055e0658e61074a0222000ce65023e399c0658e610092022400780011c4a3b946f280c9012e0e946b240978716013c04b40c9809e3d0c0d540978186104c28c87450eae11142d384b6809b003c0278e7d01922452000c15b1cca031c209811f1cce14640658e6101120e2c027800b0d1e35940268001078e11041e986cf1b6601b40168d0b012e1a9c180820d0ccd00060ad80c7009e1d243a580010d560844685802f1ae236cc12d8e3b1f5a395a065c11f1cce3994027800b02ae39a428c8413019638943478d650dae26443578135049a062c1e440cb801605840ab8e69023e399c73280cb1bca1464044838b001e013c4d786d104a212dc1c184a48197002c0b5868f0195055e0ab8e252062002c0ab8e2502de3994065cd650196067a0abc24b02ae057e06c8d6482af055c732811f1cce147c06380890716013c00580310dae025c35686af060208441268a67026a062c22382690345047e732800b023e033c0af8e611c4a031c044838b009e1b5c357824d02d2062c2448e690a3a38ca0c5c00b07a60f842c78db282d3013c0af8e610dae1ab41088e25018e04d43018db3029238140aa818d0a3a1224734415f87460222099cc7f129a219208fce650112047c1d18e60823f047c8188d64823f013c00586d70d4e3d0c065819f02d605a40998de48197013c09a814b03150226027800b0112398406580671aca047c712815f1cca1b5c3538f43092237944d781619c0a050c479411f823e013c0b0800705ee244a0b0c00b0196019c6b280891cc2013c09a815f1cca05840c5c6031b6505860b08135001601040a48e0500de05540bb8063018e013c0058d65009a00c436b818b0d4e1ab41808211031a10dc182820d84ba068e13b8e5682bf002c5c3411f81960224730800b02c22e1c73240cb9cce003c257811f0ca2399c0448e61009e002c1f186871dc239941c680cb1aca1b5c35386ad1e86084c25b851f093638946f2816f135e057c0d1411f8ca2002c1f1866f0ce21a1c0778e691cce0224730804f0016333c01883950336389410685191cca102c6b780410296047a106c04f1cce0224730839512a9066e28d829b00a10226024800f199e106c198837107a60224702819b02a6008c07580e71bca063c0dac557132d063e198804f068e0e24658842d1cc6103c73489af09aa1b2465f83c1031e0ee20a9c7970092054c20d419b801e012419883710836140440e800f0092106c1988a9c8113003c044415386620a0476540898092106c03b80e906622a7402480fe801f013c0448e65001e399c0a981b512aa0224732820d1aca003c7338153033637940da804f0016147c28c8e251cd205bc1078e05135e3bd43568d0b1b66052c0cf420f8286211a106c153019506d6005838d07363984034c0691ac9066e0078e67011239941cc800f1cce02247328153093639a428c819a835726bc80b8e048337013c4aa4153801e02242d9815306c60e0c32e8d1c82a7399c732804f1cc20ecc7808e6307aa258428f85191c4a39a40b78c731a59003e25d80891cca003c1e98152801f0224732847d1cc20584237804f001625540338d6500621b5c35386a91e86083c1a7800f0912124473485071f9237920b0c00b072219e46b2415388fa398400583e11b6603ec2c740898016022422b815302c2398c1c58e61065611bc02787a9029e36cc01a83df069e08bc3578d0b02db0ea46b2416181120566005841d08b5054e044800b19f904ce4d78e04818b0e9c06d4089801601e4044835f170d02262328f3080f3002c1d38b86809f0314712804f1cca022403c80db883e266203cc00b018a38940a98d6502da20140b580e7024a1b1c70280890c9e01e46d9802d016e013c7328ccf0a6a150c7348159026a066429980db0cf60a2c65688211e0e1dd473081331cc60fb419c81aa81b714ec2a185351cea0fec20f80da8113031471281531aca05b440280e702d61b1c0448e57018a38940a98d6502da20140b5804f1cca066c225800b1502395412385351cd2145409280791b6602dc0268ccf1c0a05847318835110d066e0628e2502a635940b68805024a32b40628e2502a635940b6800b100a05ac0cf81431c0a053409a81a5024a193c03c8db3005a02dc0278e65199e0aac18a868b1cc63b4c7348ad1026639841fd89e50ad619ea044c0c51c4a054c6b2816d100a05ac0278e6500160224226844b15023e0c0278e65018a389429a8e690a2a054c6b280791b6602dc0268e5f049e405c7808e0502c2398a044c0c51c4a054c6b2816d100a04940448cac82db0314712804f1cca14fc0058b87009e0e9c732415f828638120a9c0c5018340c47124079818a38940a5804f1cca0314712800b02ce359403c819f0a7e20142c9844d02bd01e60b38d65009a013c7328cc91cc203147128ccf02a605a40b7816d1c0a39a472f806f0d36164c72b83d307e203041248e630656105c214876a809f013c0b3807882bf001c41e4079809e0314712814b18fe3eb4432404f818a389403c8e6102be)) (q (ReplayFast.packedGroup 6 0x33c019c00f1cc2000c000804f0016333c36b8d0b1cca36cc2a18b111d76163a018d017006639a40028e67001e3984000804f001638942a38fab1aca00c40a2819a8067000c423402d80620142007c00f017a3592007c02d000a000c000800f1cca0e840ca815308f200cc69585a080670e8420f800b08b1003e0078db3005a1884017c04f000a399c1cd8d0b0d5e093435682110d523ecc05b8003000214542208413082239a473188f700f6113c7028e5719a2035c712400f800a399c001804f1992399405e8d6501860e6c00787490d5600bc71d8fad18fd00b6027800b01be039c0748de51c0a05740168db300663f24368824d00d2003e0018cc91cca002c2c780051cce000428a80c30736003a019c3a5026500b60738de501d23814027802d07160e946b288151a1500b60738de501d238140ae80df000a399c0008515009e3f247d18ef50dd61ab46688e251dee35941cf8d0a800b000c0008ccf006600b40028e61009211f41988153083633a407584f90bb606d46e34005805a002c3478d65000e0e5c01680050016013c491894704be02d2016c00500161a3c6b280331b6600b405b804f07160e9c1d1805b1cca3984355810d016900160198db300161a3c6b2804f042a00d4732800507160e8c3d083e11cc1001601a8e6500160004001868f1aca122425c8e69082600147308049083607442da403580160004667841f074e225c29b4033801600040018ccf1622163c2ef80330a6e3992019c0010972000400580030b1e13e4588868f1aca333c0198e61000a104c734852f1dc500ce019800b0006163c1e9804106620e8c0a9802301ce03a46f28e051bbe063a019c0010016000c2c784f91622177c3478d65009e333c7d68233006608ec72b8e550a6e39a42a08d271cca38941ce80a0806714a4297823a800b000c0008515009e062c36b89e90791000e0008515009e04d40018db30082052c0a48e251c0a05540028e6100663994063818d0dd61aac36b80cd1ac900ce0028e61000636cc0a58e25029238140aa8001026a1454027800b199e00cc6b28031017e063437586ab00b60e2c1ca8e67083e116420085368067000c6d9804100160952002c0031b66002c00283fd009900160058005096a3592002c0031b66052c71281491c0a05540008515009e04d473280c7031a1bbc12686eb0d56014c002802f1c76003c0218c7e801f0f4c1fb805d088100161ce8e648007000409a8515000639840028d65001e38940198e0500ee00d4732807907160e6c1988e67153a309203cc0b7009e342c06486ad1cd208446fb4035801e38940028d65000639840008ccf006a399c23e83ad0a6e0fec1b7856b10c900d609a800b006a01361d08786806b00b405b8ccf07a60fec043852b0d6e39a410881288067003c03e800109f627e2007c0051aca00b40018e61009204d4000804f028638140078de5024a00cc7328163006a01341e983db0796398a01ace651aca0e6c0db4033809e14d41f58e691cc613543e6841f0325003e027815d001e14d473489af0d923e3409384d507d6398a007c0e102ba013c2698e651aca00b405b804f0d621a9c3b680871a16398c1e9839b06661d047334005825e000e00180b7017203046b240038002002c0018e67001e379433c81350a2a013c6b286031cca14fc712800514cd003e0018e67000204d428a804f00161234734868f1aca180c732853f1c4a056c0c680058dd61aac8424003826a002c0678035009e0e5402685f507a617c2000c04f01120e2c00080051cc2000c007813500660f4c1f88db3006a05b4026cd0b016e17ca019c00102b2000a007c0030002002c00783f10b1d003e00580cf011236cc0008003083a003c0198017004602241c5804f000a0004001841d0016116c02683d307de395c3d08219042a39544c581d4809b03a470280890716013c68586a91f6602dc0028e61006a0004001841d0016116c1e987a1010e085409b8fd7033e3892007c053001e0132019c38b1b66013c68586a91f66002c71d845b07a61e8401982151cba395c7eb8a80809b032c07f4003800601e47334003823e36cc007804d02ae002c026868f000a047c6d98d651cc204d40a58e251322000a0abc0411dc9047e005800f009a1a3c00280891aca3984731832b0716013c2fa80b707be04d41a8856519b238ea026c0791cce013401d80cb808e219203cc0790001013600080890752379473180890716003c0278d65009a025c3538f43135e39f470240979aca013c6858c7f10ca3eb46d9404d800a398401880890716013c09a85f51b66052c0a48e251c0a2054028400580020e8404440019cca001408f8e670a3e00047124005800a00060008e6902de002c215803f887602ca002c0cb1cc202241d28e651c4a000473480cb1cc2012408f8e6701120e2c6b28097000a01346d94005818e013c00580751622163c1e983f71cc601cc20884410e921d1c3558cbf00a200bc0028e3b03ba3eb411983b91cae16e401f8e5e812f35947328e25000239a40658e61023e399c044838b009e04d40648db3029238140aa84d7012e35546f240c9818e013c0168d0b0d523ecc043876d07a605ca04bc0010007126c7344001823e399c73280890016000409a868f1aca000c04b8e248007002c00780031bca039c000811f1cce) (ReplayFast.packedGroup 6 0xcbc3ce85dd03a2316c4194063806e3d1403140918032133200bc017021e193c048845f08da0e941c18285025600d468e4091802e043c32783a508da0e0c142809102570a34095409181222d8462f8139004904ae01b8c1c8123005c32783a508da0e0c62f8035034204ac486402587e60d6200bc017003a008c01280910c4e123c0ad828d076d02460128625051a254c0ae4025804a024407a8e9682bb11b4142859b006e0a4a048c01700ca11b4142864f0122166c01b8c1f0379024600b806508da0a14012801d0046193c04880ed0c4a10ac212900104ae331a048c01d004a008c75e8f0518be0ae400b80651f422eac048832f1de1024627c85db08da0a1401280170c9e307c29b8409071202ac68b8d0d0121056e1b5856918f1056643c83f9168d041e083858b0b2225f2083c97b0b3a2602049c1e71049024604881070125055e613811281d303a45c084a716e105560738d6d1915054e3158d250cb500ae0158cb28287340c11e413782ee098c624413583a20a3a099c2ef1a7904be16f84711c5904b609681ed03ee388a096ce1f03e23872094c6390865049e093893f0b3a250a093c943024e16a400780c6824f250c2d38944821b072412240c792b6043449180c7024e24cc003804d128d049e4af8177021a248c13187c70b22167415d8959002609cc2ab82b90cf633bc542411f83a22d82086c17701fe16444ac410b9a72167400940ff81de34e400940ef8b3a05da075cf75080d01e62e6807881d312c4255804e81c32d542ab8a8481bf139c44640898d0a0222026c6410099035627a80d481a70b7406940d989ca0eea06bc319112900ee01d859881ab17641f440d38ba61bd2067c28b0621032e1c584a8819319c434640c1821611d2009c0c901a6033c06980cb01a62b94174830102ee255c15c82690182068471780131c51034e57282d705d205dc54885a10c8209ec6fa80d301aa2dfc07d800d16de06c41058d5308321fd47d88381059a09ac12e81890bda0a641e68d0481ab117c2d040d3952226e4069845f16fd034e37487e0818305dc5c580c1019f04e45c740c18c8605dc07d800d0181032e09c80ca819b16440bb40cb88be2e3a064c007164d031e2f3817681832dbc03d40bf8aaa22ca05ec60b0fc902e61ab86f0816f308c16e88af0e5102a62ef8dfb0f4e0912050c0a90142204456a405191420142050c0a10152031c50280bd04be0c0452c80bf017229bc06080b6818f02dc061c5dd03a20fe40e58a1d13b503061f3804f0c762b0205fc0b7001a03ec2d9899e817302e409c8b0e817b174c58640b99b5e02de58685a915c502d625e8c448143028458440a9828a2c3a050c59d1619025e17782f90b1102263438702810f0ba45b2407b84d2169203cc201061501de2ac857280eb30046bd406994160ba450d405d8e3e0dd202dc00709ee131479e86d480ab080416781c280a708042a9405183b60002027cbcb009e28dc2ce8bc50bba07444158050809f013c0a28bcc809f2f2c0278b3705de01462c88bc6809f2f2c0278aa118ea2f22027caf7009e04e45e6404f979609941808215001a0ae41398ced1d55013616e825f05da1f92021cbbb149a174c602403d8b9a080413d840c805b0e0c01a802d006e10ec5aa4035870600d4007800a806b00b401a85f7007900d601a802d04e608242fd86a5104900f601e81fb03ee358201ecd7903f2393201ac00f005a072c69b855703c635f2019c5eb189500b621d83a5006600b40078571186218bc31486310c46156c01a82bf00761a3c2e5810f054e0ffc15a4035805a15d4337868f0152035406989cb064900ce0168033006a15c46188f22806b00cc0b3802d143a051400783af06ce0ec425a80d501a6281c41f80350cde19cc61c854f11fe3a047238e6f043a370201ac56f105637ac59d81e4806700b434780d51a4100b6016803d00be029c018c37b1d8d00b61d2802c805f0514112402d9b620a342cd8383007a003c02f8f0305d602a43b387bf005a05142f588ff1d0500b617f831e801f003c072866f098619740168eeb051a15ba016c4c301ca19bc32e84971b5e00b431882870add00b607284c30c8e19a432e863501ce156c3cd861f051a30ca007c4c30cba0a341c1837f01ca19bc343845f0aea003c50e83a506ce00b477e86cf0486078c380402d81ca19a4337868709322ff40168c4d0ad211aa016c0fb01ca1a1c5fe866909120e94198837716da197424a8499051a226c0e08e171629003e2ad856e801705142f54005939e169c4e64003828a120a000c0010006003c73080311bca039c0028e65031639d44248d65005e1e9c6d94005801e00040058e75006237940078e61000a399c00188491aca0e5401680331c49002e20f80311bca039c00780030002333c00580431df239d424b8849087600d2021c00f000a000c000833b0cb636e201acceb10c9002e0058003000211342c78db308761ab410880311bca145402780351c4a33440968e04806b107c02a40318006013c01880e91c0a00d406c8815012d00d60078e61000a0e4c7334031801e39840028e67001600c41c5839501dd00c60188e05006a057c712800f1cc20014733800300021454027800b005a1ab41088cd11b6601d40208b110b1e03fc233878d111500d60188e05009e002c4d78ef50d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x15e02d806f00e6015c16f88710e361d9413c887b00b601cc03887590b8621dc051cd3904d9015e277805b00de01cc036805710e21c6c3b482c7027e060c3e1405789de0214037807300e21b8c0c286db055a3c54397871b00ae047c46288851199015e02b8308813f18e42ea409d8c7224f204dc06f00da0b7c27a8140812321fc042805b0b5221ac007859d10ed021600487ff00b62204037806d11aa13a416f8085121e016c440806f00e601b403886e10db6048c78a80d3032e209c45e81650072239a042c13f03021f6a004c0910dfe099c004807300e20214487409180120244413805b110201b4038809a8123002446a80910eca09e4485800900e601c40a740918122002402d806f00e6065c01c88bc81230024048409b81a6243a004c05b08be0022035c2ed00de01cc38d90291329015e17688368013002415c805700de01cc0368dc902923842004c057001201cc03682f900d6026c404882d05da372c4318265207e3a1a04dc00900ae01ac17c806f00e601b41748e190292372a035c06f00e6202c425887510620b647fd871905861c6c4384057801201bc02b850300d6026c405884b10620b647fd900b1a65026e03580570a060024037806d00e2026c089837919321c5c320812301a6210204dc06f00e204ac404406b8136015c41c864911c201ac037806d01e20ae413e8b611b461edc7638d308137015c41c809a80af01c402b809f013a01b40a48dbe80af0024037807100ae206c405880906f21c4c39489750f71015e051807300da01c402b884b10c6034c37f8eb304ce2e4c42e40578012015c051806f00e20b6416987130e521c5c13c8123059a057c05a806d00e22414069887a82bf01cc0388517061221fc39a887a816b01cc03885cd0b82183410540a3813e02740a4815f014602d20afc2ed20c502d641882e91059028e0368071057236da04fc15f013b00247b6809b814601c40378e0d135a00241a282731c16381c302882304be21fa02bc06f00da01c443a80a110360de438b812301a6238a004c057016a0274553806d00e601c46dd80091b960ffc48c400980e6027403680b50012058c6e8400980ae02d404e8aa700e601b43298dcb00e601b45538f551b3617f404d809f00e601b42bb80090afe36d20b1c16b02c5015e05a809d00da01cc0388dbb154e02c402b409d816a02744d68f010d4641943c7409d813a269417d815f02d602d4037806d1b5205a46d5416b816a31440ba816f154e394478041698cfa36920b1c67d1b9d02d60b4808f00de01cc03880b51182058c46f40b580e602d444c8723114905a6471806f00e601c443f886311a2355c1bc416580de01cc38d40b580de01cc03686fd016a1cfc65c88cc82c71cd43bd82c3032e058607d804e82bf269402b412b9006190464c4113909630ec416405b82262b5c02d41259192238202dc07300e2242c487805b117a04943bd873480b7044c09588f502c6016a095c90b02561ffc3ac877d059a0584413815f10cd05863ac877d059217240b041638ce619ac2e2890b02561ffc089807300da01c40b188f50ba2209c48782e10e6a098c38e41638b3a243a0b0c06d00e20b84114415f82561ffc089868900de01b403882db05a60b54171827b108a0adc33d8ec306423eb41168d9e824b01bc0398124829f1cd4487412b81f622f4485806f00e601c448787350ef60496161819711a9044e40887db0226204446a84e300de01cc03680070e361da41638125117a007407d88270ffe0b840c1813e824b044c40888d500de01cc3a9871a8227204447340b580e601b403886fd0e561cd2048c07300e203ec45e800d121e18ec48581590e6a09e40ff859d11ea0fe441382d910cd021639a890a80bf0b5c172404b889a39ca01cce75097203ec00e801708ca017c01c8547024a012a01cc05f002e12e401c88e5003a34247b48b0080bf00e400b84b911ca39d400e8b31186e0d742ee8d1101f6119465884990aae2cd4645881f0051012e71b8d8b093d00e600e85a0806717a400e88131535007601c83650976005c23280fb0066007405380ad00be044c0428091014e02b40ce801d02260afc3fc81450fb900ce1c1803300720d541b1804b08ca22b405a84d08123191c22f8c528067005c1c180fb0072012c25d85b308ca05141d280330c8e195c33780908067079c01940b58c8e347201cc7a90ce602d4120803905160a341bd888a816b00e473a84bb0b663c0c05a826f0f6102d601c84bb1e0619dc1d940398f5219c425d8e75002e119401c812b029e0bc407a9065022602d20a7c0170f5219cc0958c5b057e03f45df828e825700e42d98e75097609bc34787b080731ea43398c730b6612ec1228039029e0eca05ac2bf0c8e314a025c4bb002e16cc33687a91662004417c843f1e7a1c9200bc27d0256005c0af85b3016a0d540b083cb00220e0c327878314e2012c327810f02b60a845b34161802e09f4095815f016a193c232838307ad02d632784650f5219b41c1837b09a100960a28024802f03ec0af8c5f097616cc13e846502c2120456c867b02c602d449b801682c7193c598801118820a8455240b5816a04ac68e416182be16cc32784650ce619b4048415f825602d42d0401788ca1e743aa8791002d056e5d5815a812302444ed415b806e3d84008412b84fa) (ReplayFast.packedGroup 6 0x106327827d000e00dc07582b51e6a032a01fc011007e043c65d849702b61e4a01fc011003e043c01f83310712155c13e862f0c520a4c65d864f000e3a5c2ab86290c5e005c6378ebd198a1c0201fc33100923bca00fc01119760cc4327827d000e006400f8023007e18a42af81bf0df606e41c485ad0156005c1388700807f008c65d864f04fa00fc24b815b0c6900fe13e803f11462eac768403f803e0cc413e8041007e03ec0038e3703420e2464481530ea100fe198801f007d010603180190662193c13e800718fa18d423c89fd06ea01041fc82728083018c3fc828d0c9e09f463e863508f2051415c87630046001c02080a911fd018e032864f04fa001c79a806305610106327827d000e05e4020863500ca02c403188f880cb0cc4327827d0712077c1598063857201760a2805a8083344c6a6403f8046006402e8c2a805301240144011807e009c13e802100360ce40208011067a31e2020c03f067a006c010802704fa0194020806318f1010619c827d05463b4435e403f8ef200fc0338041057209f40038f35071212140658c1f0b410106327827d007e124424282b501460e1c659804081470d1c00881bc807f00fc3bc84c8807f107c34987fd019604ec01f804184fa1244451857d1b3900fe051841f08ba00fc73a80670d26028c003841f0ffa032c09d813f00820ae413e866f0ce610ec05981110a22367477585490afe064c0d48bab0272016c06e80a7150a15c206ec39f072612ac2db8bda807f028c20f803f0d26107c3fe80cb027609f405681111b3a077c2be8293192e2bac24a800701ee1a64098817c8083107c13e8897048202cc0888d9d03be15f457581cf0082037209fc007014609da09dc007014609dc033828d00ce0a7c3fe870081bb225c12240d195d6155c0ea40cba0023b42051c7fd083e03740518cd51965028e033828d0145029e1a481390b4622a2051c0a30ffa037438040a381ba034405387fd0d26019c15c827d000e077c2be829f15d61634451828d01ee34540d480a319960d2409c80688147085c065406780ce04ec32786930ffa00dc05180071042057413e81df0afa00a42c680f7116104ee32786930ffa00dc05180071042057413e8a6d092e33ac14740678c9e2f8479f806701560e2409d80a312a62492051c27d0e7a028c157413b81563d140f5412586d20492095c9e317fe1d845894125898e353a091c1e71e8e078445d8c30823f0bf4337882a82272fa42658bde820333b47148205034202de07d800c816b07ec0f940a3892e0a4a04dc42113fd02463858c3c80e3190446740318b3e03ec01887c51052200446b88ab090e1f4a018c46501ea03f437d8363097600c4767406b93da179c4f5405b931201ac4b5898700e2016c293895104d2143400b893880d7261c02d8951024e18ec03589890b8e01ea035c07109e624741fc806a80e3049c02d895105d224b475b87290e263d8c4c38c35197a186c45b898880db18ec2bc405b80d62624042898900b6258c048892d0bb2001c0368a2912d6261c325807080db001c048892d1312098c02d89630bb21f740e281cd013625ac31d84f100da261a04dc93108d1024669c82250b22262202dc989000e016c4bf899d010b164411240738db20ed43b786d280e313c431d8127125a30d413182d900df22fc54485bf0d421822036c92d024e30d416c8ebe80d725fc02dc59d1311015e2e68a728067171c1024009828a002402d809080130024019805705be01bc03687b9030201ac4018a170e520cb409d406b8066002404282b900d6065440d406b8066002402b806f00e61b8c36d8f150e36205a004c05705be01bc036807104be002403582270cc204fc156872f20450026004805703021ef412f806d00e21f5c17685d3016d01ae091872d2045002602b82df00660214004805b00de01b4038864900d60994069827302461cb418382e3057209f40b88e0e80d701ac0e28b61010901ae02b82df010a0024036807104be088c38282ad0c86310a02bc05b00121fa401987df04be01b403887fb0ba602dc17487e68067015c042805b00de01cc035803310ea230427480a3009e026c36f86db07023c5426e84df1186140c30a861d0c8e12f400b849f1076040439c409b80ae00cc03588c109d2016c43a82df00de01b404d813e8147230402d887505be01bc039806d08c6086c04dc1810f9d00ce042868500d601bc039807101461df43bd82cd058602d404d811309d2065c01982df0c3222142e388f0806702143428009024a016c019886c8227016c037807110e20de4429409b80d6021434280a30efa0b1c004812500b6044c438809b16d22262089c06b010a1a14051877b058602d41338009024a016c037807309d2065c26f860f006621b445c82df0b8e080a051c0850d0a01bc0398071014602d439a85c304da159c46884c7032e22e205ac06f00e62334274819709ba22d4281801711d1028e03980711e2a028c05a87350b2902d602d887b119a23b416f84e903222412051c769059a016c0378071014621ec1bc885c814701cc03885c3014501ae02b800900e601c43f8806b0eca09e43fb87350ff501ae042868500121fb4092806f00e6065c3f5803389ee00ca02bc00900b601bc03980570fd21fb438d806b0eca1f8c13c80850012047c3f987590fed)) (q (ReplayFast.packedGroup 6 0x1c4206fc74f0f0901461488051044902ce01e80b31625037668e837d18e1020608e81fd01021a8a069cf6d19bd033606680d1800e140c62a40cd81f6069c060cbd3007a30445d686bf01be1d3460940b7962631945e984eb0c6e295c16c81ff040609e47598c651826145460885630bce379c33f40b588c613ac1e840b398220ba416b8c1310f2179c13490250fca1ca4305803319f213944f180fb17a5027e0c4805a80cb2b241798b1a809b351426a8d88809318bc319401f803a007a01ec03d002601240608007007b00f4261843f0092034c0594049816e012404f8bbd00ca15dc01e804d0226033455682ed0602130c5f5826912de0be40c484a71c6a40dc745404d802602dc05a804980ca34e40698013009216a4523404981a6012401e80fb01a2033403285570c8a01342f181230b05034e007803c81a3033401e806508be2aac5598d3913ea174c54f800d0c76299449a4065819a01945598591155d0196068804901a601941fc8a4280cb0194069c59101a6291c02685ef17e9034e06883f90091034605b80d0819b00f4065cdaf0021030e2d18012816f168c0668383002502a6258801281330adc016403d828a030c01e8bf91a72021201ec03d14922c1c5fb820117f2179c16c80990b0e2e8c131809f08a208d42df88bf0f02182201ecbf917ee179c5248b0705b218ec3068bc3007a028c55a409f81f6012204ccbf918d22fb404c8361018d02665fb85e7009231a45f683f91492174c2ed850111ae02642a886290ab2155c0798a01044a2f0c03e8b0711ba18ec16c82010efa1be4164800d01a6287c5a5409998d237145f6406597e231d45f74049816e0e0c06588110132019404c809f0132161404c85cf01ba18e402480cb016e02a44ea8aaf04d20bb43f78ac11236140c4c2884281bb032c15c8a2b016d026605b809901b9012605b8099009203761c180d197d616445f44049809203362ce809f8b162fc2032c58b1689012606580b709960c6c17780a9009226fc5978ba1173e06140324049816e032c26580a9019a027c17a80d113a22f94024896c81a3032c066859d019602dc4eb89dd1b5e2aca066c2ef18c5032e0a28099018731a45f640b7802602642d180b58b522faa04cc0b5002602dc04c8d390b2e2fc205bc0c7016b030c04cc145013202d452489d917f200c41318bc30c761644112899d174608ac01ac1c5006902d60078099816e026406389c4813302dc0038011002616a41398a471742275c5598b49054a02d404182ed013228d205bc145016e032c5788afd0981032e05b80c713be04943d240c78b52004a05bc007002602dc060c5a9169102de00382730022051406080c711fe02dc1108cec818f004c2d48d591781030600886f30c7603044c68a47148a3082060c63b148a28d205bca4917f22c143b940b594ee291a054c0b7015202d40a28bec816f051463480b5816a275c05480b50b3a274a05ac81101520b7c059cc63168502a648380a9028a074405982db135606b44ec40b395a606b458340a98152263416d8a0281530b6417089a0814f317c0e88811027221e2051c031002101062538040813b0b5c42a407380b6004c008877900b22a3417c8d7a8027028c22f80110025010628280728027001c0098b25008226a453d8acd0ec22c8a020c01301f6018c0098a7b164a01043ec80ff0c761904506886102ee174c0828b2280cb203c17a809c8027029c03289b705be004c0bb82690a1a2e0a032c1770082029c00980a900ca02dc1768a3502162882054c63b02c1029e00980c703120bb405383090e4e3acc5638177187e14145bd40a78602218407f8040802705dc020810b060209cc0bb89f304ca0b745478065018e062461687290202010405480a711a6315c0094065944a010469c8e42808301040098e39019a2a4c5c080410026001c594806505da18e448d80fb1375019600680cd1526001c59482ed1702190405980c68083028c066888f0c8e02d43348671008212f42328bb515b20d740aa86fb00c901060668a9301461a1c59482ed02ee00345b8863b0ee6288c0f381d101461a1c1fc8779008102d600380a30d1a033459480c7019a003454982ed0c822e04059c18901d21bb42828b788157099467240a9801a03ec4c940a7814e177405440a7814e02a60778012814f001c43085db04e604dc0538011000e11540bb85c50fb20be46788e8901523b2458f843d164902a605b89b4814f117c051c145000e2cb405182d715d1028e0088a9902ee001c59682690a1a2e5a033c1fd14a1019631a81570579018e0318b210b522cf2031c145167e003c59c859d167900fe05a8d68801300240814011807e254c003801102ee167400981d104e604dc0bc81cd03a610ec13e8063057203446434063807e254c003801102ee167400981d104e604dc0bc843b01c101262e7863904d204ba020c0c7034225e440c403f802200fc5b08c86807f00fc5b085aa807f1de45b0867b0022001c1398701053e2ddc09c829c8053193c13e81090181007e2328474802300fc00f80110662001c0318041104200a2020c0110662001c13e864f003e00fc032838900c632ec02082b5056215f42c680490876232a024c331071201246ef40638c9e09f4003806300cb3cd41c3880c80c70cc465d8041192e0e242ab80f506e5) (ReplayFast.packedGroup 6 0x144a010c0a31ab20f9c32384bd087e005c23280fd01ea020c581863504fe033c01087ca821302c47b48cdc814735641f38647097a3ba42b385570cde19a43d9856c802f005c05183e7002103b63358a688147028c00bc64f002e119407e80ed003e119400b864f002203f407683831a3503e6410818e81db16ec23a8b6081bb01740c08ae081ab1fe402e409f88aa000c06a8e9880e70fe400f863902aa03ac0bc80730206027c01e8caf02ba138c238407381d6021c0bc815b01ba3ef407681c9011e177c03940ed81f2385c6698e5081bb1c9c04785df02aa056c075901b195e096404f8df9021a040c039cb6d051a28b4039404980960aec2d08c5f039210ec49780f10092037206ace9d09aa384a041cf01186d01160228365024501160228363000e004409582bf01d9011600f859d0b4200742d9813f075e007c2188341008a043c0e3808301f604ea041c0d501061d0c1648ca304b207ec42f81091a5d04ae0958eaf1dad03b625c80ec82570d8c6d041258b222d5a091c36d0b4103b67a080370876197c02e841f06623b5477c8d1108ca03b43fc80e7096503b62328d110a6a150c474828301d9004e1ce8012820b0e64009405980b2004a080c597002503361c7801281830e5c00940ab8956004a038c4a3002501be2738302809318ac024406b8c5a28ca02ac4f100dd014e05582e90c16185c02a403982e601c401e84e90182007c0688031019a00e406b813905d201ac02940cd82e62bb40c240c182e601c473a8369030901c606680310bce057c00685b3000e0044038817507b2030408040cd827613bc08140c189de0302038c0070049019621c801280b714146ec4031806201c402d8039019a01c402d81310246058c09781370fc20492018c12f026e04ac0a7810500620192097c0fb00e104ae03885b300cb041402d8131025609940088273044201945f3403180e2016c0988031003e097c6f941258146049207fce2d00b901c601e812f00b604c4038812302c601740bd882f0a4501c6038816100b604c4038810505ba04bc272863b040a1ca475b80fe823b1644017407180e203fa05bc18100b901c609784e50c76016c0988071026e056403d812a80e3016c09882d7042a04bc090811d016e049465580710e2604ac3948601203502de0978215023a021400884bf089a05142a3815d0a1e074405b90010805051602d813105d205fc570411d8242016c09882e905ae139431d811d0ebe3a54101850b0a121ca47de837905a206bc7648c29195d01460a28050803f051400f409f828a027a032c14500c9028e0a280a280e705140394031828a00c2035c14500d505660a28158810f05140434069828a01a20c8c14517a9063e0a28868831b05146ed418b828a236a0c2c145118d05f60a287ba815f0514057417b828a21ba0bcc145099d05de0a28a7482eb05145774173828a130200ac145002905c60a284fc82db05142ae416b828a23fa0b4c145151905960a28c9c82c705143874161828a2d1a0afc14515b505760a2887882b705144884157828a2b7a0aac14516c9054e0a28b9c829f05145db4149828a2cca09fc145177104ee0a289ec827305144c74137828a27aa098c14516c504be0a28bda8257051460d4125828a2b22091c145180d04760a28908822705145544111828a28fa087c14514c5042e0a28a1a820b05145304103828a3022080c145157903fe0a28b1a81e7051457940ef828a282a075c145163903a60a28a7881c3051457f40df828a2b2a06bc145136503460a289a6818305144cd40b5828a2f72042c14519cd016e0a280c100b634e40a28084812b05141a5801f03a22eba02dc14514c2001c02d89eb019a00c45ed863b012a2edc60d80351529016e0a280cd012a2f8c02d4095828a001c4ce8085810a306a02dc145000e016c066803117b602545308b1b05b221bc5db81450c76301c01e870f016902960a2859d003d02560668007134605145a380fb17b618ec0038a61163611342298bb7012a13c408e80a501322b22066c145018331b400f40b78bb60d6c03b40918122284a059c9fb04d227c204dc2bf1cfd023680a81670489006e1a985df0a9a0234239828d067e006c013827d006e31e2048c269149d022e52982048097012c335808b048a059c025866b011608fc8208260811719ac025808b013627bc04880191421026e0478167006e0c3c76c40918cda19ac4f78cb502a1012e0258f030cda19a4175832502ce2b3a025c28d006d00ee34484fb000e012c25f803a8097012c722809102f6001c37b8eb51346001a025c007034e012c04d80b3074e1dda059c4271481026e37b84fb0e2230f428880d6809709bc37b819909f61b5411c81510e162bd404d8c3c803f00f40598b5b000e2c4c02d804b13c60b6c09080b70d1212fc00f8abf05e6341438a838109da0e0c112401f800e193c13e82b718be24bc7618e1511d6323c6a0801f023233846ea40b7962600f402589e3024202cc5ad800717fe04ac14a8abf17a6193c15b8c5f125e007c7618c8e809702cc5ad804b01a2379a025c03d01662d6c00380fb17a6139431b8b13016e0adc55f864105e6030434484bf019a06640258a570bae0b647d840c196260bcc01e8bd301be2ffa05bc03d01662d6c00380fb17a613940708bff016e010406040e1897e))) (q (q (ReplayFast.packedGroup 6 0x5e75284d51c35004600980cd0099001e0038013019a363a003cd9701823aa2000c0050022007c014801b0ef235ec01680070cee00a43bc801b00ea005c7a38000805b004c7484029800e0be200dc0051022006a00ec8110009006e00d8005002328ac008401b800a319c0028851005200dc00d8059191a0f9c139843b18fe228432282fd023e155c498866f03661aec05c8b6c803700a400e8767191a04d447e856100350076139889f003a35ca00dc01b0e0611546bf80650b0100a645380c3003f28ac002401d84c6097c030401b832a001200bcd7b1c9e07d473f4015800a38a415c832705f1002e14682448013068440c809309b2094a002c003000a001c0048383005d00262c8800b001204ec16d80ea80130014005800702b603ac16c810f001207bc646804901be0e140284009800a02d4005866501d60b64087803b0206005409f82b700ba046c06f827b05e6190401e850500b60b1434882970d3e061c21a834d0686075c0ec8008802b0174020803c8017005c081800d016a18ec00e80eb001604ec1018f150f4600f2005c0eb002e003400580b50c76001400e820b059a0054025808f11f6006c06f8a8701023fea00dc15b000e317c15b801b03dd005600b801f01d600140878031002a080462f82b7125e16f408d80d3005239e200fc3f9002e003405a863b003a07fc13c800b000a001c4ce8038802f002c27c80050d1202d4003844d002e138401e84bf134605fc07584e50a8a04ec09e85030242136a00bc4630079002e09f80b50016007c00e863b09e202bc10382c1002d002e05a863b003a04fc2788005008a002c087802d000e00d475f400b8062007405a863b027e13c40ff82791a7200bc00580bf0079011612c8031003a02d431d813f09e2082c1668005000e011408780eb11b2026406f402d805a00c201cc10f007200c2022c031003a177469c81d1005e002c033823e807300bc02b802d840203aa002c01d005a00e400280b502aa04ec31d804501d500160028047029204742ce80c7133a007a002c0050c7600b401c801d00a601ec0684053808e0014018863b0bce00b401c817d00661eb439b805301e603a403c801080a700b401c801d04160b3417487f50c2e3184090803c800b001401840478062011c002c17700c600b400282df00720074070816504d202f403d4047806200b401c863b008e014c0be80d100661ca413480fe80a7055c023c031003a00b431d803902fa01b4163804701ae014c02a81fd04020b2c034814100fa1674403801e80ab2a2413c85e70c760f742f2801f005e34e4085816b00a9014e037803c808f00b401c801d00f500b60398077008e014c0168085003a044467d806902d618ec6404053805a042c023c05f00e500b60168063010a0524039801d02da055c54482790062179c1008ec1007900b616e8073010a00c42f38053005a038427880f2805b011c01882dd00e602142f38053042a021c2f0801d01c203cc008863b00da00b402e82f50b22299434e802f014205fc146854a810f01cc10a8047002203e42ce801f005a03dc1468c4c810b01cc023811d002226740524079831616444ce802e80e702d40aa815b008e007400880eb010a04fc039810f00f207140e38971003d01e603c8030810b03ac043817902aa18ec0ad84f11aa6063431d84f1040e0b0404a8016808f011c04280e901d600c463a805f01dd02160ab804782d20be4023815500be05ac139809a80ef05c402fc3f90149011e00e804701be044c31d808500f5011e023805f00ee054c042c4e5007901de273803c80bf09ec16b82f902d2007402e82bf19fe081420c870d02fe07a4320885b11dd011e17c8169003a011c02f816b04e6148202fc2d707f2007c03981290e52017a023c00d008e177c1fc881f057e07bc33185a0808f05ac023810f16ea00c2023c2d70a1a00c2022c0b701390076042815d02b2011400e803d02aa04ec075808701b9007602281590b8a001c4ce802f02c20cbc07181d1014e27f464681030bee002c04681e5003a0172022c5c70061009679c8150803b317c09d80df0306076c7138e411ad60c5c653401781b200f2001c01d0006007c05180c280071d7407d801d00ba011c05184650516000c1ae847d051a011400b8077020a341c60f8190802f10ec7894003803a028c00b8e7508aa000c0038024808f2e6c00e80ad01f6028c00b804708aa000c0124047815a12e4023809e804b0afc0d080251c6102b60518006813f007402e80a3002e0afc17c81691bda11247498ef7022e38ba03bcdf11d36046408b8d7f1dee38c2023c01701460074110828f008e005c3cd8adc808f005c02380a3003a119473a84810d9a12347b4803d016201dc31880bb10fa0a2404f4077802e1e6c0238465090203b44198492808f005c232867308fe11ec05680471d9e01dc2ad879b1d79011e05680e708fe19cc00b80470ada1e6c37d40ad803a028c23d8b1908fe19cc2b9847b09fe13dc14680070ef2068406a40a38706007431e8d1c810705bc28940219b2613546cb401d8042191c25e843f002e119407e80a3019216cc00e808304e611d455880ad074a1c02064c0a3097a005c3238465015a0cc40848ed48147028c056c0c91769028e25e80170c8e0e1c23280f501fa10fc17c8d25096602b43cd849f1e1a) (ReplayFast.packedGroup 5 0x17c0558093005e00e40f08f470032009c2af8ee71966025c33a85c500021184006802f0f162ddc034807d0e0e16740434039805201bc2fc802900a2024c02f89c90b050086000800b00520144037803500be006c0178021007200fc0a586bd000200a4028805f00de03dc04285f9029a0a34078809316da08f40dd8968807f0a24000403990fa02a2010c6971a4a23ea009c013019a03046c240139d42004c6c1401d8aae002c02f802900de006c017802d005617e42c1806b1295002e000801d00be018c030866f00a202140a5800a803b000c010805b00be018c030803f003a01fc00d802f00720104025804700aa129c0e380ad08ee3d1c729404180be018c030802f04c6167402684a700fa3a2a01cc0410b3a00e2010c05f00c6018401f807f003600bc006817f0086008400b8a390b3a28f200bc2dd002e2a8c5e882ed0ba633c420c404380be018c030803f003a006c006817f008601fc16e802f00b2129c495859d1251016616e82d700e201d4745404380be018c01f804314a618ec5c4841905da02ba021c63b04be0c340458728807f3174000401d80be018c030801b001a05fc027863b003a023c01f805900be018c03080430b6101665278091175217fc560401d803a017c0318061006e003c029c59d00a500fe55d89f70ba62952010c25f1a51007602f806300c2036c00d805f00c63bdc02280610cde00bc01080b3003a04147444021808a0274010803f00b23d1c0f08deb1b0e357c05381c700e902ce6bb80131d19022633980b2810701bc041407184be09a4504402f9e9200ba00ec08900e201a2004c01d001102ce00e8610816300740924091803a0242057c01d016502b600e8dd2800b04cc00240ab897a0012054c01d186d025e04b800481130224002400f801e0012053c01d0551029600e8d1681470074507409f803a220a04ec01d0c99026e00e9064813300746614095803a1c0a049c01d181d023e00e8a58810f007452d4085803a40da040c01d084501f600e88a680f300743404077803a214203ac01d113d01ce00e8c2e80df00743e44069803a122a033c01d0ced0196072800480c7195c00240618d0a001202fc6450009017600e8b4e80b700740314057803a0be202ac01d16b1014e00e8b4c80a300740d0404d803a2522025c01d129d012600e8b5c808f00745454045803a09ca020c01d142900ee00e89208073007450c4037803a2d4a01ac655000900ce00e83aa80630a34000402f803a1b0a016c4c3000900a622f8004804302ac054804e803f00cc30583e48037032c00240178d06311a008c0c7018625f2003c0070022005c06080211a8d)) (q (ReplayFast.packedGroup 4 0x2c64d8d390f3e0d845d2400b8006013c31d800d001601ea007c003001a006c0098189002a01a40078003002e0b5c65787290e4e04a4759801f179d005e001859d15f1005625381890079004e00d800100ae0084009802702ce07a40189031028604b2009d0150136096400980150052026200ac01b0042015c00080170052005200bcd51006207e471040158006003400d808103120fe455d80a1043e002c6c040138006006c02d8029006e129c00a8085014a026c0198021002e00b42d7810100ce00ac0248013007e00146358e96802f38d40f48f6902290056001805b005200dc253801b00ae0084013877903d200b48188e34800300bc01480010072031c2ce83830161000601c801b0002167431d80a7002a027c52584a700790056001800d0ba60b74560801917110006001800d008a006c01c80a3009e06242ce8a39002e3d240008014807b1d6c01e4039805e003c06340358006287452f8a3b00da28ba017c01b00ae0084022802703d200c48188e2103ee38aa013c03116ed008636080208017002c49d4021815a011a00ec0310e0100660c48ab680031dc4000400b92022fea003c007001614fc0624007803a002c01480510032140401e8147010600b477b8e9f1e02001a00cc01b00020084005802900de014400e80350942) (q (ReplayFast.packedGroup 3 0x36c411e8313013a24ac01d891f0b3a0b5c1838ba90bce24a417a8034800f0014001801b00ae000403b80268007000c00d8d03014a026c02281e71e8e078469180070112008c01289fc800b002c0028001020e0e0c0084005808a006c0e8800507f2405403980290011002e000801b003a059c3478f490016003464a809d1762184a006c001020e00741c187788017000400d8076800300040638012800300a4001800b00b60034253801b00ae004c000800f003616742c8807d1a7201e2007c02d00ca19bc018808d16d5003600980010b22017469c80528017006c00780a1012a000c0008013009e18ec00682690b22) (ReplayFast.packedGroup 0 0x801b000a340c093807700ae000c00381670ef2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29579 : (runProg 6 (evenMask 217) (s29579,get4 s29579 0) p29579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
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
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29579 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4116,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1032,(R Z5224 u93 93),Z1032,Z1032⟩,⟨Z1966,(R Z5844 u120 120),Z1966,Z1966⟩,⟨Z2882,Z7311,Z2882,Z2882⟩⟩,⟨⟨Z261,Z4463,Z261,Z261⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5435 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2183 u122 122),Z6232,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7692 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨Z1606,(R (R Z5559 u93 93) u109 109),Z1606,Z1606⟩,⟨(R u126 Z2394 126),(R Z6536 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩,⟨⟨Z770,(R (R Z4895 u76 76) u120 120),Z770,Z770⟩,⟨(R u99 Z1797 99),Z5688,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2659 99),(R Z6844 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5251,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5886,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),Z7402,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4535,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z5466,Z1373,Z1373⟩,⟨Z2242,Z6300,Z2242,Z2242⟩,⟨Z3335,Z7771,Z3335,Z3335⟩⟩,⟨⟨Z609,(R Z4771 u76 76),Z609,Z609⟩,⟨(R Z1654 u94 94),Z5588,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2475 u64 64),Z6664,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3610⟩,⟨⟨(R Z807 u76 76),(R (R Z4971 u93 93) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1845 99),(R (R Z5729 u109 109) u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6921,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4359 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1126 u94 94),(R Z5285 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,Z6008,Z2052,Z2052⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7500,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4623 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1449,(R Z5499 u117 117),Z1449,Z1449⟩,⟨(R u107 Z2274 107),Z6368,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3386⟩,⟨⟨(R Z677 u10 10),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1712,(R Z5625 u109 109),Z1712,Z1712⟩,⟨Z2499,(R Z6769 u28 28),Z2499,Z2499⟩,Z3675⟩,⟨⟨(R u65 Z854 65),Z5005,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,(R (R Z5765 u109 109) u120 120),Z1888,Z1888⟩,⟨(R Z2744 u61 61),(R Z6982 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4409 u93 93) u120 120),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u20 Z1194 20),(R Z5308 u117 117),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R u62 Z3191 62),(R Z7589 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4660 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1520 62),(R (R Z5524 u93 93) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,Z6460,Z2348,Z2348⟩,Z3455⟩,⟨⟨(R u7 Z720 7),(R Z4852 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R (R Z5647 u117 117) u120 120),Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z6805,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5040,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1937,(R Z5818 u109 109),Z1937,Z1937⟩,⟨(R (R Z2821 u117 117) u120 120),Z7206,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4199 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1047,(R (R Z5232 u93 93) u120 120),Z1047,Z1047⟩,⟨Z1974,(R Z5850 u120 120),Z1974,Z1974⟩,⟨(R Z2902 u64 64),(R Z7333 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z270,Z4485,Z270,Z270⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5439 u117 117),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6245,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3306 126),Z7700,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4713 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5566 u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),(R Z6560 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩,⟨⟨Z777,(R (R Z4901 u76 76) u120 120),Z777,Z777⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5693,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u52 Z2669 52),Z6857,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3835⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4248,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1101,(R Z5260 u109 109),Z1101,Z1101⟩,⟨(R u71 Z2019 71),Z5918,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z7434 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4544 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨Z2256,(R Z6312 u28 28),Z2256,Z2256⟩,⟨Z3352,Z7809,Z3352,Z3352⟩⟩,⟨⟨Z623,(R Z4778 u76 76),Z623,Z623⟩,⟨Z1659,Z5593,Z1659,Z1659⟩,⟨Z2481,Z6692,Z2481,Z2481⟩,Z3615⟩,⟨⟨Z811,Z4979,Z811,Z811⟩,⟨(R u99 Z1851 99),Z5738,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6929,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4369 u93 93),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5290 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6028,Z2058,Z2058⟩,⟨(R u121 Z3048 121),Z7513,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4631 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1459,(R Z5504 u117 117),Z1459,Z1459⟩,⟨Z2282,Z6400,Z2282,Z2282⟩,Z3424⟩,⟨⟨(R u74 Z683 74),(R Z4832 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1726,(R (R Z5629 u109 109) u120 120),Z1726,Z1726⟩,⟨Z2503,Z6779,Z2503,Z2503⟩,Z3691⟩,⟨⟨(R u90 Z895 90),(R Z5013 u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1897,(R Z5770 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2777 62),(R Z6995 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4416 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1200 20),(R Z5420 u93 93),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2119 121),Z6172,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z7594 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4668,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1557 63),(R Z5530 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2358 62),Z6484,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3470⟩,⟨⟨(R u71 Z733 71),(R (R Z4865 u76 76) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5660 u120 120),Z1755,Z1755⟩,⟨Z2596,Z6814,Z2596,Z2596⟩,Z3741⟩,⟨⟨(R u20 Z971 20),(R (R Z5051 u117 117) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1950,(R Z5823 u109 109),Z1950,Z1950⟩,⟨Z2828,Z7239,Z2828,Z2828⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4212,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5239 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5858 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2937 57),(R Z7356 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z294,(R Z4500 u117 117),Z294,Z294⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6260,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3321,(R Z7736 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),(R Z4724 u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1638,(R (R Z5573 u93 93) u117 117),Z1638,Z1638⟩,⟨(R u107 Z2434 107),Z6584,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3589⟩,⟨⟨Z783,Z4953,Z783,Z783⟩,⟨Z1831,(R Z5699 u120 120),Z1831,Z1831⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6862,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4319,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,(R Z5265 u120 120),Z1106,Z1106⟩,⟨Z2030,Z5968,Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z7448 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4568,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R (R Z5484 u109 109) u117 117),Z1390,Z1390⟩,⟨Z2260,Z6332,Z2260,Z2260⟩,Z3372⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4800 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5601,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2487,Z6718,Z2487,Z2487⟩,Z3619⟩,⟨⟨(R u1 Z830 1),(R Z4988 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1859,(R Z5744 u120 120),Z1859,Z1859⟩,⟨Z2726,Z6960,Z2726,Z2726⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6044,Z2071,Z2071⟩,⟨Z3071,(R Z7527 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4639 u109 109) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u61 61),(R Z5511 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2304,Z6416,Z2304,Z2304⟩,Z3430⟩,⟨⟨(R Z702 u94 94),(R Z4836 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1735,(R Z5634 u117 117),Z1735,Z1735⟩,⟨Z2507,Z6784,Z2507,Z2507⟩,Z3708⟩,⟨⟨(R u90 Z908 90),(R Z5029 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5776 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2786 62),Z7026,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5425 u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2157,Z6188,Z2157,Z2157⟩,⟨(R u126 Z3202 126),Z7634,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4683 u120 120),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1565,(R (R Z5538 u93 93) u117 117),Z1565,Z1565⟩,⟨(R u62 Z2365 62),Z6497,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨(R (R Z2610 u116 116) u122 122),Z6821,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3762⟩,⟨⟨(R u52 (R u20 Z977 20) 52),Z5209,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1954,(R (R Z5829 u109 109) u120 120),Z1954,Z1954⟩,⟨Z2837,(R Z7252 u28 28),Z2837,Z2837⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R Z5244 u120 120),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5866 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7364,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R Z4523 u109 109),Z298,Z298⟩,⟨(R Z1364 u28 28),Z5452,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6280,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3325,(R Z7754 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z555,(R (R Z4747 u76 76) u117 117),Z555,Z555⟩,⟨Z1650,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1650,Z1650⟩,⟨Z2459,Z6608,Z2459,Z2459⟩,Z3595⟩,⟨⟨Z800,(R Z4962 u117 117),Z800,Z800⟩,⟨(R u52 Z1835 52),(R Z5705 u120 120),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2677 52),Z6908,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4340 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5271,Z1118,Z1118⟩,⟨Z2041,Z5984,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7490,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4579 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),(R Z5490 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2269 107),Z6352,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3380⟩,⟨⟨Z656,(R Z4811 u76 76),Z656,Z656⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5611,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2493,(R Z6754 u28 28),Z2493,Z2493⟩,Z3661⟩,⟨⟨(R u65 Z847 65),Z4996,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1874,(R Z5750 u120 120),Z1874,Z1874⟩,⟨Z2738,Z6973,Z2738,Z2738⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4404 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨(R Z2079 u120 120),Z6057,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7579,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4652,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1509 62),(R Z5516 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2316 u61 61),Z6440,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3446⟩,⟨⟨(R u7 Z713 7),(R Z4844 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R Z5640 u120 120),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6795,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩,⟨⟨(R u20 Z922 20),(R Z5034 u109 109),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1927,(R (R Z5783 u117 117) u120 120),Z1927,Z1927⟩,⟨(R u62 Z2792 62),Z7191,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4040 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4451,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5429 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u74 Z2171 74),Z6212,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u63 Z3229 63),(R Z7648 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4695 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5545 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2388 126),Z6520,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R Z4887 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,(R Z5682 u109 109),Z1764,Z1764⟩,⟨(R u52 Z2620 52),Z6838,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3806⟩,⟨⟨(R u52 (R u20 Z986 20) 52),(R Z5218 u117 117),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1961,(R (R Z5835 u109 109) u120 120),Z1961,Z1961⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7297 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4195,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z5227 u93 93) u109 109),Z1038,Z1038⟩,⟨Z1971,Z5845,Z1971,Z1971⟩,⟨(R u52 Z2884 52),Z7320,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z267,Z4464,Z267,Z267⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2216 107),Z6236,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7696 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z496,Z4704,Z496,Z496⟩,⟨Z1608,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1608,Z1608⟩,⟨Z2401,(R Z6548 u28 28),Z2401,Z2401⟩,Z3531⟩,⟨⟨Z771,(R Z4896 u76 76),Z771,Z771⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5689 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R Z2661 u116 116),Z6848,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4243 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1097,Z5253,Z1097,Z1097⟩,⟨(R u71 Z2013 71),Z5898,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z7412,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4536,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨Z2253,Z6304,Z2253,Z2253⟩,⟨Z3337,Z7772,Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4772 u76 76),Z618,Z618⟩,⟨(R Z1655 u94 94),(R Z5590 u109 109),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2477 u64 64),Z6672,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3611⟩,⟨⟨Z808,(R Z4972 u93 93),Z808,Z808⟩,⟨(R u99 Z1846 99),(R Z5730 u109 109),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z6922 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R Z5287 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2054,Z6012,Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z7503,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4624 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1450,(R Z5500 u120 120),Z1450,Z1450⟩,⟨(R u107 Z2276 107),Z6380,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3388⟩,⟨⟨(R u74 Z679 74),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1717,(R Z5626 u109 109),Z1717,Z1717⟩,⟨Z2500,Z6770,Z2500,Z2500⟩,Z3679⟩,⟨⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z5766 u109 109),Z1893,Z1893⟩,⟨(R Z2745 u61 61),Z6983,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4411 u93 93) u120 120),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u20 Z1195 20),(R Z5310 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2089 57),Z6084,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 Z3192 62),(R Z7591 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4663 u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1553,(R Z5525 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6472,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z4857 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,(R Z5648 u117 117),Z1752,Z1752⟩,⟨Z2560,Z6807,Z2560,Z2560⟩,Z3737⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5045,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1947,(R (R Z5819 u109 109) u117 117),Z1947,Z1947⟩,⟨Z2825,Z7216,Z2825,Z2825⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4203,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1049,(R Z5233 u93 93),Z1049,Z1049⟩,⟨Z1975,(R Z5854 u120 120),Z1975,Z1975⟩,⟨(R u57 Z2933 57),Z7338,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z287,Z4492,Z287,Z287⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5440 u120 120),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u107 Z2221 107),Z6248,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩,⟨⟨(R Z518 u43 43),(R Z4715 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5568 u93 93) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2417 63),(R Z6568 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3572⟩,⟨⟨Z779,Z4924,Z779,Z779⟩,⟨Z1818,(R Z5694 u117 117),Z1818,Z1818⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6858,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3854⟩⟩,⟨⟨⟨Z35,(R Z4313 u93 93),Z35,Z35⟩,⟨Z1102,Z5262,Z1102,Z1102⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5942,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2959 121),Z7435,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4548,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z5481 u109 109),Z1379,Z1379⟩,⟨Z2257,Z6316,Z2257,Z2257⟩,⟨Z3353,Z7841,Z3353,Z3353⟩⟩,⟨⟨Z625,(R (R Z4781 u76 76) u120 120),Z625,Z625⟩,⟨(R u1 Z1666 1),(R Z5595 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6700,Z2482,Z2482⟩,Z3616⟩,⟨⟨(R u1 Z817 1),(R Z4983 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1853 99),(R Z5740 u120 120),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6931,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4371 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5292,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,Z6036,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7518,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4632 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R Z5506 u120 120),Z1461,Z1461⟩,⟨Z2285,Z6404,Z2285,Z2285⟩,Z3425⟩,⟨⟨(R u74 Z689 74),(R Z4833 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1729,(R Z5630 u109 109),Z1729,Z1729⟩,⟨Z2504,Z6780,Z2504,Z2504⟩,Z3692⟩,⟨⟨Z897,Z5014,Z897,Z897⟩,⟨(R Z1919 u109 109),(R Z5771 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2780 62),Z7003,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z194,Z4423,Z194,Z194⟩,⟨Z1202,(R Z5421 u93 93),Z1202,Z1202⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6176,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),(R Z7596 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4675,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1558,(R (R Z5534 u93 93) u109 109),Z1558,Z1558⟩,⟨(R u62 Z2360 62),Z6492,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨(R u71 Z736 71),(R Z4866 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨Z2605,Z6817,Z2605,Z2605⟩,Z3754⟩,⟨⟨(R u20 Z973 20),(R Z5052 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1951,(R (R Z5825 u109 109) u120 120),Z1951,Z1951⟩,⟨(R u63 Z2830 63),Z7244,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5240,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R Z5860 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z7357 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R Z4504 u120 120),Z295,Z295⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨(R u107 Z2225 107),Z6264,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3322,(R Z7737 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4739 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1640,(R Z5575 u93 93),Z1640,Z1640⟩,⟨(R (R Z2451 u109 109) u127 127),Z6588,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3591⟩,⟨⟨Z788,Z4954,Z788,Z788⟩,⟨(R u52 Z1832 52),Z5700,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2674 52),Z6869,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨Z2031,Z5972,Z2031,Z2031⟩,⟨(R u121 Z2963 121),(R Z7449 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4571,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1391,(R (R Z5485 u109 109) u120 120),Z1391,Z1391⟩,⟨Z2261,Z6336,Z2261,Z2261⟩,Z3373⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4801 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6719,Z2488,Z2488⟩,Z3620⟩,⟨⟨(R u65 Z840 65),Z4989,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1870 u116 116),Z5745,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2729,(R Z6961 u28 28),Z2729,Z2729⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R (R Z4391 u93 93) u109 109),Z141,Z141⟩,⟨(R u7 Z1146 7),(R Z5299 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z6048,Z2074,Z2074⟩,⟨(R (R Z3094 u28 28) u64 64),Z7535,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4640 u109 109) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1471 u61 61),(R (R Z5513 u93 93) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2306,Z6428,Z2306,Z2306⟩,Z3441⟩,⟨⟨Z705,(R Z4839 u76 76),Z705,Z705⟩,⟨Z1739,(R Z5635 u120 120),Z1739,Z1739⟩,⟨(R u57 Z2512 57),Z6788,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩,⟨⟨(R u90 Z910 90),(R Z5030 u109 109),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u62 Z2787 62),Z7174,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5426 u93 93),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2159 u10 10),Z6192,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u126 Z3207 126),Z7639,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4684 u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u63 Z1566 63),(R Z5540 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2367 62),Z6500,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩,⟨⟨(R u71 Z745 71),(R Z4884 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,(R Z5669 u120 120),Z1761,Z1761⟩,⟨(R Z2611 u122 122),(R Z6829 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3763⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5210,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1955,(R Z5830 u109 109),Z1955,Z1955⟩,⟨(R u63 Z2839 63),(R Z7253 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4227,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1080,Z5245,Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5869 u117 117) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7372,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4524 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1366 u28 28),(R Z5456 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6284,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3326,(R Z7759 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z564,(R (R Z4748 u76 76) u120 120),Z564,Z564⟩,⟨Z1651,(R (R Z5582 u93 93) u117 117),Z1651,Z1651⟩,⟨Z2461,Z6628,Z2461,Z2461⟩,Z3596⟩,⟨⟨Z804,Z4964,Z804,Z804⟩,⟨Z1836,(R Z5714 u120 120),Z1836,Z1836⟩,⟨(R u52 Z2678 52),Z6911,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4343,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1121,(R Z5273 u117 117),Z1121,Z1121⟩,⟨Z2042,Z5988,Z2042,Z2042⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4580 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z5491 u120 120),Z1427,Z1427⟩,⟨(R u107 Z2270 107),Z6356,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3382⟩,⟨⟨(R Z673 u10 10),(R (R Z4813 u76 76) u93 93),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5613 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2495,Z6755,Z2495,Z2495⟩,Z3663⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R Z5761 u109 109),Z1876,Z1876⟩,⟨(R Z2740 u61 61),Z6976,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R Z4405 u93 93) u117 117),Z163,Z163⟩,⟨(R u20 Z1187 20),(R Z5304 u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2080 u120 120),Z6060,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3120 u122 122),Z7584,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z4655,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1510 62),(R (R Z5517 u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2318 u61 61),Z6448,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3451⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u76 76) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1744,Z5641,Z1744,Z1744⟩,⟨(R u121 Z2542 121),(R Z6796 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩,⟨⟨(R u20 Z926 20),Z5037,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,(R Z5784 u117 117),Z1928,Z1928⟩,⟨(R u126 Z2815 126),(R Z7192 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5431,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2175 74),Z6216,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u63 Z3230 63),(R Z7651 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4696 u117 117),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5547 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6524,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R Z4889 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5683 u109 109) u117 117),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u99 Z2651 99),(R Z6839 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3808⟩,⟨⟨(R u52 (R u20 Z989 20) 52),(R Z5219 u120 120),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1962,(R Z5839 u117 117),Z1962,Z1962⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7298,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4196,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R Z5228 u93 93),Z1044,Z1044⟩,⟨Z1972,(R (R Z5847 u117 117) u120 120),Z1972,Z1972⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z268,Z4472,Z268,Z268⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6240,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3302 126),Z7697,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z499,(R (R Z4711 u117 117) u120 120),Z499,Z499⟩,⟨Z1614,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1614,Z1614⟩,⟨(R u63 Z2404 63),(R Z6552 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3533⟩,⟨⟨Z774,(R (R (R Z4898 u76 76) u117 117) u120 120),Z774,Z774⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5690 u120 120),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u52 Z2667 52),Z6851,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4244 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1098,(R Z5254 u117 117),Z1098,Z1098⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5906,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2956 121),(R Z7413 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R Z5469 u117 117),Z1375,Z1375⟩,⟨Z2254,Z6305,Z2254,Z2254⟩,⟨Z3341,Z7803,Z3341,Z3341⟩⟩,⟨⟨Z620,(R Z4774 u76 76),Z620,Z620⟩,⟨(R Z1656 u94 94),Z5591,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2478 u64 64),Z6680,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3613⟩,⟨⟨(R Z809 u76 76),(R (R Z4975 u93 93) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 Z1848 99),Z5733,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u52 Z2683 52),Z6923,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4363,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1128 u94 94),(R (R Z5288 u109 109) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2055,Z6016,Z2055,Z2055⟩,⟨(R u121 Z3046 121),Z7508,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4627 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1455,Z5501,Z1455,Z1455⟩,⟨Z2279,Z6384,Z2279,Z2279⟩,Z3390⟩,⟨⟨Z680,(R (R Z4824 u76 76) u93 93),Z680,Z680⟩,⟨Z1723,(R Z5627 u109 109),Z1723,Z1723⟩,⟨Z2501,Z6771,Z2501,Z2501⟩,Z3689⟩,⟨⟨Z864,(R Z5009 u120 120),Z864,Z864⟩,⟨Z1894,Z5768,Z1894,Z1894⟩,⟨Z2772,Z6988,Z2772,Z2772⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4412 u93 93) u120 120),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1197,(R Z5418 u93 93),Z1197,Z1197⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6092,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 Z3193 62),(R Z7592 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4664 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,(R Z5526 u93 93),Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z6476,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z4861 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z5650 u120 120),Z1753,Z1753⟩,⟨(R u52 Z2576 52),(R Z6808 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3738⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5048 u120 120),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1948,(R (R Z5820 u109 109) u120 120),Z1948,Z1948⟩,⟨Z2826,(R Z7217 u28 28),Z2826,Z2826⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4204,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5235,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1976,Z5855,Z1976,Z1976⟩,⟨(R u57 Z2935 57),Z7342,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z288,Z4495,Z288,Z288⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5441,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u107 Z2222 107),Z6252,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,Z7723,Z3319,Z3319⟩⟩,⟨⟨(R Z519 u43 43),(R Z4716 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5569 u93 93) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),Z6572,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨Z780,(R Z4929 u109 109),Z780,Z780⟩,⟨Z1829,(R Z5695 u120 120),Z1829,Z1829⟩,⟨(R u52 Z2671 52),Z6859,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,Z5263,Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5956,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2960 121),Z7440,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4560 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z5482 u109 109),Z1384,Z1384⟩,⟨Z2258,Z6320,Z2258,Z2258⟩,Z3355⟩,⟨⟨(R Z646 u93 93),(R Z4782 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1677 1),Z5596,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2485,Z6708,Z2485,Z2485⟩,Z3617⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1855,Z5741,Z1855,Z1855⟩,⟨Z2722,Z6950,Z2722,Z2722⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5294 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z6040,Z2067,Z2067⟩,⟨(R u121 Z3059 121),Z7521,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4635 u109 109) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1464,(R Z5509 u93 93),Z1464,Z1464⟩,⟨(R Z2294 u76 76),Z6408,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3427⟩,⟨⟨(R u74 Z691 74),(R (R Z4834 u76 76) u117 117),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1730,Z5632,Z1730,Z1730⟩,⟨Z2505,Z6782,Z2505,Z2505⟩,Z3696⟩,⟨⟨(R u90 Z899 90),(R Z5018 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1920 u117 117),Z5772,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z7005,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1206,(R (R Z5423 u93 93) u109 109),Z1206,Z1206⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6180,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3198 126),Z7601,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4679 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 Z1560 63),(R Z5535 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2362 62),(R Z6493 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨(R u71 Z739 71),(R (R Z4876 u76 76) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z5665,Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u122 122),Z6818,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3756⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z5054 u120 120),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1952,(R Z5826 u109 109),Z1952,Z1952⟩,⟨(R u63 Z2833 63),(R Z7248 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4221 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R (R Z5863 u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7358 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4508,Z296,Z296⟩,⟨(R Z1362 u28 28),(R Z5450 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6272,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3323,(R Z7740 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z551,(R Z4744 u76 76),Z551,Z551⟩,⟨Z1642,(R (R Z5578 u93 93) u120 120),Z1642,Z1642⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,Z3593⟩,⟨⟨Z798,Z4955,Z798,Z798⟩,⟨Z1833,(R (R Z5702 u117 117) u120 120),Z1833,Z1833⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6874,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5269 u109 109),Z1114,Z1114⟩,⟨Z2032,Z5976,Z2032,Z2032⟩,⟨(R (R u121 Z2964 121) u122 122),Z7457,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z334,(R Z4575 u117 117),Z334,Z334⟩,⟨Z1393,(R Z5486 u109 109),Z1393,Z1393⟩,⟨Z2262,Z6340,Z2262,Z2262⟩,Z3375⟩,⟨⟨Z652,(R (R Z4805 u76 76) u109 109),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5609 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6720,Z2489,Z2489⟩,Z3633⟩,⟨⟨(R u65 Z843 65),Z4991,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R Z5747 u117 117) u120 120),Z1871,Z1871⟩,⟨Z2731,Z6965,Z2731,Z2731⟩,Z3886⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4392 u93 93) u109 109),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1148 7),(R Z5300 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),Z6052,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3116,(R Z7568 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z366 71),(R Z4643 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u61 61),(R Z5514 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u7 Z707 7),(R Z4842 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,Z5636,Z1740,Z1740⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨(R Z913 u84 84),(R Z5031 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R Z5780 u120 120),Z1925,Z1925⟩,⟨(R u62 Z2789 62),(R Z7178 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4443,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5427 u93 93) u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2161 u10 10),(R Z6196 u28 28),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7643 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4687,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1574,(R (R Z5543 u93 93) u109 109),Z1574,Z1574⟩,⟨(R u62 Z2368 62),Z6512,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨(R u71 Z746 71),(R (R Z4885 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,Z5670,Z1762,Z1762⟩,⟨(R (R Z2612 u116 116) u122 122),Z6830,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3801⟩,⟨⟨(R u20 Z982 20),(R Z5214 u109 109),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1956,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1956,Z1956⟩,⟨(R u63 Z2842 63),Z7261,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z5874,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7398,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4528,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6292,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3328,(R Z7760 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z599,(R Z4749 u76 76),Z599,Z599⟩,⟨Z1652,(R (R Z5584 u93 93) u120 120),Z1652,Z1652⟩,⟨Z2463,Z6656,Z2463,Z2463⟩,Z3608⟩,⟨⟨(R Z805 u76 76),(R Z4966 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u52 Z1837 52),Z5715,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6918,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4344,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R Z5274 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5992 u28 28),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7492,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4583,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1433 90),Z5492,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2271 107),Z6360,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3384⟩,⟨⟨(R Z675 u10 10),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5614 u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2497,Z6765,Z2497,Z2497⟩,Z3666⟩,⟨⟨(R u65 Z851 65),(R Z4999 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,(R Z5762 u109 109),Z1879,Z1879⟩,⟨(R Z2741 u61 61),Z6978,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z180,(R (R Z4407 u93 93) u117 117),Z180,Z180⟩,⟨Z1191,Z5305,Z1191,Z1191⟩,⟨(R Z2081 u120 120),(R Z6064 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7587,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z4656,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1515 62),(R (R Z5518 u93 93) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2319 u61 61),Z6452,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3452⟩,⟨⟨(R u7 Z716 7),(R (R Z4846 u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5644 u120 120),Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6797,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩,⟨⟨Z943,(R Z5038 u117 117),Z943,Z943⟩,⟨Z1930,(R Z5786 u120 120),Z1930,Z1930⟩,⟨(R u126 Z2816 126),Z7193,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4456 u117 117),Z247,Z247⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5432,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u74 Z2177 74),Z6220,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u63 Z3231 63),Z7659,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4699 u120 120),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5548 u93 93) u120 120),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2391 126),Z6532,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3524⟩,⟨⟨Z754,(R (R Z4891 u76 76) u120 120),Z754,Z754⟩,⟨(R u99 Z1794 99),(R (R Z5684 u109 109) u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),(R Z6840 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3809⟩,⟨⟨Z1023,(R Z5222 u93 93),Z1023,Z1023⟩,⟨Z1963,(R Z5840 u120 120),Z1963,Z1963⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7308,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4197 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1046,(R (R Z5231 u93 93) u117 117),Z1046,Z1046⟩,⟨Z1973,(R Z5848 u117 117),Z1973,Z1973⟩,⟨(R u52 Z2897 52),Z7332,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z269,(R Z4484 u109 109),Z269,Z269⟩,⟨(R u90 Z1316 90),Z5438,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u107 Z2219 107),Z6244,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3303 126),Z7699,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z514,(R (R Z4712 u117 117) u120 120),Z514,Z514⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5564 u93 93) u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z6556 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3534⟩,⟨⟨Z776,(R (R Z4899 u76 76) u117 117),Z776,Z776⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5691,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u52 Z2668 52),Z6852,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1100,(R Z5255 u120 120),Z1100,Z1100⟩,⟨(R u71 Z2018 71),Z5910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7422,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R Z5470 u120 120),Z1376,Z1376⟩,⟨Z2255,Z6308,Z2255,Z2255⟩,⟨Z3351,Z7808,Z3351,Z3351⟩⟩,⟨⟨Z621,(R Z4777 u76 76),Z621,Z621⟩,⟨(R Z1658 u94 94),Z5592,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2480 u64 64),Z6688,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3614⟩,⟨⟨(R Z810 u76 76),(R Z4977 u93 93),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 Z1849 99),Z5736,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6926,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4364,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1132 7),(R (R Z5289 u109 109) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,Z6020,Z2056,Z2056⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7512 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4628 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1458,(R (R Z5503 u117 117) u120 120),Z1458,Z1458⟩,⟨Z2280,Z6392,Z2280,Z2280⟩,Z3422⟩,⟨⟨Z682,(R Z4826 u76 76),Z682,Z682⟩,⟨Z1724,(R (R Z5628 u109 109) u117 117),Z1724,Z1724⟩,⟨Z2502,Z6774,Z2502,Z2502⟩,Z3690⟩,⟨⟨(R u20 Z877 20),Z5010,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1895,Z5769,Z1895,Z1895⟩,⟨(R u62 Z2774 62),(R Z6992 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4415 u93 93),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1199 20),(R Z5419 u93 93),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4667,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1555,(R (R Z5529 u93 93) u120 120),Z1555,Z1555⟩,⟨(R u62 Z2356 62),Z6480,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z4863 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z5656,Z1754,Z1754⟩,⟨Z2593,Z6809,Z2593,Z2593⟩,Z3739⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5049,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1949,(R Z5821 u109 109),Z1949,Z1949⟩,⟨(R u63 Z2827 63),(R Z7228 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4208,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5237,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1977,(R (R Z5857 u117 117) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2936 57),(R Z7343 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,Z4496,Z293,Z293⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5447,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6256 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3320,(R Z7735 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u107 Z535 107),(R Z4723 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1637,(R Z5570 u93 93),Z1637,Z1637⟩,⟨(R u107 Z2432 107),Z6580,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3575⟩,⟨⟨Z782,Z4935,Z782,Z782⟩,⟨(R u52 Z1830 52),Z5696,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2672 52),Z6860,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4316 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5264 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5964,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z7444 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4564,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1389,(R Z5483 u109 109),Z1389,Z1389⟩,⟨Z2259,Z6328,Z2259,Z2259⟩,Z3359⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4799 u76 76) u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),(R Z5600 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2486,Z6717,Z2486,Z2486⟩,Z3618⟩,⟨⟨(R u1 Z828 1),(R Z4987 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1857,(R Z5743 u117 117),Z1857,Z1857⟩,⟨Z2725,Z6955,Z2725,Z2725⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5295 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,Z6041,Z2069,Z2069⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7522 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4636 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u61 61),(R Z5510 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2297,(R Z6412 u28 28),Z2297,Z2297⟩,Z3428⟩,⟨⟨(R u74 Z696 74),(R (R Z4835 u76 76) u120 120),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1734,Z5633,Z1734,Z1734⟩,⟨Z2506,(R Z6783 u28 28),Z2506,Z2506⟩,Z3707⟩,⟨⟨(R u90 Z907 90),Z5019,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5775 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2783 62),Z7024,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4432,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z5424 u93 93),Z1222,Z1222⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z7633 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4680 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,(R Z5537 u93 93),Z1564,Z1564⟩,⟨(R u62 Z2364 62),(R Z6496 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3475⟩,⟨⟨(R u71 Z740 71),(R (R Z4877 u76 76) u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z5666,Z1759,Z1759⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6819 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3759⟩,⟨⟨(R u20 Z976 20),(R Z5208 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1953,(R (R Z5828 u109 109) u117 117),Z1953,Z1953⟩,⟨(R u63 Z2836 63),(R Z7251 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4223 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,(R Z5243 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5864 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7359 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,Z4516,Z297,Z297⟩,⟨(R Z1363 u28 28),(R Z5451 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6276,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3324,(R Z7743 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨Z1649,(R Z5579 u93 93),Z1649,Z1649⟩,⟨Z2458,Z6600,Z2458,Z2458⟩,Z3594⟩,⟨⟨Z799,(R Z4958 u109 109),Z799,Z799⟩,⟨(R u52 Z1834 52),(R Z5703 u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R u20 Z2676 20) 52),Z6875,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4339 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1115,Z5270,Z1115,Z1115⟩,⟨Z2038,Z5980,Z2038,Z2038⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7489,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4576 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1421 90),Z5488,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2267 u43 43),Z6348,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3376⟩,⟨⟨Z654,(R (R Z4809 u76 76) u117 117),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5610,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,Z6753,Z2491,Z2491⟩,Z3641⟩,⟨⟨(R u65 Z845 65),Z4995,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1873,(R Z5748 u117 117),Z1873,Z1873⟩,⟨Z2735,(R Z6972 u28 28),Z2735,Z2735⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z4403 u93 93),Z159,Z159⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,Z6056,Z2078,Z2078⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7578 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4644 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1504 62),(R Z5515 u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2313,Z6436,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u7 Z710 7),(R Z4843 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,Z5638,Z1741,Z1741⟩,⟨(R u121 Z2535 121),Z6794,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨(R u20 Z919 20),(R (R Z5033 u109 109) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1926,Z5781,Z1926,Z1926⟩,⟨(R u62 Z2790 62),Z7179,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4447,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5428 u93 93) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2162 u10 10),Z6200,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3228 63),(R Z7646 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4688,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1585,(R Z5544 u93 93),Z1585,Z1585⟩,⟨(R u126 Z2386 126),Z6516,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R Z4886 u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R Z5681 u109 109),Z1763,Z1763⟩,⟨Z2613,Z6835,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u52 (R u20 Z983 20) 52),Z5215,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1957,(R (R Z5833 u109 109) u117 117),Z1957,Z1957⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z7296,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4235,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,Z5248,Z1086,Z1086⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5878,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7400,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4532,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1372,(R Z5465 u109 109),Z1372,Z1372⟩,⟨(R u107 Z2238 107),Z6296,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3333,(R Z7765 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4769 u76 76),Z606,Z606⟩,⟨(R Z1653 u94 94),Z5587,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2472,Z6660,Z2472,Z2472⟩,Z3609⟩,⟨⟨(R Z806 u76 76),(R Z4968 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u52 Z1838 52),(R Z5725 u109 109),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2680 52),Z6920,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4356 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1124 u94 94),Z5275,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,Z5996,Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7497,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4584,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5497,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2273 107),(R Z6364 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3385⟩,⟨⟨Z676,(R (R Z4820 u76 76) u93 93),Z676,Z676⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,Z6767,Z2498,Z2498⟩,Z3671⟩,⟨⟨(R u65 Z853 65),(R Z5004 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,(R (R Z5764 u109 109) u117 117),Z1885,Z1885⟩,⟨(R Z2743 u61 61),Z6979,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4408 u93 93) u117 117),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u20 Z1193 20),(R (R Z5307 u117 117) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2082 u120 120),Z6068,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7588 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z387,(R Z4659 u117 117),Z387,Z387⟩,⟨(R u62 Z1516 62),(R Z5519 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2320 u61 61),(R Z6456 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3454⟩,⟨⟨(R u7 Z719 7),(R Z4847 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,Z5645,Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z6802,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩,⟨⟨Z958,(R Z5039 u120 120),Z958,Z958⟩,⟨Z1931,(R Z5817 u109 109),Z1931,Z1931⟩,⟨(R u126 Z2818 126),Z7203,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4055⟩⟩,⟨⟨⟨Z259,(R Z4459 u120 120),Z259,Z259⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5433,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u74 Z2180 74),Z6224,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7688 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4700 u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5549 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2393 126),(R Z6533 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3527⟩,⟨⟨Z758,(R Z4892 u76 76),Z758,Z758⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5687,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2658 99),(R Z6843 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3823⟩,⟨⟨Z1027,(R Z5223 u93 93),Z1027,Z1027⟩,⟨Z1965,Z5841,Z1965,Z1965⟩,⟨(R u52 Z2879 52),Z7309,(R u52 Z2879 52),(R u52 Z2879 52)⟩,Z4115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29579 ok29579)
