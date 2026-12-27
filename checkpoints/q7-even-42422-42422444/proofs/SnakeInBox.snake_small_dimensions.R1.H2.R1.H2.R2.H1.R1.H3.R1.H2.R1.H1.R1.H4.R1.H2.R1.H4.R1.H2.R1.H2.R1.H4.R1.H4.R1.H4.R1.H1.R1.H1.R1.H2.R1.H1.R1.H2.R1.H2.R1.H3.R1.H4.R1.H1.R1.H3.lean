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
private def s27017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987273641295896) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 8265096220299510841420) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 7969849211738563002400) (lf 123709085573325) (lf 123709085573325)) (lf 2023607)) (node (node (lf 1663115) (lf 7379517370382741323804) (lf 1663115) (lf 1663115)) (node (lf 12752076954) (lf 1117015860944175200) (lf 12752076954) (lf 12752076954)) (node (lf 12691792317210304249880) (lf 7674701312056231444522) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3391789)) (node (node (lf 116558702723204) (lf 954857685043019820) (lf 116558702723204) (lf 116558702723204)) (node (lf 125907840311429) (lf 7674593206973476683784) (lf 125907840311429) (lf 125907840311429)) (lf 141302345441441) (lf 3482023)) (node (node (lf 53330676293649) (lf 7822338327135587500096) (lf 53330676293649) (lf 53330676293649)) (node (lf 927853687049044106) (lf 828750302432985110) (lf 927853687049044106) (lf 927853687049044106)) (lf 991305) (lf 1116998268757737479))) (node (node (node (lf 1597575) (lf 954873077803057176) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1035940071595622476) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 7010555471708161441828) (lf 14295916739) (lf 14295916739)) (lf 17181802716)) (node (node (lf 647185) (lf 8412634117704157593628) (lf 647185) (lf 647185)) (node (lf 1441187619047702560) (lf 855780694075883568) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955624935450) (lf 8191246178216592326704) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211591)) (node (node (lf 85232590831888008332066826) (lf 9150593961442522431532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13893181639) (lf 936849886690279432) (lf 13893181639) (lf 13893181639)) (lf 1035953273856082082) (lf 3473789)) (node (node (lf 2885984291) (lf 105560633196608) (lf 2885984291) (lf 2885984291)) (node (lf 130305886871749) (lf 7231916392896497319958) (lf 130305886871749) (lf 130305886871749)) (lf 7315497005) (lf 109960223391816))) (node (node (node (lf 11074084997) (lf 1008922871206674456) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766673) (lf 9150593983432754987092) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564352199) (lf 8191327236412815376420) (lf 14564352199) (lf 14564352199)) (lf 3178761)) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 8781325793804024987656) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 936857586492899398) (lf 14832803997) (lf 14832803997)) (lf 3424597)) (node (node (lf 14832378013) (lf 900819988549009462) (lf 14832378013) (lf 14832378013)) (node (lf 48933703852101) (lf 7969930263337716285448) (lf 48933703852101) (lf 48933703852101)) (lf 6912794663) (lf 9060433944)) (node (node (lf 15369281669) (lf 1116998268758130752) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 8191291199919214952470) (lf 7449747535) (lf 7449747535)) (lf 16040902862) (lf 9060614234))) (node (node (node (lf 1122313) (lf 1035953265466703896) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 125351439925338) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878626533526) (lf 7674701309857208188966) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211543)) (node (node (lf 14027071633) (lf 8486367059599694495788) (lf 14027071633) (lf 14027071633)) (node (lf 55531042054213) (lf 6493992579054663139336) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 7674755370644922777670) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490145)) (node (node (lf 12819112095) (lf 9150593966940080570422) (lf 12819112095) (lf 12819112095)) (node (lf 119311039013061) (lf 7010555458514021908492) (lf 119311039013061) (lf 119311039013061)) (lf 843877) (lf 864791193073483830)) (node (node (lf 303113) (lf 8412724213885960978504) (lf 303113) (lf 303113)) (node (lf 16040845519) (lf 6494001599448057430048) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 900805692213133336)))) (node (node (node (node (lf 155659) (lf 1008906378532012056) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 9150539935839179931724) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 8191291205416773091360) (lf 123709085556881) (lf 123709085556881)) (lf 140754200477912)) (node (node (lf 81000833945388945089052676) (lf 864776896402423836) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094009373) (lf 1117018059967381604) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 891813893100847152) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 954857686519414828) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412634141899923931268) (lf 828755799051681800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9445746397716005191840) (lf 3375481)) (node (node (lf 106113677910173) (lf 918839884616663104) (lf 106113677910173) (lf 106113677910173)) (node (lf 1679437) (lf 8781370837496880168982) (lf 1679437) (lf 1679437)) (lf 13355938164705535279146) (lf 918844284475113544))) (node (node (node (lf 1335443) (lf 1035937872303685656) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 1117004865827848268) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 8781442902787499622436) (lf 1744981) (lf 1744981)) (lf 210014640521278)) (node (node (lf 1187975) (lf 8265096193911231774748) (lf 1187975) (lf 1187975)) (node (lf 106115691389089) (lf 828739306377019400) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869901) (lf 8781587024572645507120) (lf 6241869901) (lf 6241869901)) (lf 3162443)) (node (node (lf 10671579283) (lf 1035922479409578028) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 7674701293364533772296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 107598678076771388835266596) (lf 3383707)) (node (node (lf 11476983971) (lf 1008911876761583680) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 7969786155846221561878) (lf 114912724033677) (lf 114912724033677)) (lf 130307430383788) (lf 954875280248963148))) (node (node (node (lf 13221601413) (lf 116555749425176) (lf 13221601413) (lf 13221601413)) (node (lf 12886352016) (lf 1035944469642133588) (lf 12886352016) (lf 12886352016)) (node (lf 14967054487) (lf 7305703377987562766374) (lf 14967054487) (lf 14967054487)) (lf 3326217)) (node (node (lf 5435957257) (lf 9150620974244193681436) (lf 5435957257) (lf 5435957257)) (node (lf 13624713411) (lf 6125039683181291503624) (lf 13624713411) (lf 13624713411)) (node (lf 6510338127) (lf 936859785516154954) (lf 6510338127) (lf 6510338127)) (lf 3227993)) (node (node (lf 2214846491) (lf 9150503894947532996662) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 8781623031379431981064) (lf 48933166948361) (lf 48933166948361)) (lf 127008828350631) (lf 125353386082328)) (node (node (lf 100066766635142) (lf 9150503904843137646664) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989319) (lf 7231844337501482516506) (lf 6375989319) (lf 6375989319)) (lf 7584211025) (lf 123154362876000))) (node (node (node (lf 900799099506311300) (lf 126450951569432) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1107989974287311014) (lf 126451354222682) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568218308758) (lf 7969876236634862157862) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3424537)) (node (node (lf 1237139) (lf 8412616112101741101100) (lf 1237139) (lf 1237139)) (node (lf 112713432342723) (lf 7305649318299359805448) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212121) (lf 8781587036667273412678) (lf 123710025212121) (lf 123710025212121)) (lf 3457381)) (node (node (lf 14966579355) (lf 1035927977370370102) (lf 14966579355) (lf 14966579355)) (node (lf 972891882211819716) (lf 882806691430170636) (lf 972891882211819716) (lf 972891882211819716)) (lf 8121016393) (lf 1008906381149601846)) (node (node (lf 94569476931722) (lf 9150593976835685220424) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192783) (lf 8191102054232423186464) (lf 62128917192783) (lf 62128917192783)) (lf 958549) (lf 1035913683047514136)))) (node (node (node (node (lf 1106053) (lf 105559156588568) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 112157702963276) (lf 130303739076749) (lf 130303739076749)) (node (lf 941365585509941392) (lf 7010510435711887654948) (lf 941365585509941392) (lf 941365585509941392)) (lf 140754200232120)) (node (node (lf 112710479126669) (lf 864776897878818844) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575607) (lf 1117019159479058534) (lf 12953575607) (lf 12953575607)) (node (lf 123709622493385) (lf 7231979457584931782704) (lf 123709622493385) (lf 123709622493385)) (lf 3506497)) (node (node (lf 18143619768329) (lf 1035922479141044268) (lf 18143619768329) (lf 18143619768329)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (lf 1859683) (lf 3506553)) (node (node (lf 123708011454621) (lf 8412670166292385923136) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535388872717) (lf 8191093041535610290198) (lf 44535388872717) (lf 44535388872717)) (lf 7315742821) (lf 1008916274136809479))) (node (node (node (lf 872488965) (lf 954875276826345496) (lf 872488965) (lf 872488965)) (node (lf 3288719405) (lf 1035944469373599828) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262711230532) (lf 7674701308757696561188) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17248821441)) (node (node (lf 1695883) (lf 1026906483659063324) (lf 1695883) (lf 1695883)) (node (lf 106115288670369) (lf 6051207670890045292552) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 891817192172601406) (lf 6510321693) (lf 6510321693)) (lf 3490125)) (node (node (lf 10478164998020239958042) (lf 1116987273641803820) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4899528773) (lf 7969876220142187741192) (lf 4899528773) (lf 4899528773)) (lf 129757741859012) (lf 3506559)) (node (node (lf 1351717) (lf 1026926275271098432) (lf 1351717) (lf 1351717)) (node (lf 8117504253868195217548) (lf 972878684648833046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211047) (lf 1008922873824018516))) (node (node (node (lf 1105927) (lf 7114276888) (lf 1105927) (lf 1105927)) (node (lf 34638307581975) (lf 1117009263874359380) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 855785095410728998) (lf 14967005383) (lf 14967005383)) (lf 3260685)) (node (node (lf 9731940489) (lf 819749696221659180) (lf 9731940489) (lf 9731940489)) (node (lf 14161600707) (lf 7231844327605877866504) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 1071971072872398928) (lf 15101321375) (lf 15101321375)) (lf 3391835)) (node (node (lf 2080595991) (lf 1008906378532306998) (lf 2080595991) (lf 2080595991)) (node (lf 5436416009) (lf 7674521151578461880332) (lf 5436416009) (lf 5436416009)) (lf 1108016365720846502) (lf 136348770959384)) (node (node (lf 3288653861) (lf 954873079279550536) (lf 3288653861) (lf 3288653861)) (node (lf 14027448519) (lf 8781370839695903424538) (lf 14027448519) (lf 14027448519)) (lf 974965) (lf 1117018061242564708))) (node (node (node (lf 109960827576452) (lf 136347495776280) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953526455) (lf 136347495825498) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 8781559997477323096102) (lf 53332287332377) (lf 53332287332377)) (lf 3244315)) (node (node (lf 14161240211) (lf 9150485875051465343020) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311491) (lf 8191093033839028895752) (lf 125907840311491) (lf 125907840311491)) (lf 123710025179297) (lf 3441003)) (node (node (lf 1318945) (lf 1116992771199991862) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 7231979437793722482700) (lf 972891882211819656) (lf 972891882211819656)) (lf 7584129097) (lf 900825487919087680)) (node (node (lf 26941055131661) (lf 9150611991234194735176) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 7453277327278972731424) (lf 62128917192777) (lf 62128917192777)) (lf 8121147447) (lf 864785690750451736)))) (node (node (node (node (lf 1597573) (lf 105560230330392) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 9150593979034708475980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 8191102056431446442020) (lf 1728595) (lf 1728595)) (lf 1711431637323710524)) (node (node (lf 7526974222789667537028) (lf 8486403079600620503068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105565935550622) (lf 101164465954828) (lf 105565935550622) (lf 105565935550622)) (node (lf 1117015867454554312) (lf 7305793455477668479024) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195205)) (node (node (lf 1261056276323049494) (lf 8412724198492798189612) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12027736546106405347334) (lf 8781442887394336833544) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15369789635) (lf 3375485)) (node (node (lf 1008911880453079196) (lf 1008911876090445888) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 121510062301387) (lf 7674593214670058078230) (lf 121510062301387) (lf 121510062301387)) (lf 7584194637) (lf 1026930675532202056))) (node (node (node (lf 4630618117) (lf 1035940071326973976) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 8412724220483030745172) (lf 4362477613) (lf 4362477613)) (node (lf 14564368581) (lf 7674737337554715590692) (lf 14564368581) (lf 14564368581)) (lf 3350935)) (node (node (lf 927828394321723526) (lf 8412724189696705167388) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1153027620231119008) (lf 7010438362724686807048) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305045) (lf 909834889216999492) (lf 15101305045) (lf 15101305045)) (lf 3260753)) (node (node (lf 88521223397517) (lf 8265042165009354391606) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453641) (lf 7969885227341442498568) (lf 44535120453641) (lf 44535120453641)) (lf 129757741613220) (lf 105562176487448)) (node (node (lf 15369281699) (lf 1035933474928508992) (lf 15369281699) (lf 15369281699)) (node (lf 8707854109071898083468) (lf 7969876227838769135638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449960495) (lf 1117009264881107028))) (node (node (node (lf 1122439) (lf 1035951066443415576) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 123152416637018) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966907031) (lf 936849888703545382) (lf 14966907031) (lf 14966907031)) (lf 3244303)) (node (node (lf 10805715081) (lf 7822284272944942678060) (lf 10805715081) (lf 10805715081)) (node (lf 8338874188302428700867) (lf 8191075019440519381000) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018385) (lf 7969903274725300846660) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 6375596055) (lf 1116992771199811638) (lf 6375596055) (lf 6375596055)) (node (lf 110514274869385) (lf 828753600296828940) (lf 110514274869385) (lf 110514274869385)) (lf 9076870067985174806694) (lf 900814492534374444)) (node (node (lf 401447) (lf 1035937872303833160) (lf 401447) (lf 401447)) (node (lf 14966972619) (lf 6493992592248802672672) (lf 14966972619) (lf 14966972619)) (lf 811091) (lf 136348770959466))) (node (node (node (lf 614411) (lf 774704903854850076) (lf 614411) (lf 614411)) (node (lf 136352328261814) (lf 1035951067114553440) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 8191327237512327004198) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 1286277) (lf 8412634126500250615852) (lf 1286277) (lf 1286277)) (node (lf 112713432342661) (lf 828753600028393480) (lf 112713432342661) (lf 112713432342661)) (lf 123709890961569) (lf 3285391)) (node (node (lf 53328528777241) (lf 8486403099391829803072) (lf 53328528777241) (lf 53328528777241)) (node (lf 99739700883462732043010058) (lf 7674737324360576057356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 827465) (lf 1035933476472012864)) (node (node (lf 90673421238059478307651596) (lf 109958679838792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298487312) (lf 891813892027105312) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2040055) (lf 1008900880973791256))))) (node (node (node (node (node (lf 90117) (lf 864791188308672536) (lf 90117) (lf 90117)) (node (lf 130304007577771) (lf 8412670172889455689804) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 7969876233336327274528) (lf 123709085573321) (lf 123709085573321)) (lf 2039929)) (node (node (lf 1155085) (lf 819740900128636956) (lf 1155085) (lf 1155085)) (node (lf 1392794) (lf 1035953266137808996) (lf 1392794) (lf 1392794)) (node (lf 12691900407449987383320) (lf 7969876238833885413418) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3457325)) (node (node (lf 1237015) (lf 8265096202707324796972) (lf 1237015) (lf 1237015)) (node (lf 125908377182341) (lf 7969741112153366380552) (lf 125908377182341) (lf 125908377182341)) (lf 141302345375905) (lf 3506545)) (node (node (lf 87045020344130017658339344) (lf 918839883140268096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263389532298) (lf 7010483406417541988374) (lf 113263389532298) (lf 113263389532298)) (lf 61030076604459) (lf 1116998269764829248))) (node (node (node (lf 1204363) (lf 109957203165208) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1035940071998275660) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7453277329477995986980) (lf 14295916691) (lf 14295916691)) (lf 7449862207)) (node (node (lf 647199) (lf 918820093407363100) (lf 647199) (lf 647199)) (node (lf 1441187619047604256) (lf 909823889604427824) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765561280206010400794) (lf 8781560002974881234992) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227975)) (node (node (lf 10404368998033136959498) (lf 1026915280154820652) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15503794375) (lf 972878683709308936) (lf 15503794375) (lf 15503794375)) (lf 1876069) (lf 3506557)) (node (node (lf 11208532131) (lf 1116998268757950528) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 7305703369191469744150) (lf 112713566560397) (lf 112713566560397)) (lf 15906676941) (lf 109960491827272))) (node (node (node (lf 13221568645) (lf 1026937269984591896) (lf 13221568645) (lf 13221568645)) (node (lf 105564995944592) (lf 1026937270387376212) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564352151) (lf 828755801064947750) (lf 14564352151) (lf 14564352151)) (lf 3211529)) (node (node (lf 5435957261) (lf 1026906484464451612) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 828747002958528520) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 972886383511928902) (lf 14832738461) (lf 14832738461)) (lf 3473749)) (node (node (lf 14832345229) (lf 9150485880549023481910) (lf 14832345229) (lf 14832345229)) (node (lf 5436416069) (lf 8191291192222633558024) (lf 5436416069) (lf 5436416069)) (lf 61029808136231) (lf 9328869400)) (node (node (lf 1026915284114751620) (lf 7822338331533634011208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302214727) (lf 8781587010278994346006) (lf 5302214727) (lf 5302214727)) (lf 1958094) (lf 136348502523994))) (node (node (node (lf 79791760533807327459983364) (lf 125351439925272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802102669463) (lf 125351842578522) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568621060246) (lf 7969849215037097885734) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3227927)) (node (node (lf 14027202705) (lf 864785693971841068) (lf 14027202705) (lf 14027202705)) (node (lf 55531042086981) (lf 828752500516749320) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517664) (lf 8781560015069509140550) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3514795)) (node (node (lf 14966595743) (lf 1026920778115612726) (lf 14966595743) (lf 14966595743)) (node (lf 114912455598217) (lf 7305703363693911605260) (lf 114912455598217) (lf 114912455598217)) (lf 8121098343) (lf 900819990092513334)) (node (node (lf 401417) (lf 8486511190180933402696) (lf 401417) (lf 401417)) (node (lf 8781650092566125297862) (lf 828753601639006240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16510632146) (lf 85767946993688)))) (node (node (node (node (lf 548875) (lf 100063074762776) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1008918473160212556) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 8781623044573571514400) (lf 123709085524113) (lf 123709085524113)) (lf 140754200477880)) (node (node (lf 81000834017446539126980612) (lf 8412580074508629049372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 1117018059967430756) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 909828291610361904) (lf 15101272265) (lf 15101272265)) (lf 3375425)) (node (node (lf 12282159251) (lf 9150539918246993887276) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 7305676339897124077576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9445746397716005126304) (lf 3408249)) (node (node (lf 123705863954589) (lf 9150503900445091135552) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388921925) (lf 7010501420816051503126) (lf 44535388921925) (lf 44535388921925)) (lf 13355929156955920744490) (lf 954873081225707592))) (node (node (node (lf 1597587) (lf 109958276907032) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 1117004865827897420) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 855785095276511268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 210014103650366)) (node (node (lf 1302673) (lf 954848890426392604) (lf 1302673) (lf 1302673)) (node (lf 141300197744825) (lf 7305541231908302716936) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869853) (lf 8191327243009885143088) (lf 6241869853) (lf 6241869853)) (lf 3195211)) (node (node (lf 711654513434574986) (lf 1035922479812231212) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1646665) (lf 7969849198544423469064) (lf 1646665) (lf 1646665)) (lf 130307497681061) (lf 3408255)) (node (node (lf 15235080355) (lf 1008911877164236864) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 8781442895090918227990) (lf 121510062301325) (lf 121510062301325)) (lf 1957999) (lf 1026932874287022156))) (node (node (node (lf 1351813) (lf 1117009263874179096) (lf 1351813) (lf 1351813)) (node (lf 1515685) (lf 1035944470044786772) (lf 1515685) (lf 1515685)) (node (lf 16577667271) (lf 7674638259462424887334) (lf 16577667271) (lf 16577667271)) (lf 3178765)) (node (node (lf 3288604689) (lf 1116978477548781596) (lf 3288604689) (lf 3288604689)) (node (lf 14161584323) (lf 6493974564656153624584) (lf 14161584323) (lf 14161584323)) (node (lf 6510338079) (lf 1071967774337515594) (lf 6510338079) (lf 6510338079)) (lf 3277145)) (node (node (lf 2214846487) (lf 954863182601158710) (lf 2214846487) (lf 2214846487)) (node (lf 4899512329) (lf 7010438364923710062604) (lf 4899512329) (lf 4899512329)) (lf 135805726941383) (lf 126452897726488)) (node (node (lf 126455045701766) (lf 8265096218100487585864) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731143) (lf 7453205266386399789082) (lf 7449731143) (lf 7449731143)) (lf 62129856716849) (lf 123154362925152))) (node (node (node (lf 900799099506311300) (lf 126451354222616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1107989974287310998) (lf 1117019159478976602) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 7674737338654227218470) (lf 1777753) (lf 1777753)) (lf 3490073)) (node (node (lf 1269907) (lf 8486403088396713525292) (lf 1269907) (lf 1269907)) (node (lf 117111478853827) (lf 7453223270889304653832) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025212113) (lf 8191327255104513048646) (lf 123710025212113) (lf 123710025212113)) (lf 3506533)) (node (node (lf 12819095703) (lf 9150620988537844842550) (lf 12819095703) (lf 12819095703)) (node (lf 7969930299079227113608) (lf 909828289194442764) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 991335) (lf 100064618741814)) (node (node (lf 1417261) (lf 8486529204579442917448) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 8781397864592202580000) (lf 53331750395977) (lf 53331750395977)) (lf 2023543) (lf 85769020735512)))) (node (node (node (node (lf 1138821) (lf 1008911876090232856) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 1117004865827717196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 7305658340891777351716) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 893021)) (node (node (lf 112710479093893) (lf 9150449837458353291292) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953575583) (lf 136347495825514) (lf 12953575583) (lf 12953575583)) (node (lf 136904298930389) (lf 7305766433879904206896) (lf 136904298930389) (lf 136904298930389)) (lf 3522881)) (node (node (lf 48930482233367) (lf 94565114265644) (lf 48930482233367) (lf 48930482233367)) (node (lf 12027628456416746422278) (lf 7453277314084833198088) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7181475939) (lf 3539321)) (node (node (lf 123708011454609) (lf 954868681233039424) (lf 123708011454609) (lf 123708011454609)) (node (lf 100344827939109294114947140) (lf 6494001593950499291158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315742797) (lf 1008916276754251848))) (node (node (node (lf 2483101701) (lf 112156226453528) (lf 2483101701) (lf 2483101701)) (node (lf 4362477615) (lf 116555346821204) (lf 4362477615) (lf 4362477615)) (node (lf 14564368595) (lf 7969849213937586257956) (lf 14564368595) (lf 14564368595)) (lf 141303889002688)) (node (node (lf 1302663) (lf 1035913683048022044) (lf 1302663) (lf 1302663)) (node (lf 141300197695665) (lf 6124994647185017716744) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 936853188446388286) (lf 6241820749) (lf 6241820749)) (lf 3178833)) (node (node (lf 10478164998020038606860) (lf 1116987273641852972) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 40136939708425) (lf 8191237149027105013768) (lf 40136939708425) (lf 40136939708425)) (lf 129757741858980) (lf 3539327)) (node (node (lf 6778363941) (lf 1026926275673751616) (lf 6778363941) (lf 6778363941)) (node (lf 8707800064226900869260) (lf 7969849206241004863510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584210991) (lf 1026937272333533268))) (node (node (node (lf 73735) (lf 7516930072) (lf 73735) (lf 73735)) (node (lf 11437260579116744491030) (lf 1117009263874408532) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967005335) (lf 882806693175001126) (lf 14967005335) (lf 14967005335)) (lf 3326221)) (node (node (lf 10805715085) (lf 8264961094718503436332) (lf 10805715085) (lf 10805715085)) (node (lf 15235342531) (lf 7305631303900850290696) (lf 15235342531) (lf 15235342531)) (node (lf 123160269275294) (lf 7674737355146901635140) (lf 123160269275294) (lf 123160269275294)) (lf 3440987)) (node (node (lf 4228112411) (lf 1026920777310224438) (lf 4228112411) (lf 4228112411)) (node (lf 5973286921) (lf 7305604284502109274124) (lf 5973286921) (lf 5973286921)) (lf 1071983720075411622) (lf 900805696441352220)) (node (node (lf 2617548809) (lf 954873079682203720) (lf 2617548809) (lf 2617548809)) (node (lf 14966989007) (lf 828753601236353050) (lf 14966989007) (lf 14966989007)) (lf 974947) (lf 1117019160485757030))) (node (node (node (lf 106507) (lf 136347495825432) (lf 106507) (lf 106507)) (node (lf 16711622839) (lf 1026943867457142880) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 7969930279830390702118) (lf 66526426865737) (lf 66526426865737)) (lf 3391773)) (node (node (lf 1286291) (lf 7822338316140471222316) (lf 1286291) (lf 1286291)) (node (lf 125908377182403) (lf 8781388844198808289288) (lf 125908377182403) (lf 125908377182403)) (lf 141302345490641) (lf 3457387)) (node (node (lf 53328528793625) (lf 7822320312737077985344) (lf 53328528793625) (lf 53328528793625)) (node (lf 972891882211803272) (lf 7969849200743446724620) (lf 972891882211803272) (lf 972891882211803272)) (lf 925797) (lf 105562176700480)) (node (node (lf 24741897609229) (lf 1035937872572366920) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 7674638256163890004000) (lf 53331750363153) (lf 53331750363153)) (lf 974951) (lf 900814488306286616)))) (node (node (node (node (lf 1138823) (lf 105560632983576) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 1026932872340865100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 8781397866791225835556) (lf 6107603027) (lf 6107603027)) (lf 2105581)) (node (node (lf 7527046280383705464964) (lf 900805694897848348) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581121) (lf 792721503199559712) (lf 1581121) (lf 1581121)) (node (lf 52232909840411) (lf 7969876242132420296752) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 1261056276323049480) (lf 8486511174787770613804) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12027736546106338197510) (lf 855785093397463048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15369789603) (lf 3391869)) (node (node (lf 8265006124671624773776) (lf 1026926274868363328) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 130306155323595) (lf 7969741119849947774998) (lf 130306155323595) (lf 130306155323595)) (lf 7584194605) (lf 1035937874518523976))) (node (node (node (lf 4630814725) (lf 112157300195352) (lf 4630814725) (lf 4630814725)) (node (lf 7583703085) (lf 8486511196778003169364) (lf 7583703085) (lf 7583703085)) (node (lf 14832804037) (lf 7969885242734605287460) (lf 14832804037) (lf 14832804037)) (lf 3482023)) (node (node (lf 1187857) (lf 8486511165991677591580) (lf 1187857) (lf 1187857)) (node (lf 1153027620231053472) (lf 7305586267904576503816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101305037) (lf 936856486981271620) (lf 15101305037) (lf 15101305037)) (lf 3342673)) (node (node (lf 10537361549) (lf 8412616117599299239990) (lf 10537361549) (lf 10537361549)) (node (lf 5973286983) (lf 8191246156226359771144) (lf 5973286983) (lf 5973286983)) (lf 1892455) (lf 109960223064088)) (node (node (lf 11611185285) (lf 9150620994035402981440) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 7674737329858134196246) (lf 5436465227) (lf 5436465227)) (lf 7449927759) (lf 123154362794074))) (node (node (node (lf 1237127) (lf 123152416636952) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 123152819290202) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716375) (lf 972878685722574886) (lf 16577716375) (lf 16577716375)) (lf 3260687)) (node (node (lf 11879456905) (lf 864785692495446060) (lf 11879456905) (lf 11879456905)) (node (lf 1613893) (lf 8781370829800298774536) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 8781560013969997512772) (lf 53332690018337) (lf 53332690018337)) (lf 3375457)) (node (node (lf 6375858207) (lf 8412724203990356328502) (lf 6375858207) (lf 6375858207)) (node (lf 119311039013063) (lf 7010510422517748121612) (lf 119311039013063) (lf 119311039013063)) (lf 7584145509) (lf 1008900883591462956)) (node (node (lf 319497) (lf 109958277054536) (lf 319497) (lf 319497)) (node (lf 16040714443) (lf 7010501426313609642016) (lf 16040714443) (lf 16040714443)) (lf 679987) (lf 136348502524016))) (node (node (node (lf 1155211) (lf 8264916049926136627228) (lf 1155211) (lf 1155211)) (node (lf 12819194011) (lf 9150621011627589025888) (lf 12819194011) (lf 12819194011)) (node (lf 53332287234073) (lf 7010555475006696325162) (lf 53332287234073) (lf 53332287234073)) (lf 3244321)) (node (node (lf 14295474309) (lf 918828889097732140) (lf 14295474309) (lf 14295474309)) (node (lf 125908377215173) (lf 7010510420318724866056) (lf 125908377215173) (lf 125908377215173)) (lf 123709890896033) (lf 3375473)) (node (node (lf 53330676293661) (lf 900825485704495168) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 7674539171474529533974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121098313) (lf 105562176831552)) (node (node (lf 90673421238057828838834188) (lf 1117002666804592712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 909828290536620064) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16712130743) (lf 1026915279751708696))))) (node (node (node (node (node (lf 155653) (lf 900819985864507416) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 954875278302806092) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 7674737335355692335136) (lf 123709085556937) (lf 123709085556937)) (lf 1693419988264583256)) (node (node (lf 42334217805837) (lf 9150404801462079504412) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575917) (lf 9150621013826612281444) (lf 4362575917) (lf 4362575917)) (node (lf 15101272277) (lf 855785096081817648) (lf 15101272277) (lf 15101272277)) (lf 3522861)) (node (node (lf 10256524826167014998022) (lf 8412670155297269645356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412670172896167502018) (lf 8191102041038283653128) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9445746397716005191888) (lf 3539313)) (node (node (lf 87046200935750735069642768) (lf 8265060184905422045248) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112163810721930) (lf 7674566193072293806102) (lf 112163810721930) (lf 112163810721930)) (lf 13355938164705535475786) (lf 1116998268757737483))) (node (node (node (lf 1335435) (lf 1008916274136809496) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 9150621000632472748108) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7674638258362913259556) (lf 1728707) (lf 1728707)) (lf 210014640652382)) (node (node (lf 81605370723245044590002182) (lf 9150503880653881835548) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187618913386528) (lf 999895882152001584) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321755) (lf 7969930285327948841008) (lf 6510321755) (lf 6510321755)) (lf 3260743)) (node (node (lf 10671595675) (lf 1026915280557473836) (lf 10671595675) (lf 10671595675)) (node (lf 15503777987) (lf 1071957875511640072) (lf 15503777987) (lf 15503777987)) (lf 7315693637) (lf 3539325)) (node (node (lf 11476967587) (lf 8412724209487914467392) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301381) (lf 7453277321781414592534) (lf 121510062301381) (lf 121510062301381)) (lf 15906676909) (lf 1117002667811340360))) (node (node (node (lf 1155205) (lf 1035944469373550616) (lf 1155205) (lf 1155205)) (node (lf 12886352044) (lf 1026937270790029396) (lf 12886352044) (lf 12886352044)) (node (lf 14967054535) (lf 828759099599880230) (lf 14967054535) (lf 14967054535)) (lf 3227913)) (node (node (lf 2214731785) (lf 9150611967044938924060) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 7305604282303086018568) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 999907981276201030) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 990879889489084556) (lf 7822338321638029361206) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 44535120437257) (lf 8781587002582412951560) (lf 44535120437257) (lf 44535120437257)) (lf 131407143526599) (lf 123154362794008)) (node (node (lf 6912663591) (lf 8412634141893413404744) (lf 6912663591) (lf 6912663591)) (node (lf 6375989323) (lf 8781623039076013375510) (lf 6375989323) (lf 6375989323)) (lf 16040902862) (lf 136348770959450))) (node (node (node (lf 110510650499205) (lf 125351842578456) (lf 110510650499205) (lf 110510650499205)) (node (lf 135802505322647) (lf 1117018059967332442) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004269683425430) (lf 7305793449980110340134) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3277079)) (node (node (lf 1204243) (lf 9150449846254446313516) (lf 1204243) (lf 1204243)) (node (lf 97926090784102505085681668) (lf 7010501413119470108680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600452128) (lf 7969930297422576746566) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375461)) (node (node (lf 10671579287) (lf 9150611981338590085174) (lf 10671579287) (lf 10671579287)) (node (lf 119310502109321) (lf 8781442889593360089100) (lf 119310502109321) (lf 119310502109321)) (lf 7584145481) (lf 954863185621057590)) (node (node (lf 1400875) (lf 1008916274808094792) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 7010510433512864399392) (lf 1712209) (lf 1712209)) (lf 991349) (lf 1008892084880637976)))) (node (node (node (node (lf 548883) (lf 1116992771199516696) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1026932871938129996) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 6494001601647080685604) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153058410315055288)) (node (node (lf 81000834017453136398098442) (lf 8486367050803601473564) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362592311) (lf 126451354255462) (lf 4362592311) (lf 4362592311)) (node (lf 16711950553) (lf 936849889374634032) (lf 16711950553) (lf 16711950553)) (lf 3408193)) (node (node (lf 12282224791) (lf 1008900880974168108) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172895966150788) (lf 828759097586614280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9445746397715736690848) (lf 3424633)) (node (node (lf 123708011454623) (lf 954868680159297600) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535388921869) (lf 7674584207470803320854) (lf 44535388921869) (lf 44535388921869)) (lf 1941613) (lf 109960223211592))) (node (node (node (lf 1597603) (lf 109958679560216) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 1008922871206723668) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262711230546) (lf 7231979450987862016036) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17249018081)) (node (node (lf 1695889) (lf 9150539909450900865052) (lf 1695889) (lf 1695889)) (node (lf 106115691323553) (lf 7969624018563054534664) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 8781623053369664536624) (lf 6510321749) (lf 6510321749)) (lf 3375437)) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 7305793433487435923464) (lf 44535120453701) (lf 44535120453701)) (lf 125909316706469) (lf 3441023)) (node (node (lf 15235113123) (lf 9150593972437638709312) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323533) (lf 855785094336987158) (lf 130306155323533) (lf 130306155323533)) (lf 62129856929895) (lf 1117004866834595916))) (node (node (node (lf 1613957) (lf 123151745499160) (lf 1613957) (lf 1613957)) (node (lf 1507492) (lf 9150621005030519259220) (lf 1507492) (lf 1507492)) (node (lf 14564253847) (lf 7969786164642314584102) (lf 14564253847) (lf 14564253847)) (lf 3195149)) (node (node (lf 5436088337) (lf 1116978477548830748) (lf 5436088337) (lf 5436088337)) (node (lf 15235326147) (lf 828750301493461000) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393756454942) (lf 972891881070067792) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342681)) (node (node (lf 4228128799) (lf 8265096208204882935862) (lf 4228128799) (lf 4228128799)) (node (lf 5973352521) (lf 7231799293808627335180) (lf 5973352521) (lf 5973352521)) (lf 135805189808295) (lf 9060614168)) (node (node (lf 1035927981061849222) (lf 8412670170690432434248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 7674566195271317061658) (lf 7449862223) (lf 7449862223)) (lf 7583965233) (lf 1117015861950873696))) (node (node (node (lf 109960357789828) (lf 1117019159478976536) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107986675685179542) (lf 7517061210) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332287332425) (lf 7969885243834116915238) (lf 53332287332425) (lf 53332287332425)) (lf 3162395)) (node (node (lf 1728659) (lf 900814490588217388) (lf 1728659) (lf 1728659)) (node (lf 125907571876035) (lf 7674584199774221926408) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179345) (lf 8191327260602071187536) (lf 123710025179345) (lf 123710025179345)) (lf 3359083)) (node (node (lf 14966579351) (lf 100063075188790) (lf 14966579351) (lf 14966579351)) (node (lf 936859236700815496) (lf 936849886958714892) (lf 936859236700815496) (lf 936859236700815496)) (lf 843849) (lf 1116992772206690358)) (node (node (lf 26941055131685) (lf 1026930673317609544) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 828759099197227040) (lf 62127843418185) (lf 62127843418185)) (lf 991351) (lf 85769423388696)))) (node (node (node (node (lf 1204357) (lf 1026926274868150296) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 1008918473831350348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322158224) (lf 7674593222366639472676) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 892989)) (node (node (lf 112711552966797) (lf 8265042150715703230492) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691372703) (lf 720652914045222924) (lf 106115691372703) (lf 106115691372703)) (node (lf 136903762026697) (lf 7674701315354766327856) (lf 136903762026697) (lf 136903762026697)) (lf 3547567)) (node (node (lf 48929945346057) (lf 94565516918828) (lf 48929945346057) (lf 48929945346057)) (node (lf 98531217785703672605851654) (lf 7674638242969750470664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7181492323) (lf 3187075)) (node (node (lf 864779649745649808) (lf 954868681635692608) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 100344827939107644646129676) (lf 828753600967917590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742765) (lf 1008916277022687304))) (node (node (node (lf 4630585349) (lf 1008918473160097816) (lf 4630585349) (lf 4630585349)) (node (lf 7583703087) (lf 116555749474388) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 7305793448880598712356) (lf 14295916741) (lf 14295916741)) (lf 3195139)) (node (node (lf 1695879) (lf 85769423896604) (lf 1695879) (lf 1695879)) (node (lf 141300197630113) (lf 6493929528659879837704) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820701) (lf 972881985465417790) (lf 6241820701) (lf 6241820701)) (lf 3211601)) (node (node (lf 10478164998020239958028) (lf 864791190053584950) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933703852103) (lf 7453376393276635529224) (lf 48933703852103) (lf 48933703852103)) (lf 125909249589412) (lf 85770966892568)) (node (node (lf 11611185315) (lf 9150611986836148224064) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898132620) (lf 7453367393773962166294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449960551) (lf 1035944471588290644))) (node (node (node (lf 188423) (lf 136347495645208) (lf 188423) (lf 188423)) (node (lf 11437512784544503578662) (lf 1026943867054456922) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14161600663) (lf 891813892429758502) (lf 14161600663) (lf 14161600663)) (lf 3162383)) (node (node (lf 11879456909) (lf 9150404810258172526636) (lf 11879456909) (lf 11879456909)) (node (lf 14161633475) (lf 7674566185375712411656) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 7969885260326791331908) (lf 1843297) (lf 1843297)) (lf 3473755)) (node (node (lf 6375596059) (lf 1035927976699183158) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614661) (lf 828750301761896460) (lf 114912455614661) (lf 114912455614661)) (lf 1108012517094375590) (lf 85770967580700)) (node (node (lf 319525) (lf 9150539933640156676168) (lf 319525) (lf 319525)) (node (lf 16040730831) (lf 909828290133966874) (lf 16040730831) (lf 16040730831)) (lf 974931) (lf 1117019160754192486))) (node (node (node (lf 221195) (lf 7084324429206577840156) (lf 221195) (lf 221195)) (node (lf 136902151184567) (lf 1026943867859796064) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972287513) (lf 8191291208715307974694) (lf 48933972287513) (lf 48933972287513)) (lf 3490077)) (node (node (lf 14295474323) (lf 918828888023990316) (lf 14295474323) (lf 14295474323)) (node (lf 117111747322053) (lf 6272640657369000624136) (lf 117111747322053) (lf 117111747322053)) (lf 123710025113761) (lf 3506539)) (node (node (lf 53330676293663) (lf 8265042170506912530496) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663051) (lf 7969876222341210996748) (lf 1663051) (lf 1663051)) (lf 8121000009) (lf 1008911878707740736)) (node (node (lf 26941055082509) (lf 1035937872975020104) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 855785095008075808) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974903) (lf 954857684640038936)))) (node (node (node (node (lf 1204359) (lf 1116998268757737496) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1026932872743518284) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 7010528450110397169700) (lf 5704933395) (lf 5704933395)) (lf 2105565)) (node (node (lf 7527046286980976582794) (lf 918820091930968092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35738356162593) (lf 792723702222815268) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765570287955625001034) (lf 7674737344151785357360) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3342661)) (node (node (lf 1269787) (lf 1008900881645305900) (lf 1269787) (lf 1269787)) (node (lf 13490512067) (lf 882806691161735176) (lf 13490512067) (lf 13490512067)) (lf 15504007363) (lf 3416479)) (node (node (lf 1008911880453079184) (lf 1035933474257322048) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912724082829) (lf 8191102048734865047574) (lf 114912724082829) (lf 114912724082829)) (lf 7315693645) (lf 1035937874786959432))) (node (node (node (lf 9463472261) (lf 112157702848536) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446957) (lf 1008922871877861460) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217476) (lf 8191246171619522560036) (lf 990910679573217476) (lf 990910679573217476)) (lf 3514795)) (node (node (lf 1140957193) (lf 1008892085552283676) (lf 1140957193) (lf 1140957193)) (node (lf 1153027619828400288) (lf 7674521149379438624776) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304989) (lf 972885284000301124) (lf 15101304989) (lf 15101304989)) (lf 3375445)) (node (node (lf 14832345243) (lf 8486403093894271664182) (lf 14832345243) (lf 14832345243)) (node (lf 48933166964745) (lf 8781541966586139164680) (lf 48933166964745) (lf 48933166964745)) (lf 7449927751) (lf 109960491499544)) (node (node (lf 15369347237) (lf 105560633327680) (lf 15369347237) (lf 15369347237)) (node (lf 5436465223) (lf 8191246163922941165590) (lf 5436465223) (lf 5436465223)) (lf 7449927727) (lf 125353386082394))) (node (node (node (lf 1368199) (lf 123152819290136) (lf 1368199) (lf 1368199)) (node (lf 135802505339063) (lf 1117015860944044122) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577519767) (lf 999900283486847014) (lf 16577519767) (lf 16577519767)) (lf 3326223)) (node (node (lf 14026940553) (lf 8265006130714777223212) (lf 14026940553) (lf 14026940553)) (node (lf 46734412161093) (lf 6125057697579801018376) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 7969930296323065118788) (lf 53332689952801) (lf 53332689952801)) (lf 3408225)) (node (node (lf 10805829787) (lf 1008906379203444790) (lf 10805829787) (lf 10805829787)) (node (lf 114912455614601) (lf 7010528436916257636364) (lf 114912455614601) (lf 114912455614601)) (lf 8121016421) (lf 1116987274648551468)) (node (node (lf 3288637449) (lf 109958679707720) (lf 3288637449) (lf 3288637449)) (node (lf 14966972615) (lf 7674584212968361459744) (lf 14966972615) (lf 14966972615)) (lf 2023651) (lf 136348770959472))) (node (node (node (lf 1269899) (lf 774704905331245084) (lf 1269899) (lf 1269899)) (node (lf 1556650) (lf 123152819372128) (lf 1556650) (lf 1556650)) (node (lf 66526963769369) (lf 7231979454286396899370) (lf 66526963769369) (lf 66526963769369)) (lf 3277089)) (node (node (lf 1745053) (lf 918828889500385324) (lf 1745053) (lf 1745053)) (node (lf 125907571875973) (lf 7231871349203642138632) (lf 125907571875973) (lf 125907571875973)) (lf 141302345441489) (lf 3408241)) (node (node (lf 53328528744465) (lf 900825486107148352) (lf 53328528744465) (lf 53328528744465)) (node (lf 113813212455107) (lf 6125039690877872898070) (lf 113813212455107) (lf 113813212455107)) (lf 991345) (lf 105562176880704)) (node (node (lf 90673421238059478307602444) (lf 1117002666804641864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901350691461164236816) (lf 936849888300892192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2023655) (lf 94565113888792))))) (node (node (node (node (node (lf 548869) (lf 100061598367768) (lf 548869) (lf 548869)) (node (lf 130303739125925) (lf 954875278705459276) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 8191246169420499304480) (lf 114912724066449) (lf 114912724066449)) (lf 141303956054201)) (node (node (lf 80999653353768227677749252) (lf 7379562406379015110684) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575901) (lf 125351842627684) (lf 4362575901) (lf 4362575901)) (node (lf 14564368585) (lf 882806693846089776) (lf 14564368585) (lf 14564368585)) (lf 3359031)) (node (node (lf 10256632915856673923078) (lf 954857686116761644) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7822338331541218279556) (lf 8781397851398063046664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8302034753247350751392) (lf 3252619)) (node (node (lf 87046201075363972919787536) (lf 8412634137495366893632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 113263322349706) (lf 8191075027137100775446) (lf 113263322349706) (lf 113263322349706)) (lf 13355938164705535475754) (lf 918844284206678088))) (node (node (node (lf 1597579) (lf 1026930672914726936) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 112157703094348) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 7969786163542802956324) (lf 1728659) (lf 1728659)) (lf 210014640652350)) (node (node (lf 1187979) (lf 954848888949997596) (lf 1187979) (lf 1187979)) (node (lf 106115691389105) (lf 1071953476190060592) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 8191291214212866113584) (lf 6241869909) (lf 6241869909)) (lf 3342663)) (node (node (lf 10537361555) (lf 9150611975841031946284) (lf 10537361555) (lf 10537361555)) (node (lf 15503843527) (lf 7305766411889671651336) (lf 15503843527) (lf 15503843527)) (lf 6778560549) (lf 3359103)) (node (node (lf 15235063971) (lf 8486511185782886891584) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 7674638250666331865110) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301) (lf 1117002668079775816))) (node (node (node (lf 11074117765) (lf 116555346771992) (lf 11074117765) (lf 11074117765)) (node (lf 11879678096) (lf 9150611997831264501844) (lf 11879678096) (lf 11879678096)) (node (lf 16577716441) (lf 7010555472807673069606) (lf 16577716441) (lf 16577716441)) (lf 3260681)) (node (node (lf 3288473609) (lf 1035913683719208988) (lf 3288473609) (lf 3288473609)) (node (lf 13356277955) (lf 6051252706886319079432) (lf 13356277955) (lf 13356277955)) (node (lf 6510338139) (lf 1071965575314260038) (lf 6510338139) (lf 6510338139)) (lf 3178841)) (node (node (lf 1302559) (lf 8265060179407863906358) (lf 1302559) (lf 1302559)) (node (lf 5973286981) (lf 8191327221019652587528) (lf 5973286981) (lf 5973286981)) (lf 131407143526567) (lf 123154631229464)) (node (node (lf 127005875298467) (lf 918844282663174216) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 6493974574551758274586) (lf 7449731147) (lf 7449731147)) (lf 16040902862) (lf 1035951068658057312))) (node (node (node (lf 79174032212100) (lf 1117018059967332376) (lf 79174032212100) (lf 79174032212100)) (node (lf 855785096552431766) (lf 126450951569498) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1108007568620961942) (lf 7674728331454972461094) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3326231)) (node (node (lf 1812127763) (lf 8265042159511796252716) (lf 1812127763) (lf 1812127763)) (node (lf 97926681079912863791333380) (lf 7231862342004387381256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944727638820388896) (lf 8191291226307494019142) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3424613)) (node (node (lf 12819095707) (lf 1035927976967716918) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013001) (lf 855785093665898508) (lf 119311039013001) (lf 119311039013001)) (lf 925799) (lf 100064618561590)) (node (node (lf 11611234467) (lf 1008916275210747976) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412361) (lf 7969741125347505913888) (lf 53331750412361) (lf 53331750412361)) (lf 958565) (lf 1026906483658555416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900825483422728216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 112157300310092) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 828753601907441700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136905708208312)) (node (node (lf 95117487743109) (lf 864776897476165660) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228309039) (lf 1117019159479009382) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 1071957878195994672) (lf 16711885001) (lf 16711885001)) (lf 3440961)) (node (node (lf 819742003734659206) (lf 1026915279752085548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412670172896167501956) (lf 7231916385199915925512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9445746396616225063072) (lf 3449251)) (node (node (lf 123705863938193) (lf 8265096213702441074752) (lf 123705863938193) (lf 123705863938193)) (node (lf 42336231399437) (lf 7969732112650693017622) (lf 42336231399437) (lf 42336231399437)) (lf 7584194667) (lf 109960491647048))) (node (node (node (lf 7158066364012550996100) (lf 1117002666804314136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1026937269984641108) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 7305766427282834440228) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018049)) (node (node (lf 1302667) (lf 1008892084881145884) (lf 1302667) (lf 1302667)) (node (lf 141300197744801) (lf 5903633718300100444168) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 882809992917844030) (lf 6510321741) (lf 6510321741)) (lf 3457357)) (node (node (lf 18143888236557) (lf 94565517049900) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964805) (lf 7674728314962298044424) (lf 48933166964805) (lf 48933166964805)) (lf 130307497435301) (lf 3473791)) (node (node (lf 1017906985415508131) (lf 8486529200181396406336) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 8707854109071898132676) (lf 882806692101259286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211051) (lf 116557292978260))) (node (node (node (lf 13221798021) (lf 125351037190168) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 116555749605460) (lf 1499191) (lf 1499191)) (node (lf 16577667223) (lf 8781442903887011250214) (lf 16577667223) (lf 16577667223)) (lf 3244301)) (node (node (lf 5436219409) (lf 7379517379178834346028) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 7010483398720960593928) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 999913478834339920) (lf 15101321423) (lf 15101321423)) (lf 3359067)) (node (node (lf 6375612447) (lf 8412670160794827784246) (lf 6375612447) (lf 6375612447)) (node (lf 48933703852041) (lf 7453160222693544607756) (lf 48933703852041) (lf 48933703852041)) (lf 1108016365720846534) (lf 136348502523928)) (node (node (lf 126456052375686) (lf 8486457146985404858440) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027448523) (lf 8191075029336124031002) (lf 14027448523) (lf 14027448523)) (lf 13577312605488510795824) (lf 1117015862219309152))) (node (node (node (lf 109960827576454) (lf 7517061144) (lf 109960827576454) (lf 109960827576454)) (node (lf 1107989974220062870) (lf 136347495776346) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769429) (lf 8191246172719034187814) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 10403111059) (lf 900814490990870572) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289283) (lf 7969732104954111623176) (lf 117111747289283) (lf 117111747289283)) (lf 141302345490649) (lf 3391851)) (node (node (lf 14966841503) (lf 1116992771199942710) (lf 14966841503) (lf 14966841503)) (node (lf 972888033719779464) (lf 1071957875780075532) (lf 972888033719779464) (lf 972888033719779464)) (lf 8121098341) (lf 900825487650652224)) (node (node (lf 33538393350187) (lf 1026930673720262728) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192781) (lf 7010555469509138186272) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495) (lf 1116978477548142616)))) (node (node (node (node (lf 1335429) (lf 1035933474257109016) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 1008918474234003532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229187940496) (lf 7969741127546529169444) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 761917)) (node (node (lf 6346382602072256233604) (lf 8412616103305648078876) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819292319) (lf 792710508083281932) (lf 12819292319) (lf 12819292319)) (node (lf 136904298930377) (lf 7969849220534656024624) (lf 136904298930377) (lf 136904298930377)) (lf 3178821)) (node (node (lf 48930482233353) (lf 1116987273641672748) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736542807803314182) (lf 7969786148149640167432) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15504023779) (lf 3219847)) (node (node (lf 1008894837821505680) (lf 9150539929242110165056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724082885) (lf 7010510428015306260502) (lf 114912724082885) (lf 114912724082885)) (lf 7584194661) (lf 1026930675263766600))) (node (node (node (lf 2483134469) (lf 1026932871938015256) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 1117009263874228308) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510599237829) (lf 7674728330355460833316) (lf 121510599237829) (lf 121510599237829)) (lf 3252619)) (node (node (lf 1695903) (lf 1116978477548650524) (lf 1695903) (lf 1695903)) (node (lf 1153027620231119024) (lf 828744803935240200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 891820490707484740) (lf 6241755165) (lf 6241755165)) (lf 3244369)) (node (node (lf 10805813403) (lf 9150449851752004452406) (lf 10805813403) (lf 10805813403)) (node (lf 5436416071) (lf 7674737322161552801800) (lf 5436416071) (lf 5436416071)) (lf 1062975421309026468) (lf 100064618266648)) (node (node (lf 125905692565667) (lf 1035933474525855808) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 7674728322658879438870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449960527) (lf 116557293158484))) (node (node (node (lf 581639) (lf 1026943867054456856) (lf 581639) (lf 581639)) (node (lf 11437512784544503480342) (lf 1035951066443415642) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716423) (lf 909828290939273254) (lf 16577716423) (lf 16577716423)) (lf 3211535)) (node (node (lf 14026940557) (lf 7379562415175108132908) (lf 14026940557) (lf 14026940557)) (node (lf 15235375299) (lf 7969714090555602108424) (lf 15235375299) (lf 15235375299)) (node (lf 53332690051105) (lf 8191246189211708604484) (lf 53332690051105) (lf 53332690051105)) (lf 3490139)) (node (node (lf 4228112407) (lf 100063075057718) (lf 4228112407) (lf 4228112407)) (node (lf 119310502125765) (lf 7010501415318493364236) (lf 119310502125765) (lf 119310502125765)) (lf 1108016365720617126) (lf 1116978478823964700)) (node (node (lf 3288653833) (lf 1026930672914874440) (lf 3288653833) (lf 3288653833)) (node (lf 13893198023) (lf 6125057710773940551712) (lf 13893198023) (lf 13893198023)) (lf 974899) (lf 136348502524010))) (node (node (node (lf 352267) (lf 7379472334386467536924) (lf 352267) (lf 352267)) (node (lf 16711688377) (lf 9150612004428334268512) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865689) (lf 8781587019075087368230) (lf 66526426865689) (lf 66526426865689)) (lf 3522845)) (node (node (lf 1745043) (lf 8265060173910305767468) (lf 1745043) (lf 1745043)) (node (lf 125907840344261) (lf 6494001586253917896712) (lf 125907840344261) (lf 125907840344261)) (lf 123709890961617) (lf 3539307)) (node (node (lf 35736342732825) (lf 8412616123096857378880) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979623499) (lf 7453376395475658784780) (lf 58829979623499) (lf 58829979623499)) (lf 991333) (lf 1026926277485690944)) (node (node (lf 90673421238059478307651620) (lf 9150620998433449492552) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 101553901283135817486237712) (lf 882806692772347936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130791) (lf 94564040146968)))) (node (node (node (node (lf 1335431) (lf 918844280247222296) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 9150611993433217990732) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 828759099465662500) (lf 1745107) (lf 1745107)) (lf 1941725)) (node (node (lf 7527046286980775231620) (lf 8265060165114212745244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1441187619047702576) (lf 101166881873968) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625000986) (lf 7969885249331675054128) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162439)) (node (node (lf 10404098780955983101962) (lf 1008900882047959084) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 127007083520195) (lf 891813890416492552) (lf 127007083520195) (lf 127007083520195)) (lf 15504007331) (lf 3441021)) (node (node (lf 1008911880453062800) (lf 105560230543424) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 121509793849541) (lf 7010555464011580047382) (lf 121509793849541) (lf 121509793849541)) (lf 7315693613) (lf 109960491778120))) (node (node (node (lf 1122437) (lf 1117004865827602456) (lf 1122437) (lf 1122437)) (node (lf 7583834161) (lf 1008922872280514644) (lf 7583834161) (lf 7583834161)) (node (lf 14967054547) (lf 7969930278730879074340) (lf 14967054547) (lf 14967054547)) (lf 3383707)) (node (node (lf 2214731789) (lf 1008892085954936860) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 7969669054559328321544) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 1071964475802632260) (lf 14832804045) (lf 14832804045)) (lf 3391829)) (node (node (lf 10805813389) (lf 900819988146356278) (lf 10805813389) (lf 10805813389)) (node (lf 4899528713) (lf 7969903241739952013320) (lf 4899528713) (lf 4899528713)) (lf 7449927719) (lf 116557292929048)) (node (node (lf 125905692565637) (lf 1116998268758081600) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 8781559988681230073878) (lf 6376005711) (lf 6376005711)) (lf 1958118) (lf 126452897726554))) (node (node (node (lf 1630343) (lf 1117015860944044056) (lf 1630343) (lf 1630343)) (node (lf 101717107859607) (lf 1035953265466703962) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621060294) (lf 1071957877524906022) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162391)) (node (node (lf 11879587985) (lf 8412580083304722071596) (lf 11879587985) (lf 11879587985)) (node (lf 55530505183301) (lf 6272631650169745866760) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 8191327254005001420868) (lf 53332287299617) (lf 53332287299617)) (lf 3440993)) (node (node (lf 10805829783) (lf 1008906379606097974) (lf 10805829783) (lf 10805829783)) (node (lf 119310502125705) (lf 828759097855049740) (lf 119310502125705) (lf 119310502125705)) (lf 6913040457) (lf 1116987274916986924)) (node (node (lf 401445) (lf 1117002666804461640) (lf 401445) (lf 401445)) (node (lf 16040714439) (lf 7969732118148251156512) (lf 16040714439) (lf 16040714439)) (lf 2023635) (lf 774704900767711256))) (node (node (node (lf 1400971) (lf 9150359765465805717532) (lf 1400971) (lf 1400971)) (node (lf 1556634) (lf 1117015860944126048) (lf 1556634) (lf 1556634)) (node (lf 66526426767385) (lf 7305766430581369323562) (lf 66526426767385) (lf 66526426767385)) (lf 3326241)) (node (node (lf 1745029) (lf 9150503889449974857772) (lf 1745029) (lf 1745029)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (lf 123709622460577) (lf 3457393)) (node (node (lf 53330676293657) (lf 9150485886046581620800) (lf 53330676293657) (lf 53330676293657)) (node (lf 927853687049044106) (lf 6493974572352735019030) (lf 927853687049044106) (lf 927853687049044106)) (lf 925769) (lf 105562445316160)) (node (node (lf 97318390292645) (lf 954875277229064268) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 972878685319921696) (lf 114912858317001) (lf 114912858317001)) (lf 16577781943) (lf 94565516541976))))))
set_option maxRecDepth 524288 in
private def p27017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19a2373c70f0dcd1b8e38e871a8d031c7434046738e3a19ca364c7070d911aa638a8df28d2b1c5435446938d2a1a4a342c6950d0919de34a86768dc31b8c37046d78dc61b5a362c6e30d891ac637186b08ceb1b8c33a46ed8e021bca357c7010d5d1ba638086e88d9b1ca437646898d121b3235dc6890d751a76344869c8db31be436c46cb8df21b2a33ec6f90cf9003e38b800e8d331c5c34c46198e4a1862390c7230c311c6e38d86188e331c6430c471f8e42186231ac71f0c31003e31a800e8c7b17e431e4d2d81c234b204fc07b013d026e03d809a839301740e4438181020e021c2c0810709073602e81cc839701740e541cf80ba073a0f4c07f03d10ca602f8328821f016c087406f80b201ba04cc07b0131025e03d8096813b01ec04e406b80b201aa67bc07d19ed04ae03e812a9c5f045c0c24e2d82be368a341c7010d0538ae1d68d249c53034c03d8099012e065c71281949c4f18c46814d3f891e34fa712c6311a09388e00e802b065138860b184f1032d19b638a866c9c3f037c1234e1d82be02e270dc1a3038536b619184648cb701646d640a58cb602926e0c03d00b2370270cc0411a69385e0718e1587a602e2709cdbb0115384602d8dac80e3010c0384e0f89e21192706c69f0c810f7e1ef85c28caf029435586569c171a84355c7170d551a8e03f80b8870702041c1465981be065a32ac0a50caa196438a87070c821a8c031800706250e1e04083869c130d141fa4e079b8e061a31bc15300ea18da702c0ad048d1bbe377871d0e56189231bc0e704a218da701c0ad04913806018808a9bff1acc1fb4dfd87b6170a6fdc0d30171197632e80a49bf310e424c410580a604440824df78156091a233c4dd08cd37d632286b69be719540524df180a600d41a580629bdf13741fd4ded81560922338c6630ce11a6e383869a8d4f1a243534dbb9b7602926f5c6570149369e0528da7023d119e05283fb08ce19526f4cddd0549379e322864e9bcb0a1411c82a49bc7198c33d4d9180b200fc6c84dd780b2375a6f0c0df0491377e35d86890ca536fe03d80d5041636fa6eec70d0d1d18e631c86ba9bb702ac0598dac8c0b179420d8477094e181220bc41709c5376639586d18e3a1b42386c70f0e191afe38e86be9baf036c6d64dd583220aea6cac0d31b29374e1ea85c29ba30f842e14dcf87aa02e26e6c3e109a5019e02c80671b9702b42e14d9b80b605ac6cd4dc9816e170a6e3c67b0c8b1c1c3224da380b6368a6e2c05b02d6096c6d14dc380aa04126e0c0d100cd18de02a863680d300fc034464d8e2e1932685c6290e4f186468587269b7f011c04b4dbd83220af26ddc6550e2a192a6dcc6a70c73029431c865c9b6f19640524db5814a0c5432c8db38e0e1a8a6d8c13f032936be43585b510dd36b601f80669b5702041e780b88cc71c1c3314637814a196431b86630211365603d813f1b29197e38a865e9b531a7c33c4d578096355a337c7170cdd1a7e38a869e9b4f19bc38b86569b4b19e40c24da381d2043a6d0c65f0e2a19026a0c0811a81367e3958d9d8e3a1bba6cdc25b021d366606a82469b2f0d940364d95808a025a6c9c05d03460722036c05900d91bfe02e81a3039518ee31d86fe9a33010c68c4d9181b2019a6c7c2f51b1b12fc21e463d891218320d5c1ab0bc5181621686c50c0a18f43884d8b896205e4271463f8e1218fc3938d898bda18a26c3c5fb04e618326c2c5fb0c5e09d43064d8382fe1fea6c0cd43005d35fe3458d7d8c7e1c9c6bb4d7b847e24926bcc1a5008e070a6bbc5f50c5135d634586878e521a1a6b9c4e11ae31afc38e86dc9adf179430246c18e1e1b02335c11b0c7a19aa6b6c6bd0d9f1ca43674d6b8322143a6b4c5e3005200ac2904d67897e168c17f83ae9acb18b43044d6389c2105e386870f0dbd103620680ad082d35862988d5f8c3e10f212ac5f5051a09526aec01500560c1a6adc2831ab301fc0d281e89aaf016406d80669aab187425c8199032e058415b437f859e0dfa6a9c08107ae0b3c1c34d519aa22d0419b8b389aa30d3419d8b369a9f02ac05684d29a9b02b405b81969a97017c2fe832880d3016406c80688003001c0028001077a0cd418981051a931a94332c6f90cc9351e05880b5005d351630c86e70e1e1c7a6a1c1a70bc535061ec83869a7f17e43044d3d87c202e269dc4bb076934e62ee85e108c5184631786109a6f17dc30744e5898e139269ac0d91a6701640334d3181d204020cfc4bb077106660cf80ab033134be2d386209a5b13d4695c3d3082934a606f82b10491349e1fa869f08cf1c54359437f81020f5c1bf446188ce177c2304d258a0613ec3104d2389e613ac3104d2188c611842fe8d1e9a2f02041648d169a3f0f4402f8355058e0ca268ec16309ea346e1e984d29a33016406e836300d1345e1cb83cf06fd345621284271a220932689c619053e1c6c38e868c9a2307040dc802e96e717c423e860496972d2c0898b729a1f130c3104d0d89520ddc2c9849d0c321b3c685c7290e3134260fb8d078c321a0c38087209a0b169c681c4bb0c4134062548377094533fe252849e99fb100c20580b899f71c2467cc7290e4d33de078812a99eb17842ef81c90aa933ce2f285f10c0933c64ca8285121133be143828911c521f6448828510f9108e2108423005d) (q (ReplayFast.packedGroup 6 0x16c1364fab8b4a14e27d4c5170aa93e9e05a80a908293e9632386a506720c4c00380629f470b0419783129b2f010c6cb4fa19a8e0ca27cfc0b7015a06727cec3a31f370b241c04f998356072238ec1510e393e5e154827c9f2b109416b85e29f270134184830d08720dc27c8c48b0a0a095c67e4f8f8dda1b527c6c5a107253e2e20f8f898c02178a7c3c03f00d93e1625e850a9f07058435146ef8b1e131c7c185d90baa1bbc2c24f83898e163c7788f789f03187c7bfc145008a026a7bec5170a613dee300845e9ef31294263849c9eef16bc78485130dca1b342c24f758b4e025410b4f7385da0bf40174f718b3e0a140d9823903f93dbe65f8b250666331a7b6c5f91ec93dae57c8c53066631522c1cc4318ae160c62f4f698c5e34fa7b3c5f71ecb18bc3054f63891e3b3a5a6cf6316a20e2c5a64f63871a0e3c5db4f618162029c20a4f5f8ce2138a246c48d1d9d387e70f82b89ebb10142874f5b99f2189a7acc4c307693d5e3858f558d7e10b27a9c07b00fe3cde2d28f369ea3124421e4f4980f601f47a44dad8bfa36b263dcc7b03ea2d727a7c6190cee04ca7a6ce930c6907b60f981ed16c13d2e5ab81f118413d2625e819102893d1e31a870d1d453d161bb85849e870ddc24e4f4188e23cfe20d842c8027008c00981009e7b0ddc2c54f3b8c3e051279cc217014e092279bc1bd04313cd674f85868e4f1c9c3134f338e3e18ec2e74f31882a0ed2797c4c7093d379e01880631bce1be2796c023015e043a795c0a7048d3ca620d8ea59d4a18d2762cec508553c9e0d481ca9e4b16542da86e30e563c6a791c1ad0bc53c862f181ad05053c7e36886dd09c53c7606a820101353c6e2f986269e33058405c4f1781be3c560b180b89e270f442084f1180563bec21181009e1f15d42b789f49e1b158c2b4855d13dd3c2e14282a084af016c12b4f098a2614a23d5c04f1c811e1e784878705c21eaa784c2e305ba1e5a781cf0304f13c1e142823d1a253c1636086f09e0705847814e7d9cfa0c4a781c5f9033a35962468d648baf120c344864884af017c230425384a6175c12b4f0180620e340444eff89360de2338c6e10e41047e0a8811f0ce2370a77ec04f005d3bee28e8ef98bfe178a769c3cb0a7a0c521ebc3d71da53bde2c38ef585163bce0f2827c9de31b5c39886d50dda16bc2c28eef8ba61892776c48509160c1a775c0d501353ba615c81410c413b9e148827c9dc73b8c15e4ee587c21712771ce170a1d3b8627186e10e613b7e25c8e8e9dbb12e421e4edb8b5e189a76cc43d0bc214c276bcd5b04993b5606b84129da70b3c1944ed184ee3b3e2fc860c9d9b1694310430f9d8a10c2182c30500320c3a765c0d701353b2602483a305920c1a763c6090bba14ca762c6c50e413b0e31686209d83106c2174ebf898e12942714eb78b1e3ada2c4c5950e321b342c44ebd8c0211a275dc5e10a6614c402782cb060d3ae617f85369d6f16bc2c44eb58c62064415c4eb3851609fa33ac6750e413ac636e84e09d5f0bec6b04ead8a3600ba755c4c709413aa636287111add3a9e20d86d31d4b1b042164ea38bda35ba36fc6dd0dbe1afc386842d0baa35ba750c51b0a3200ba74fc6cd0e313a761f284e09d3711bc21644a3894e128a6eecddd05413a660c7818b01713a5e11e81f89d2b1b4c749c70d1add3a46289858a9d1f18c431044a38836128a746c079078e1aa26fdc07b1bf53a2e02480989d130e0c1c382c9033d3a1e32686a09c2b058c0708e149d0b03041c7803901153a0e0608e81871e00e438a4e7f806a0ccc18a8e7d9c1a018a64ccc9b193e0d2464c4c9b86660cf464d403d807a0262286c5a7076d141e286861d0a0d39ee0b2810e9cf3030c01c8391011539de27e86209ceb0d9c0374e7381c6091a2a5c5450a96178a738c5210bc539be202806a9cdb098c735c2d305a2178a6cacd95027e01141078e6a9b4f01dc1138da69cd7050c69281991cd30ad43104e6787a20ca2732c41f087938261078e089cc70acc3104e6186be01aa72fc0e3049139761df86a89cb703541244e5989ea067272bc031068a0e4472ac0631ca7379c0444e5182da043a70ec05b1c39393e1ae806a9c9b0ab46f04e4b897e1882724c2930171385e0b78e169c8f05bc69e4d8f890e107c6c74e4589be0fd2721c2c106253906392830a9c7f12a46894e3d8722022271dc4df030938e632f8dc29c6f0f4420743ab842218820a1c0d702860eac04c4e35858e0c1a719cd430385378e26d81851bc6370a6d2c6a91b4937fe3548dfe9c630b1c1944e2b808234ca714c2c10629384e04c8e2b033538261d6809a9c0305ac6d14df38d2618626a2cd450a5137be2d18d0e9aab035c1d4809a99df0b1c185487d8c321ca634982a08e4b0b3416585e28e470554354471d81ce042238dc045027e38a238bc60104d11c560398e128e1f03247044707877e37ba31bc2290c6d1c062608d54820b052c08246f980e63802031c05300c514a62f38528823f01d408f408b80e6022a090c0750241048e03a8122862f015c18b431580ae0c52043c073010d0dee03c837a8627015c189431b80ae0c6a18cc0570631042602a8108820f0154083437980f20de2044c07301110236039808c886317a4218442f8bd210ba216c5e9085910ae2f4842a8de733bc43e46698e1e) (ReplayFast.packedGroup 6 0x329261acfcf19d92cfe02e8b3f06720cf40eb8c7909e631ca59fc05f00ba075c63784f31ac92c561258c3a955b1d5402f8059155a354257ac1d116292b7e010801119892b5e0108011087612ec1834aad8eaa017c02c8aad163e0cec5914aad865602d4054841107ce1d5412b8c3504960e2427a84f309d60cac054805f00b60164028801f18722ce455f8ad715de2cc40a5803b0c422ef42d383ad167e091c0f48aad07862c5c57a80bf15be1c5261cc24b09e613ac61c8d2300b2017c574805d15fe02a42d3824703a22c4261cc0a900ba01641978afd15ce18842d3824703a22c3a61bc1130296061a57ac05d00b2087c10e8af4986b0e9c1f387551a46095a56fc1f103ea2b7a5a1c02100220e9421d830696771884599c3a708211d561f3832b00be016401080110eaa2d0c27684fd16760cc47688b32968b07c438a4b4387ce1d545a18c348f6710e47d347a98f0e1ea416f87b296870cac02c802100220cdc1988b2f168610e41838fa709de2d1261ac75507ce0cac02f80590042004459b8b3b09de0d0c7688b2c980f129c79f475587ce30d42428754977b02d4054839b08211d56199834505b60cac05a80a900be016c3aa84ed09fe13dc27e8bbd180e044439f862105c210442d187488eab017c02e875518d6092c0e98c38986b0f9c61e84ef09da0cac02f8021002230d47688b7f197530d61f38c3d09da13bc27484850656017c02e824b0c423e9c61b833918ca074c61a4c3780ba319c0e98c369f4f0084008830b0b460c1a768c439198b0c2c7d88306987b017c02e833f198a31bc12581d318790f9e1f387390f9a15ec3e54d6580be01746368fd518d52b161a8835319c90fce2fc8d6487cf13541f983e7065602d4054805f00b22b1420a8b36958b0fcc19580b5015210545624c3f8a2e14ca5f4c5e10bba11925a2c01d00223eba562c3e70e7202d402e805916022b145a0847917d21f4c2a185c516892b1602c83e706561ce46fc855786622cba1f9c3e706560fcc2ab8ac506661ce46fc80b50152017420a81d318cd2b1605a80a900be017420a81d318d5155e1958ac507ce155c199824b016a02a402f84151871155e1f9832b0e7237e41f3855704962b122abc0b50152105461b43f387e60cf456283e7065602d4054805d082a31cc12581d3187d0fce39c83f307ce0cac05a80a900be155a5f4c47908da1ee4593c5fd1fa5155e20a8ce48aa7155c2ee8552958b0f9c59383e7065602d40548ac500be0f9c19580b501520cf420a8cc0964f0cac39c805f093210e47d38754958b1054666475599821d161998cba87cf0cac39c805f00b20cdc1f38b1f069e2dfc6fc8cc287cf0d441f346378bda18921f3c73907ce0fce23c847b0e9d0f9e02f833700b2017457f805b15760f9c1f980b301521d145698197033a0aa45938637026e2b123a2c32b0e72017c19b8059167212641f8874502f203f43aa4bdf8b4e02541dc4793858a0de23b0cb7f163d1ce656c873908d62fa45ef848f09122df43b08ed10f263f0c3c58f650db633e47e58d769da30d447688fb980be016419b8b1e9da3092c02f805d00b20cdc57481d515fd1d8605980a9033a1d8c3b083511da13d9625684e29da3017c02c833715a53a1e01a806305ce1a643214bdf8e722fa424787450e752dfe19c8345196d2d1e743808884eb17ec13a8f6495b317e413b8f649597074c0eb8bdf0562309a39ccccf15961ce402e81db18f12b2e39c8059199e2d1a3a2c74507e21d3239cc739155f18bc76847398e722abc0eb8be9069e0f9402f805915962b6408a83710e752df62fd82731f592b6605980a9033a016c1248b7e9597137c08b8744955f2fa41f280b30152017c02d8059033a2b2c55d8aaf066a0dc47e14acb97d202cc0548059033a2b2c3a284df199e2b62565c0b30152067439c80591f72044c1258ac703a20924565473997d202cc054805d00b601640ce873916fa2acc0898ac896fb017402d8115022e2df239cc0a9049202cc0ce805d0e721d143a684df047e2f827ebc23f054939fe1608e7e9fab017c02e8059066a0d3c57f4be783a2074c58b4bdf80b601645c78aef02222f7a5cdc05d00b601645818b9b02222f9a7e9c05f00b6107c2324fd18f6a07143b24fcf9cbe32aa650ce5f19412fa65f48fcd999e095a7dcc0b30152016c7dc8fcf022a045c7e68b809f9f3ee405980a900b62ec40888fcd17fd3ee605980a91f723f36308819c9f733ee402d8059156f2c8c0898ab697d3333c5f44fb980b22b32667c0b50166134a5f4c48f199e123c7dc8059016a02a47e68be9082a2d0a5f4c2771f9e04445f44fcf80be016c5de8b87067e3f0a7e6c0b3015209dc0ce4ccf9f4e333a7e5c28d0edd3f2605a805f00ba17dc2e185569f733f247e58f6d0e6e1d142358739051a35dc39884890dc23ee439f4fcb80ba016c2fd826c9f931d142358fc904e61cda7e4c2770e720a346bb87310dc213847e4823f0e993f2630b8fc704ee1ce27e3c28d1aee3f1614f87698d261cca3b0c76902fe1d827e1c7930e7605fc3b74fbd9f7a2b240ec8aca9f8302a41244fbf9f7a2b240ea8ac69f7b076c0f18be097d3017402c8be903b62b627ddc1ff04853ee625684e09f6f30540ed8aec9f6b075c0e98c1e9f6706f41264fb1803a00442d18faf8c42130c0804fad80ba))) (q (q (ReplayFast.packedGroup 6 0xee2717ce2f11151fae0bd87ea9fe315bc2b889fa9fdf01443d2476f80a21dba7f6c28d1bb93fae08e81449fd3101c05c4fdf80423f7a7f3c5e10a9d3f96212802e9bd337a46b74e918b223a427f1c5f5051a189a7f0c12502893f7e05a83869d371c2c35f8e9a9fbb1b143754fdb835a06942994e958bda11bc74a8f4a9fb317842ee845e9fab0bdc7be4fcf84d63f2e0b280ef02553f0e07084149e0b3c142164fc19f2a0e1a7dcc2db085d3ec608e827e9f4b3e945274faf8bf2123c22f4fa78bee153a4dbc9bd0b6226da7d2c5b114913e162d785b513e93dee699836a9eef16bc2da8a789ea316bc2da8a4a9e97106c7bc4f41805e3c3e21385e29e1b106c2518f099ada10aa75ec42702163af2781ca7f098e29ba36dc6cf0db53aa675484309de3145c2fb85508c7f18fc6b74ed1834a14da4f9c9f313f13aae20284970a090be617c83b89d3f3adc2d786ed0e5e189a6eecddd19e506fe0df85369cf716c478d4e778b2e186272bc58f151538f675b858f1d3d38be0bc88148ea701443a94e0980a21e2a6f1c17b026136c60bd89c09b4f05740cd4d658d9a3ada6a8ca930b2e2a22694c14f1bc533ee0a98da6966b032459a4aa987922aa2676c0c91f4933ae2c88f7683db07b47a54ce7818a38ba61ac59118692b5e01b8ad699bf129c7a046ef8b5e1bba66cc58f1de1335e2ae8f0e999b030c71e411f81ce047a662c4a51d5532860618e568e0f033438344e5894a139264fc4b91ea10de61dd837895a305a45684c9b82d204aa5efc4c317bd32662c88f0899070a346bb4c6d81de39ea634c0d71c111be605e86f896e717945b9448d8c5a1232611c16919ed050e022814295d731a457581d7184531a60e881d31625319e0c88f8483f3341c0fc4c659ef638b232ac4870879002e32a8003001639f261ec1a3039930ee1548f0298730b0418b45c787b6171a61ac2e31e11300e6018c350b32165c50d4c3598062a1c2ce8a269807163c2c98591143915962b885650af62a124f9c5b10b5e27ca5dec5ff0a2e153a4fbc57d0ace27da562cac51aa12ee606d824896eb0a0c0ff8d5a958b0cfc5624b458afe15f44f84b438ab615c42b789f6967f27c478689ea966b0d3c26f83fa807b034401e4b25807e34c258fc1a503852c562f187251617147c017437985860e2c1bc4b09835207a256fc15f01a636c2569c03b0686149c1734ad187b2134a561c5fd0a9d2aee0b5829895570d041c8803901860ef41608fa30d4236cc34c86b705ca11c41fa4aa980ea015c0aa8db91f451ece16083bd1cf2193c6d983128e3702d42e14715894e106c21546918c4a33ec6b74671847e061a32ec67109cd18e623285e10aa9155e15284e709fb1b8434844f789fa13dc310454382b2370a275c23d050a0a9221bc34b0f650f9e326808686370e3c0444051865602d40548051082a10dc31c822580be016410fc557165a0d0c59b40518c7210dc27583e70166017c02d805900a2007c56f82250636150c5968ad3157613fc0ac8b370e360efc555803901860e446948b11043e1c540f581f103d22c2a2a1c05906622b4427f85568637089431c843709d6017c02c8b1f163a2b3419684ff1641089656f8639086e13ac1f3832b00be01640a78b15163e2c741e4832d05822c8427b831b044a2d0c55442258ca602d4054805900a201cc05f80390cba08a4112841116362c241c48089025e09ec561431b80b2017c58f83c9016a1a9c18d853b0a8617145924b1595be18e421b84eb07ce017c02c8b15167e2cd45964b4389fa2d0a59ac05f00b20cac1a18b3709fa2cd45558b439686188259ac05900be0d0c59b84fd029e0cac05f80390c4202d4054805f00b2014400f84110712169c1cd81e9166a2c2c1e282250e2a07c41238b10968702d405483ad08212cfe56f8639086e0164125833103aa2b9a59dc05f00ba2cce2fe8554962b007400884b9097a04022abc3370aad1ea619587a895bf18e421b805f00ba016457f833115f918e61a5863895af07d404547b386a2334a31cc05f086e0cfc02e81db18c90fe631c83f8886f10dc27583e7098a0cac010801108721ecc185824b0a662ab602f805b0bc217742344437955a0cac21b84eb016a02a420a8b331ced2ab602c8aad15ae0cfc5904ad7955a0ce47dc4aad80be330402c805f0eab0d4458f4437865613ac21b861d15bd13ce2798b1f069232da279c33d065e2c72275c3e7098a095a1f3c32b07ce1d5455684f3162a0ce4199833d09d62cec56b8ccd1a52143a56bc32b06720ccc19e84eb09e602d40548c35082113ae56b8cdf09d6337259dcaad162a0f9c3aa84f316760cf4199832b016a02a402e805b00a2007c3108b3319be2ee46348c9b09ea2ef4063821f1806104466c814b0712169c1d683c303d22dd45a18c8296770cf419c805d18e6075c6524b158eaa2ab458a805f15892c56556875500be2cec02e8c6d1986074c58a4b33816a02a45994b3b955a0d241f38755167613ac279832b016a02a402f8411167e2d1464c8c359a5e091a5a2c05f00ba075c6324b4380622d1259fc0a9065602d420883e70eaa2ab459d84eb09e60e9c3104b3b89e60cac05a80a900be33ac1a4834f19ae339c5a18b3a89e7017c3188b3f186a30e42798ca09873017c7e08c9d069e327a61ac63106720cf461a84f31f82) (ReplayFast.packedGroup 6 0x16042be89dca0bb10ac7ef89df0afe29c26b2c4250bc51ab61e78382885703f421586ad1aca1cb4829857b0f6e3622829c57d13a51ab63568d649f1b15f451f4d658b0215f44f346ad8b0203f439690b7138510ae7ef842b0d5a1b6e3e68d888d5b03f435682250afe294a112c5a304491ab63d28d8888573f7c07e8a0120ba10ac50c892113d2290416e85e915020ddc1f685af1c7a414c7c685cf0d5a07bc6b2442ba0ba03e483980fd085628244ea9079023a049c36d442ba0ba420c215846d1eaa1b72215c4c7210611b421584e107e228aa841c9c920c627f2749d02d1e5d36262d19083024e03e4839907f0a6214cc1788d108e5b131c25685ed08de3a4c369872d1b123cba112c46d098e12b407c90732106047479786d30da21b0436e871509c20b6c1a283e50a62089483f4d739ae628a27aac41b1ea91b6e263837707d6409436d8479216a2932860ccf920c142fe4ed857b14d942d628b85fd1676178c21290b4a1670a1485950b1827a18827efcad92162130c2d18f311fbe0bc47ed50b38b5e08f47994fdb8b463f6c13e828302ce049c85c824d1d5a09cc00f90b2a17306e485c8d10a17b1b3c24f50b195b242c285dc17f1ebd34361428d0ca16303e407e9079024a049c8399071216242d400f90b996fa42ca85bc3770dde274a85ac3071a2214d2858c425216142ce0f4829904f942c62fc90710bc535ce16e83eb08da35cc38a50af8da61b0438a47038dc21c0a856c58b146942ae1f783eb13a541e683c903b1ab6005c01683070a6942a62d78fe29fbf0c0426185a31fbe41fc29850a79612429612c827ca1470a6413f50a185fa14d284fc23b11ed427683c8d5b2076420c29a8017005a186c69f8306a137145c7be85331d763dcc19181a30aa9414e37e86fb1b3a33e475b8ef520a542662d785f50c49425e1ec8380a1230c8c2d58ac2a11f145c848508986460dc277bd05d0e421b5c797811d211223fc82e87190d9a3bdc8478a24a12b186c29c50938a2e14d2848c3231585423e83c83230bfa155458482829def3c942da85151ded404e0bf82a49403404c500442b88360ddc23682dd07d610ac1c986af0d85423611e82a49ac7358c6b7508ba11616842c98906a11728142ca88f2a1130ddc7a54cff883633fa843c41b1a01421600b802d060d280650084af094a27fa500ca01095228b26b6cd6d1e5d420e83c8d5b0a65420628b8ef89d2b0ddc74a5059a0b2164c2ca88f49e5f106c7974a15942a164c2ca88f6942b28542d0891ca0ff146c28c906ea0f741ec83a447388de11cc23b8824a0fb354c22f43018986168c00c809306023fca83dc47108ea27a2838c127024a01f428d85191a8e41c483750798a3640ea83bc239053d41d642f882f08da212a798c07b0102029c0588f308e77014439d4f0d894e3c327edcfdb03d141ce03e802520753f7e05480b51fbe10541d745ad8a2a16b42c34f4d8bca3d3236dc4a509c21b6c250507189a62ab22c5c3770b150a0603e807f050141be017906d824e40ea835c51b035d41a60ce8144a0cf2a4c11e89309fe73fcc1db4e3f923a26a411e829e94b323ec50a8a7d123a29644d4823d1c7d18de2d78636a0cb146c2f1506386ee1bba47dc8fb0b2616542c788fca0c314542da8ef71e35417e82f8a6d0b2a245282fc58f0b36244a826d04d0b2a163c499505da0ba164c2ca88fea0bb24c42d08a28a0b71754145858719fe40460f29010a0b3244c2d08a0e9f8b3f143134fa18a36145c7d050579ab614e271ec377095238f438f871903ca1bb467c827d0516414a82ac41f091210f281cc16f04fd3de62d18fd48b17129438c86cf0e3e1bb42638cc51ef204742ec85d50b16342c0f29038a0a716bc2c285d30c4d4146371904f8d1a0a92826ca930b3624c2825c4ad094a28ca513cee70522401a47dc8fb144e168449748fb8b32166c47d5049a092166c2cb8922a0932a1c2cf892e812f011404b502f9d2640ba6f1c4b11bc5411e25784a51419411628a8a84a087256414689a2a08317fc28f85e2a07f40fc52e84ab118140fe25284b1116d40f6584827c8cbb0a1432e503b83d20a0a81cc28b050140de08e8282882f105c6b75035935a12c44494f478bca3d1a819c1e7043140c62fe85e29fdb3fb445284af11813fb625b84b1143135fe6bf82a089af0a346798fed0e12135c6be502f898e1b4c3968cc51b133624816c11d1d6540ae1468d12a05308e468950038b6a400c813cd9f1e353b4676881e8915324042528902914f229c25284ab1151229e51684b1114d3f9e7f3845ea04b400c6cf9018a047167c371501b896a406a810c2851fd93b4628d8ed0a03f129c2568a58a03b0b8c762501b894e12b445750198b6a17cc312501788363b1280ac2850e41404e25384b3095a282a808c11d0501403e2fc85e29d2307947484ff79fee1baa756c5390a660c04756500d9f8a3f8a32ec17f0cb9402e2ff826ca0131a4c6f24ec58bd23b12803cb0904d140162d58fe29fff16447ff50038a2a16d42c2424381c6090a800c29104fd286e50d859f0b3a23ea50dc9230b42286a7ffc5950b2623e20fdcd0703f53ff645684b714113fee0bd887c9ff30a341504ff78d8a10c2399c36900860dc2394c7290e65319663284609feb0f3c20a485782f605dc42b45598bfa15627f9c387079e)) (q (ReplayFast.packedGroup 6 0x1ff611289470ae6139426380fd0ffa1ffc4718a0512111ff6112894701fa15cc27284c7094a179c3fe89bd10de33c4527480b88e23d7a3fec225128e03f42b984e5098e12942f387fd050a1d6c37186c50dae1cac64188491e5e04746ad824d04e6337c4054849954621223fec2250986251c07e857309ca206c4ca8851128a123c40d8471098e129436e872b09c6138480c817107ca26e4191836906e20b6c6e08feb0ff9139607e88f509c9283e25285e70dc61c6439586cf0d9a131c28985af0c56416c3124a0582fe11c47b28a018dba251635f8cde8e0b0a144a2870493ff123c307499f898e129437187190e561b3c366862b1e5e161c145901093273c144834985850a404a4c0c6e30d1a42324a3d0490b1e16542c88924928b1a4c8464913895a22a2483c5130b0d23de790903a91eb12b42528a3491e712b42528a2e90d30b8480b4851936615e44be47c188e21ff2340d04b0f8107de346868103ed211e4cd8285121d20ee1ff8fe89067128c418cf8f0b091ff68578cfe8fef0ddc1c947cf86ee0b8c38a8f0d0d8604743768e9105050c2639283088f9b3ffc50d46e58d9e1b923e0ca431326241c3e088468f9320c44c088f314061f062f38aa28f7711ac21647b188c611941ee84d28eeb09dc76b475b8b2a405237dc47b13a91976253841b1f7214da308c0b7081d17ae11c86191a261a142bdc28b1de607da273c4251a2113962f585e9146910ae3468de4844b089421584e50afa296a272c225085603f47c6842b0bda08942be860510b9089627285a3044a3f5421580fd09ce15ec536856314cd15ee3968a4f0ac62922273c5a31faa15ec2738a350ac628c2273d05f095a139a2bdc5a31faa1cb42be84fd8ad6292a272c42b01fa139427e857d14d913f6396857d149d139607e8a01085623ec27284e78afa03e48398a350f8211bc2f6907f1ade1c2c38486bf1b3a33e4830875b14d1139607e842b0e5a15f42f68a0710920ddc23e902e8857089407e84e7085629fc3e48a3d0bd236247b4891d13520a1452c828b051a09f43ba895c8857139c112842b05ee37bc2d186fb0fae3622215c4e7085629bc26380fd14a228a48258a9307de21c42388f551d6110ae07e904b044a10ac519891320b2283c2f4885114da11c41f7865d1ed2267a215c8fb044a03f426387390af610ac4838a05108e0fbc2728f69132513960bf8de509fa1392215d04b083610ac13b824d0c22356c235811d1ada10b2215c5e920e603e483f904b085611c43fe883b10320fbc69f86db0c3616c46b988688af7293c43784710855139e11280fd0af6139c4868a5d0f7628b42ca85e91b12296c500823b0f623da44cc47b1921a0a14689828b051a09f43ba895089cf15ec11284e705ee37bc2d186fb0f86362237dc62f1a19139e2bd80fd140241642738a130f8a245c51b87c301f241fc53885af07de215411d84710b9e1bf437d86bf1b3a33e48308a6b0eb717f42f18703883210b236dc23d050a3cca273c22501fa280407c907320b2139c3d7890113fe28d411d907f07de16bc2e786fd0df6367467c90611a7e285c51844e79ed217a482c85eb09ce0fbc47a88331546260a273c5af0bd2416436d88db0fee08fc238817f0b9e1c0c27346db8b5e03e483990590476173c37e86fb1b3a1b8c67c828520c234fc3b9899d0c3641fc6b945eb922a214c55189a08af708942bd85eb0db6168c6f782f70c5e415c298807d0a323f6a2f5c57b044a28542f58a190f9e1f3407c907f01fa29042f4837712422a0471e8285135a217c11d856714f617f419185e30aaa153c68a8b091bfa170c81e8f97015a37141538d33174a2fc40888b128bd7089407e907301f217ac3d8907f147e159c51d8a171a7d17ae20d80fd14021d6c31782770c16093430885eb0bee356c09b846b1eee0ae4216828b1eb61af23adc5e9142a03f45008225128a1d6c84f898511ee0a14689828b051a09f44a38775961217ec13982688eb717a407c9073142a03f471e87750eb641fc2fc8d3f0bc6186c2b384272136246a3bac0f920e603f414287750ace41fc69f89a7142f186c6b949458bd2285c4d5891f050a08e438c8d130d9e0a2c7d890868af708942bd83010b460bdc82b90710a6115ee07e8ea7128a3a9c2bd8ef7098e129437785af06ee20fc2388f550e564264312862b129217ac1458ee704e2401a77bca2b10e60ddc7a586d30d82337a753c57b1ed208922bdc2250af60bdc6f785a30c66343682b85310a7201f409381250a3242e2678c28508e242ea551c28502fe20e680486188af703f42bd8839128b28241bb86ef14a520e62bd84c7107217a42bd84a5044a1bbc1bb898b11fe0a1477b4839883617a44e089331a1a28aa2bdc4c7044a03f439c84c70af620e455186ef08d60ddc4c088f3047e0a147e38945154b17e4139860e9547131c2528aa320c620e6122883895472604479883102fe138c27e8de49073422c4ca8cf11212281c11c8377215a2a9455183d9070515ee83980f920fe17a420d842b08e241cc263857b0dde0ddc69f861b1ae6159c41c4d738bee178c213909a8af720f440d8d0d0ffd10ae252909d023a3a9c79742258856089485f8225085603f42bd858113c915ee39689d10af6293a112c42b1fbe03f452889fb14de29fc2568225098e35ca215c42b20ba) (ReplayFast.packedGroup 6 0x12cc50947bd85c22722396ca51137e28a4142901c8e0704e41da44e58812100405c42259f1e340208fc7fd023e08942728a7709af15f453a411f81fa089427287fd023e2a24521872d14c1047e07e87fd044a23cc26b8863023e1ff4112899f0f7a28bc23787028f7b1cb4263884316e61c2467c863714891c0e11287fd023e267c4878595145e259438587090d7e367467c906114be17f430981250e06131426983e107ba35dc145827d161207a40d685588e071fec11287fd145e047c4b2870b0d7e243c2ca8d9d0e1233e48308a5f0bfa184c092810f09ca1c0c20c846308d20c8c24c4703844a1ff4517811f1eae2592309c70311ed135e08f87fd044a41cc42386170c2612944c9841f13361ef442780fb0bda11f426b8d6f12a61c2c3848d9d19f241843e08a5e93271ff411288f2908f03f408f87fd044a211c48785951e8e11bc23e8842921f2414396890e908f264c42382850e5a24124cfc94f0e5a254a4c9c9910e5a266a4b2c95316e6213a491c5fd0bc623e628e8b0a91c70a2c7d8849e90a3410401747fd8aee047e07e811e8c7f17b431f47c19df64104837478193460a1448b411f844a139408f8a4714ee1f044da8a6510c6219c3c089648f83291c54489270b2a12b41428a6510a20a7e2d78a8a83ef0c8c1b4411f89ca047c2b98a8082e707dc14f411f89ca264c0b98863023e235440089170f031e0435e8cde823f139408f87858ae62a4a3c0c4c7095a33e43678e931aed047e2728993095a1e04263811f0f0a356a08fc4c7095a047c3c2c11d1e5e1b4c36b86c10e62337c406909910e5047e12684c70ff62474096827f050640ec1458d9b03ca2c240d6858b0b5616bc2da8785101a21b42fe8559136206cc47b8451023e2e423c2c4c719be1af467c8d7712e11e0627285b68b73109428e90308b6f15cc53844e385c63fdc61a4173932612b4272891d11f205cc472880108e205fc48b84c71402138a0b9c4ad09ca24742f38173137e29bc471887082e712b4272891d0bce05cc142875b0dae16dc797811d04fe0a2c81445b7895a2a8c42a425d884a3bea0b9c4ad09ca24743c287811346207426384710ffa097413f827d023a079479787c10daa1b4417086ed0dba05cc483425d89ca268c40e87fd08e2131c3c08785095a0a2c12e811d1e5e1f0436b86d105c21cc436e862b02e7138c27085af0b7216dc0b9817d1bfd0976272881d08e2106c256891d0506356c81d8923161209340d685ab0b6a09742a889ba923b167c2c8893091f3264c27288f9122e239446a84c719061cac35f8cdf100123e6272899311f224dc4b78959050a283c4b848f9895a179c47c89bf051a247247cc5e7140609f40f2899f051a23e24cfc5131346131c4cf89c09407179c14588f8936312b42638f2f1bb235da47cc4ad0bea26c414288f91a1605fc2638854936320744d18cdf098e35f435e4863852209c43008862933f16bc84c8d9f0b0d264e27289898ae6294a4c0cddf07e9257634a864a928b0b8c2184923850607944c9491d8f9226fa48dc0831ee123e61428df31e151f064d187c11039234e13c824c8dcb1b9464c47bb85c60b844e346d99fba30d2272c2250e0a139411286d911f21b64272822511a629543dd89a491a71b64272822512b6234c47cc0fd1471234e36c84e5044a24644d28a7314aa08e446947bb89ca089436c8a7312320a142ca85e9094e106c31a86c10bf609cc3dd48d3850a16542f484a72055212614685af20191b66112870501fa21242728a7d123a26a4142859f0bce28f480f86e30d1a17e436c895d04e6218c1458e3e8db324744d48285051a38fa266c0a50db21332431d03d04d121262c885e709ca089407e87051092218c48688dd123e240c2d784a70e3215c467c86cd11ce3f8c830848f11a6246c437c2731a6d218e07e85910bce218c2b989ab147e129c2bdc71f0d0606cc11c857b0f911eee3dd860e90c715cc52d4849909215cc48f4849850a15cc4d548158b5218823fdc02920d91f26142902889cb089438284e48eeb131468547058bf218bc13b80fd0eea09347b1813b01f204dc09e82bd0c4239cc0e185a9048e00b4056830b1f820ec2340cee10c51162e4838d9f0c55139611287fb09ca20543e6886f1092411c07e87c90b1617a43828a448b17162c34088628f9320dc50187c9098e05fc2f48f5e90931f3407e884914c520564238815050a23e44919063124920564d88815130d21be4d88987133620561bb86ef136513962b985e7044a1fec3e6881509ca03f42638981131221bc4a2858a9313179c3408285125e1ff4484468182fe131c252858b1ebe11c43404981907a12942f3817f0f923d7c14288fc8f9311c43e44945850a1ffa272c7fb044a1f342b984e4902b15cc3fd880b01fa26f44c489950f9e11c440d480b8ae626823fec4710f9d1fee11289470ffa1fec4d98a63124a131c252828501fa2194522817f0bd2202a3fdc7fd044a251c07e88f3102a212438285e90ff6248c43188e3898e33c23fdc4c70b5e21441428a050ff5214626385e90dc6267c3958eee8e0b17e44828843148608f414284c702fe16bc38285cf07e22734247860f04e63f1c4a7484991e6243c4278a2f050a05fc2f48980902b26c446f899b102a26442d784c708e215fc4bb848f048a08ec6558dd11959)))) (q (q (ReplayFast.packedGroup 6 0x32b45498599145132b62c78593145532662638d76815f01f403d80ae97e301ec04083b6974b11944b284629723042c1364b13878a126c3c94b0b8a320bcc2984a7d8a7214cc28c830694e7129c80b4a618bfe155252ec51b036e14ca52cc02f024e09fa527c6011ac9292613f81612145290e8578f4a946717f47874a3180fa01fc14140af814e02bc8344a0f8102283a517c04300d918460558610945b013c2984a1b8c9a285601c8ccc85530aa413f4a0f859200ba500c3850a320b2429b40099b86002435442d585aa0e024efcf8909cf235427349b1850a41da4b2c3dd065125160798d108ebb1a4c0bf8de48eab1d745718fb5181d0cde19b8754923714cc28c851b121f03cc01740498092355247bc0b70651113e22784430bc51d7647b875c881f0f4c2074821921e208423e89ca921f11dc23788248d2317b434846fba0f641d437d8a4091ef07740e88af891ab1804787486981ea00ba41cc1bd04351fee04a8f588ebb31147da8b0c8017015c005475b809a1c9418347058bee1552200c401188a076c586470389861432341c9f713ea15ac4fe4409847e3f1a200c1d90273078c57c4091897a3a3a00fc09110c615dc08f84bd03de11ac04886310322143c2028a1b003e1c14516401f823e12f40f7846b012218c40c885090a1e259426284050802102450d8705003e283c08e891b10d2106c253849f0dae1cc42b88a14812307bc2358683012241cc08f84bd083e180447b8fd3128902462bb8683128e07bc2359073023e12f4487875b0eba24cc48588010c0211d4478840502722354283809112ca133c05c4139823e243c48b89310b5e144c3ae90730272133c74c4139823e101430084bd0a0a186c381832108c21fec08e813910660dd469d47fb84fe356c12d824c8e07047c0c5818f097a3f04381801e8eb711ac08f890f0bce12f43ad8a51152626fc4388a6f050a11d420d84a713f61c8430c84050c0228023adc46b023e243c3ad8989107221a408f890f0bce16bc4d881710ff60f944ef84a70db51fee1428601023e243c2f384bd11aa16dc2838091098a259426787fb023a007a4d8c23d050a179c152868d0dc6129c2db483992fe11d440e437d86fa34ea3adc46b023e101448785e7097a18044c48573138229c420d84a70eb61b144d88285107128063628693211a26c60b886130a0e10bc30d84cf05b63f041d7490f8c5a361a1bece8906fa3502341c5770d05211e1cd86208ff7106c253890e803f40ec00f82828d071a0c50089b1128e03f450089890bce211c537896f152626fc25387fa90d327f423a8872908f280413c81ef01fa1a0c4238a011312047c07c846b097a09346ad81c3027604740168869061613147f9861b0a1128b6528887108ea27ea341c0fd03de11ac08f8405108e28042838989098a25948518683126225bc4df9067050a3f1a341c11d10d2239448b8933094e106c2d7868290d3179c43484a70836127c36b87310eb6270484c893690d321a44d14847908e047a50dc11f097a18c431081910a1e0e9c7324a1788ca394422f473386e21ccc6994945824a04dc09d8944932701443ac494589ca235200fc01f0d45211e0c581372145210e1d3850e8dcb1b94680481581560a623e7c5130b0907be07e81ee8f9b157c54847bd8646122c1b7472d891607da0f7c57703dd1b4e17187bc8c27122c7ae41ef823e12f40f787cd1326184c3e7893114de106c36987c10e591f3e08f81ef13261f04309899f023e1f342f38843108e0f9440a87cf11fe262c8598a2a90871f3440a87cf11fe262c42189c8908f179c24588150f9e23fc4c582850dc61c6480b872b0d9a0b6c83081f7144920562f38781142618d436089448c2707bc4c9811f0f9a12f44858a511412184c369c6311029184e4cb8285146e179c71e8a5283df2804309811f03de294454986d3080a3fc2369ca6f0836129c08f8631032212f4633850f098a10fc223848b11ee27ec08e884683df184c431811f141e246c36981ef080a26c20f7c11f123a218c48d841b094e179c36983e5080a10b436186c50dda18ec390857913fa16bc2e781ef120d1b4e20d84a7023e18c40c884bd18ce143c262843f088e122c47b811d093e1b4c36b86c10e621c5417089fd142b42644a1491b94e22854202891a942b18c40c884bd0a1e122c48d4a0f94a628542028a0e942b18c40c884bd0a1e122c507c57113a9184e48e85e71312184c49889bf14de0a142538f28940b106c25384bd023a127c25184c506ea141c09c83b08c27184c4c448d58a0e143c267861b1f8234ea309c6130ae624ca341c11d11aa3f8c39586d1093e04dc26285068c2724742f3811f0c260f942028683050a277c253841b1d8a0b8485989fc93bf29c448dc57113bd1a0e4e0857112fd184e48e85e7023e12f45078601140a0a142db84a708361d6c762871f0d8a1b5c16d86830c260474251837512360ec2507c5e7140a21a4253841b0eb61b142164869850a410c4ac8a710bea21a2502c5731381280e14285f5051a21a2500c3f3023d26c6499857111e1267e31884bd1029264e08f84bd0b523b0a4b2c1252071243e85e871890d316bc11e8fc48e53185c14687291fc5213e2fb87fc908f0b84784849e90870a1443447fd8c5a125c30447fb851a3c1a3e0c7c1094e12a450447c1946e) (q (ReplayFast.packedGroup 6 0x13472050cb909e3e1a864c0d30139431e1c383b0920f16bc4834ff78792136c1898ff7090143161e78380a1870d246e3cce71b8e41f277fc3c51dfd3f9602281449e3f03b47f24db987a21182428cefb10a12cfe75081bd21651f36075815d025515d60698099808a02622b4ca130b42245a24fc4a5098e3c7c24f4565967e15943e685750ad22a0a3e6c5651516148c2b287cc983341241e58db8981b00a400a81c280db01040364af19d4214d2564cc0d160e078460d4ac795922b1c57884dd1f6d2bc660c81db15e12b2656481e103aa2c1426e8b00a143145c85050bf8096395285ec17705421a4c25b86189c3f0c8c7d442b784e2387c15b50bb896a3a927edc3230916118247fc93312420fbc47f48459fb6211278ac08107b23c520cfc405033d2ce623f8345167142e60ae8196a16f169c20844a186ee3364250504b80ba42ba55bcab7209542d620f8fac83f70a242d08085096e07ea2d6c58f0b5942ce2d2853693630a344d85033850a3592730c1b520651fee2d387fa82b70efc0ad86a89c2703ac7094e5d807e398266bc0cd1cb92d0e6a983b0967f2cfc66b8b4313f942be0d18efca15b36cc714509f8822422c20a85a71d1d427672a81ce835706ac0e5509b808634ca61cc6a7187142361ed906e9c530ef41968e28a117104425d84149da70cfc7694dcf81c6373a2a6c5490a9a178a841c1091a923792233c14f08cd41fe1e0822d1b6d41f6062811700c541ee35d83f4a0f30cb4721507783fe091a83ac0df1c3941ce161837aa0e30ef435b8db31f45119e1df846680131adc3598663001141be02c80db017141b60a682210d513bf63928efc9d6317347585069819e17341fd431987960c62707c35900e121061ac806a9043082c02446fb9c1e11a223fc47f16620ce466e447f865a0ccc5a044738df62084239847f08f22102833c24d20bb012c080505b88ee11f451c5059889611042f1505788a2115c0d5504b97fe3a4e566811517010e7e1cf8e628feb1fd4749504985823b4a6f3c0bd1bcd3ac61c58eb08aaf0a1c2588556a08f00341894ae3a08e076c0ea8ae2a08f303c0f08af8a0830a0c0b3827c981b07540ed8af295c32b24563cbd703b62b1a564c1e103aa2b2256ed041181a2b748208c0d15c141060ef81e103aa2bda56ec1d915b921de142828710ed40f606d806ea073131c3c6502f883e40c25f8c5a3097e0bfc5f8502985f61952418c3770b2620c424e50238c3a02ba7b3c2771ecd3c1e2cd8f0697eb2fd40888bac886f0cfc21b4c0d83b6078c0f08c0ca03f36cc6f2501d8b463cc417b8bf0967b150459e501b8b86154a80cc41f090a119280bc12f0309405621c830aa02702c42e14ead8b463ab21dac3d71cce0ed2808c5a30a6140362fc8632837f169418181bea013086406a8098a00f0a2425886e29fff355c15e4ff990be0fbc41f4ff78d3e1b1a706ce0d1bc93fce0c885089fe31a7c34b4fe99a4e37927efc3a91d152d1e0618de5071a2d1a6b9c0c91ae53f762678f90908b28ec23e88449fb711bc23b88589fab03ac64d4fd383ce0a0a04fc045013d3f1e6c9824c9f8309147dcc5a5037a30fa7dac5a50a653ec606c81969f5b12fc17f843c9f2f235401743e187c23c5a7c6c16920712e1e0a8814902aa2e1a7b8c0c70196033c56a40a580a6031c10e80a49cfb130473e4ecb808e3b2a7b4c20304893d7e25c84851ebb013421e4f5b8b4614e232ac41f0ca93d66658854118a1307e60f81df03aa311260fcc1f03b2303a7abc50501c214227aac5e9096a1b8a7a3cf471e9715ac2bb857d15053d1e7998a8b0ace2a12799c5611e5315cc5484ba98af22a2a019c03300c52ade55b811702222ec25c7c24b05792ad655a811702222ea255acf2915692ac65588117171d3ca60898b1695632bbc0898ab084c3073c0e582610355021e01880869e43039c6e1412181ce0482788c0eb02553c3631083a701c61042785c2c507860c52784c03100c53c1605580b708213bde04288009de71a8c13e4e759a32143a446c0dd1ce91fa645d87e902fe223268dc16d1a3538ee0668e3a9ddf06a40e44ee181d2376c0874ed78096386a76ace030b89391619a8e449d8b0b2484b43cd879a0f042704eb988ee12d47a64eb187760fda755c4b11ebd27fe2fc89fe9d4f1a4c15148fd91fe15f447e4e89850e3fe23face890ff211bc3fa4e939216248423888009d1311f423b89029cfb108c21e4e65884e119272ac271049935066a0907c9ca3013c5074e3f873a3b5271ec05b04fe03bc0174e159c2a0f4422f4e13827604aa6ffc1ab039937f61e48fa29bcb0f0c16283129bc70d241c78e5499cf136c0a78ce69bb303bc64d42af855e18825c7c111171d1d262ae8748830703140c18dc700c5105e256846f082d1f2e02e805b0bba09b23e3c5ff1f591c6e38d87c68e0b145c02f805d0e091f1e3e3805d00be154a3e3c7cb0ace1f1a6cfc2871bc5362625d8eaa99db0ef46764703812a1c0a3e7c5910f9d241e2c8890698cf18c463348a7a036229a56bc5a31d7103060608ad694bb169452e4d7d805a3c421d9c0d71c250ec61d9861f076135ce1a2803500c535b60888ced06721994082800d000a39f26b2c5e72045355612080b89a6f12a431a4d0d809a35740804d0b847e344a678c04d060d33360c982ba995b) (ReplayFast.packedGroup 6 0x15dc5a2858113dd20de41b8ba913f920de2b98b448e3b29942638a76878f0c2c18385a3187d0d9e033806c82130e4401c832d058238a47f882e680cf010469980dd00ce3994450836880cf01040d18e651b22364c69986ff04960d7c6ab85ff00ce2ed470d81eb017602b46e083670656042426a90af106e1c742d5854f0a3a0e041e3898716a6194c6438e7916bd2d4e1e086bb0b920fea4c3c3c104464434359805516a6052c4c38bfa96a73a34354807517a90f1e02a8c8d04462ff46648cbb16da052c1e38e80930f2fdc5aa8b8517f91c760d18e65008234cc37f824b1b2617fc084835f1aae2ed470d8dc1215e07ac056832b0b8614ec2a7851d0702332c6638f0b0d42193465f8c8f1d0a2dba084c041034639946c88d931a661bfc125835f1aae17fc033810304d62ed470d853b015a029c1278dc106ce0cac02c8bbb042e1c744c3827b0b86153c28e88f901ca0424863838082132f4408490830cce30e466d49878b86331a38ecd570082068c7328d911b2634cc37f824b06be17fc0338bb51c3637040f5853b015a029c1278ddb06ce0cac02c85ab0a9e147447c8987218e0e040728b5306321a946d986650d6e1c740848bb702962f1c5e48eb117952d4e65b8b7716c6194c3338e790e3a2d4a5bbc055193a2de46708c0504460f1c0a58e8296c71aec2698b87021219843268e7916c63ac45bb4bbb8082068c6c98d330dfe2ed470d8207106e0a0a5dbc71d179a04225dac0a71b96442a5d5cbe916a12e8e11c823f12652e862f385e9148d2e1601c8b7b87760e341fa8ddf01152d465278f968ddf29dc5458a890dde2992423c057079636d21ccc399108d019e0338d93008234cc37f80a703460164074825d005d019e6c98067169f09cc4ff4b4d969a28ac50ec57714392d362be8573143d2cde2b985771455019e1258067106f010469986ff014e016441b898781d623e241bc0411a66364c37f85ff014e068c02c8f1f0bc5019e02080671b26010469986ff0bfe037405d80ad014e37046ab8e191cca0cac02c88a10a9e2d4428e88f9130e03cc41b498787122d341c08bb507222d3a450cd93008234cc37f85ff014e068c2a4831f220520de6c980411a661bfc2ff80dd017602b46e08d571c3239941958bbd0a9e09ac28e8b5116f6431c5c08381166e13545c28837114205dc4c34b858ae615dc6d84b7b8522364a5a8cb5100e62dea59bcb8119c60fd435b8db3166e1734887883d02ee228a59bcbab17462cdc5d04b7b970a2f0c5d38bbb16f62edc111805702923062857c5a7033d399602c835906ca28c46c986ff0bfe42bc5e7c0e91cc92e1e081814b170e05645e74ce3877a0f041dd8ce2a21f26cc2bb89c087cf0f9c350510d8782172c1fd510b8bfe2ef428b8e6b2205442628781630a092f360a58bcc981704546054bd182a2052c5e8510787b60e02758c0cf06863ac269ec07f1a791c8e03a8722a20b02ac05b8414a187430c69c510380b200fc7a04ffd9ffa12d425988a49a9335246944cc1867e3302880c077043a36da705c0e308291e4e3c98e0b1bc919d66cf84b10ce9247648e89270b2a2a2287fc5990e3143f624490b4a1f711bc60350f98b1e21f2861c96517d13fee7fd867a9aff0a346bf44cd80ea126c1e284cc9ff7198c6944e89883e3b72690c41f1a423b724d4c4b11ff522f61248212845305ec74442278452089c621485b8fd626a445e817710b5423642e881b02f61fb26d8ca811b62233283cc88702fe2252790c1491e413c660708f189fe700d486140a580ee0292799c5771e6539660b18e58803f148c00f41ef8a4607ba3c9c3c30f253f7e3188ff29b330ef483c4201840236626bcc2051af13d7e040908c9e1302f47844e3f879e38fa6c4c62d1b1115d609f85748f9b04dc3e64d7d883e3d7a1efc3df0aa9035e06b8fde804f009c6be50498c023e523d9c32d0f65162e2c8858a8db7166c36d44e38966138a309c4bb0c25244e26a89129f4314647d04f2f894e3cba80bc3551c6d36060258d809e4302fc80b4d2982a23c8266ac20b1b31021e0f8808699a7059c351413d82d203ac09e812a9673044c6944b3786624122596c5df04d911fe596847f067a0cd41978b2e965b2ce4596834906822cda596ccd3069e2cb259ccb3919a91d863b08cc0911f03ec07a88f8903312ec2d1840505ee0eba3f5c7eb02f205fc44747eb8fd620622abc17b0aad43de2fc84890c1143d608f8e638b4e343a1d2c3a51cc51306260865499cb05ec67250f3984611926e8c5171ba2153a7b2c17f08e23d920d7c1c7035d3a962f48ea49dc718c425e8ee31d6935ae25e8d6a9fcf17f41918fe6a17717a485d50f1864617f420f845e9fe712f47f94f1987aa3c62685c2871a15339664187691d112ce659c8ce49eaf3d5c2088504a1df43bc54885b5152543be2d785b1151d2fd65fa8b1aa1db17f42324d078e2e043a0fec289010a12dc68381fca1d7179c2f489cca02b013480a44a189521282874c5172061439e23280e9142d43960d5826ca1c72f8c5ca811115f1438677790df84fa0a0c0b38298a1bb09cc126422586ee08942c243f7877a0fda86dc47d1d451eee3dd89d305be281a86cc3bd1ad9435e0a58184a1ab0bdc7ad430f8bd20c3a869c01700520402868c029005a4214756830aa19f03e407988f8a19b))) (q (q (ReplayFast.packedGroup 6 0x8623dfc1930a1d027606a809c8017002c69e47b980162eaa3dbc00b16a11ed60058b448f5f002c6c047ad8016223a3d4c00b1e311e960058cd28f43002c771479b80162bc23cbc00b167d1e360058f148f17002c868478780163c7a3c1c00b11f11df600589228ef3002c8674773801621423b7c00b1b551db60058efc8ed7002c72847678016373a3b2c00b1d411d8e0058f408eb3002c7794753801639f23a7c00b1aa91d360058e1487c3002c1f0474b801629623a4c00b12351d060058a0e89cf002c273473f8016251239cc00b13bd1cde0058e488e6b002c43444e58016139238dc00b10751c160058b148da7002c75646a380163dca348c00b1f05009e00580268d1f002c78b468780161a8a31bc00b1bf518a60058e988c4b002c72345ef8016385a2edc00b1a2116ee0058d148173002c05c4563801633f2017c00b005d108e00584228abb002c67a42a5850e05dc1524559850e42f2177c9fd139205f417789e8893b16442cb89f888df21dc443828911ad105e0bf8826879b0efc1fa42ef87de337212bc46b0a1d09562d380950431060685589ca82fb275436989f082eb05ec41240b582ba04dc0ca40b384b23bba028c2ef1b19004600580f9121d002e005801104ee0044246805100221ce438d9039001600443178f6281530b04172405f8b46389a02ec61d0579016e3188dbc8023004423740599d9a20da00dc5931e89004600d8011090e02d4054805f00b20dbc1b882f5082500763328cec8037004438d801b003a11ac05981750302436c38586bf00b61d943b384ad1e7d016e86d87110dc21c2c35f85ed155a09543488b3b082e129475f8d63079a05f402d8cdf1fa1016e02f805d00b6016412b44178d2217b402f805d00b601643d787bf095a105c0e285bb1ac605f412bcb9d18de35b45824255898e017c02e856b16661efa0c0c7b90302131c3e141818eda17d43e18cdf0d7a33e43678629205a33fa0bac011199d02ce3a7873f0e6e33cc38586bf21f61d0200ec0111f99006e00582710edd0046005801b04e2004200dc01b0ed615f43b6401b84aa122c00d84c5001618c402f805b003a02cc2ae8be902ea1f6c3e187b90bea106c0c086130f821eb4312872b0da212741bb87d68303017c02e85ab0b6215643e9417588ee1edc2b181810f6902ce00d84f500b2017c1b8401d8036004402f8059003a17bc02e805b00b2092c7df8ab502ea2ac200ec00b00b6016415882a71736092c5658abf04a22caa00dc48b04ad004624585db00221d342b181810e950046005805b00b200740088ab70322040425c800b0c6202cc02f805900363e442f7c4f506e1176e005805b00b20074008874f156e0644080855d897240a45938f4689933efc55a811702262ac40e88ab288df01443d2857d0f41002e02e80590152092456e824b001509563a6857d0e9d08ae1de83128303017c02d8be9167505d602e80590f0500866d08d2880170084382855d00161d3c39f81750972124459390290e921d2a0bac55d00161cfc010863700be016c38d8487083e095c5f48f8901fa131439b8ce50e69002e2ae87050e9e1574010800b0e36017c02d848b17d22cec347874a80171dbc005846f09aa18dc2ae80b30152017402d8059033a1cdc5c08be3159a33cc12885ef0e25002e23786370aba06040ba873719e61c2c38486bf19f21a1c2ae8737095a008419586370166017c02c842d0bb60a646418fe309920a3412a8b1b0456002c658473b829e0612347c5630e99157602c855d0c6e008402d8ab709161c6c0bf8acd00ba076c87145ef8d26075c151455d816602a40ce802100be016424582571cb20dc2010c7050c6e017402d805900a23fbc01085ef01fa1d4c39d828702ee438c5c08e930aba1d8c1288ddc8bdf38247f780510e7611dc751870b0d7e301c3c6402180421c147f78637016602a439d819d032a03f40b880511c1211dc2ae87630bde40844c945ef85b63ecc3b985a71a4a2f7a2aec05100ba016c13387cb051617bc14287590f8e09340de879b0aba1e5a2f7c05100be0174150868f0e1a29846b785ef0f350086010876f8f96016c02e8b2d1f110086028805b00b200843cb87790ede2adc39d476f8e0a3fbc02887630c6e02cc0548171032a03f402d873b0be2017470484770ede35bc5d88c5b0e260944753476f845e01443b78239037a1d623bcc7051fde01443b185f108d635bc38586bf0ef2382438a878c8ef31de405980a9090a06723bcc0510ec618dc059805b00b21cec14c828d17e9008629187871c121df402887630c6e02cc02f805d05320a340108b270ef1008601090148efb01443b180b300ba016c3be478780a21d8c059805d00b60084008842906161df66298baf04a20a64657470596fa1c123b9c7870f521e2a382c9ff01660a6431b80510ee6017c02e87630f2e0a3438287788ee71dcc02887a08ef33d643cd47739f9201442ad879a8edf017402c87548a0b12e428246378ef21c6c31b84c70ee518de3be87791f9a11ac3b7848f0c6d1de63be876f09161de23c1c1d10ef7077458146378f0617b46b7870919f218dc3bd477980be016c5f4877907e61e0a3bccb3b0ac61de224ac2fb092a182430d861d1db1177e2ee85df092a3aba5a9c98703992d168328f40930f146c0d1853291430d9c1264837906e) (ReplayFast.packedGroup 6 0x28c42198f4d096615ac17b901121aa146439f436d897a3a3c0dc8fb90a5e0db2078c0f10aba176a1b6c191171e004412380db063e038c1b6455d805a0b442ae456b8ad6288a292c5250fda160447dc2fb141e06e40e08a310846121c75785190dbd230e2b58a8c8fdb149421985810bda230c3f688ab118e11dc7bc8a071e99230e2f685250866230c47d8eb909f923ee292858104de14aa461c5250b0209bc59d852b93ee434c0e444338b02230c219852b037a4352461cf791f7223ea292c5250c063d1c2c0826f15e1181624390f08a4b230c5a88b5508ee258c2f88cf30c0a1c2c35f84311e9a14945314b558aee2192461c8c3096a2d462bb8a44968b07048504b3f8aee29d2463c57d118d2cee2b5886a918715dc4614a4b894a227a503ca4b140d2cce6e9908e918f15ac463496984de25a24b1c26f0aee258a4b4c56b12d1281e50384b711552cb6093802e964f09fc09280b8811f06ec047821a825304a413f4b1588c60d5c2344b0588363d0a578c5fd0646121c565c41f21cd2afe0b7816b08c129e653c824c95673c441544a5983d2296253ccc0d20b918e62fe83230c712966149827c8bb3176429449f78bfa387a2c0c58113ed27e67dc88368b03160430188f7906e228e28b902e8e2b1c5445184a911691c5625b84ab142110de28b85fd083e12146be8e8905e61ed210fc437043d0cde19b8cc1164116065108fb90e2a160482947158afa09bc2c08941144229640dc85f10a2e23dc4fc8d6f0e161afc3688715138e40ec08e908713b91c5680882db0e2a277252cca21187e168c84990850a2e28c467880191235165652c89f90b2a23ba52cc58f0b3623b2525c4b50966228a510c603106d261e0c8811e922716940de85389153244c45484a712190bc6178901092533c3c080452b8ad614aa40cc74f199914ae2958abe8ebb15f42b589b8886715ac2198a8d0b26288a3adc5a314b11c362d28e8e8a57163c2cd89288867163c2cc8a2084df09bc29584b9086640a420f908113ed14ae219870d0b4a168c2c6875b146214ac72a857d0ad6292c435892b144626e42f68477050a277a295c52b0e711c363ad89f704de10cc2f28601091615f42b58a4b10d617b423b8d6f0e161c3435f875d037a06e40e0892b1566261c54689b90b2a206453482851a6e288a3aec53905b61c54534475b84de10cc3ae875a9393145c39c481985ee101440c8d5306d11d761918af1177a100c2e14713a1261c4c1b08c3f0c3e186c2878acb0a151c4e61f861f0c36424c287850906aa3742137c433146227244fb826f05f62c54507426f939210cc4228b05037a15f42b58a79125609bc1388ea310d626e43ae871284df2c14219826f06ce2c9a582c9c913ee10cc86a8b049073169441c4b2b8ad624aa137c9c913ee10cc518826f08d6211417d8b150a6a14e42f08d5e8de715f43794b1581ee2982507ca310a6a272e28c8a0e84df27242198b1504de06f42be856b14f224ac2f68b2b04e221ac4dc8239050a272a595c433164f28c4300826d02162982137cb1513923954137857d0ad62b7453c89b910d639340bf8ae084df10cc4e489f7164e0bf458a8e551636169452e8fb515661774074826e964f10cc58a8e550a72169458dc24515b92c564e486ff13923c9c852824c960b15f42b58a8d1446292c53c8e9514d12afe5468595125527de2c0860313ee15ac4fa49c988662afc4e48af18a2e17fc51883231f52071c03386a31ba23af2033c0670a692b2e2228dd0939310cc28b902f0eb7145c51887390a2e17fc29990930b461d6a181c5170606272255fc43315962afc7bc84131b960c8c5de4acb87a20f545de4abf8a2e17fc518840d0b46404461f82f11e1e176a55bc48b21112ad6734850a955b2ab45858a310a6217842ee87ae94fb14e40268a7c956728c435187650a612ac61ac83671f51261e13880e9130d21663f4817702f62162556ca310a7214cc181876494c3176c28c873894b328c429c82f10da5283e28d86de930f261c13649e98a32430a4c3c9870395277e2598f4c83f707940fd473585d61cd24eac487083e195468f8c64908b15ac42249cb82fe37a24e4c4231df1019e033836c93270a5c05c40278032009a36fc0ff0dbd105e20b89e08f7f17842a484688f73102c69944338aee10ca26bc5630f7e02e2219c6031e8e180c41b857d0c0210cc518832310ca298c2f68605148a12e432a8d7d20320bac085802f0f06135a388d06721a6042c3dc41fd8b4207f236fc0f7005d10ce3018f470866180c41b8323146203e43bc866b9236135e0e38a608867135c3018a310afa230c41b8f4b086609c44d9886502f60a1c23e85ed21b637a438881e30cd510ce461824d009625144d9817b10ca066423e8bff0dbe03dc21987728dbf219423e88c30962291408086df0646362c2628ebc928b17fc1488fcf2001248e1438f5492371e1c818490f884a1df247cc0eb020123de23b882c830306044e148d7890a3a22447c09509860512443c6311ba91e860c88f490f423f7a3edc49d0fb627ba440cbb31656044460048778b3e2a8a434c41f0ef9214630f821a9077220425889388fb712742c789ec8faf02b405b81948f27126c3c947cb8f961f4e3e9838d07162da23e9ccb907222daa3e5cb6d19920e3c65d47c791ee368a3e1c2151cb6)) (q (ReplayFast.packedGroup 6 0x3cc07c824b0f350986130827704e2112c2ee83a5073e2da46b385a300be126412587c6873f0e841cf48a38b7e2b221d2c3a7074917762258261056628c413b8b690da60bc402f8ad71eb6404421384991b7e177428b878b1a820ec47338d1b1fb1112e45185050895142e2df806713bd141621c8d0c88972da44898b6911460984518850b038206e42828b6d089639ac5bb4b6d84c22da428581b91462070428282771ce627ca285cb691146098415982b1146209dc1388535212614e45b9851b0a3238140e7861f0dbe0ca424c821f0a160fc47728ac894af179c1f648a384c228c413b8b6916de295c45181c1037206f42828b6d058e2dde70283289147295c5b78b6904c209c43e385a51a1a228c17981cf0b7e091c0568329158a0fc45644a5796de2da4130827114ae187c3e381bd1ce51f1e2998c3f0f8d2dbe5bb877b146209c45b48b6f0372070428282770d052dde1388b6916de06f45b9ce7304c12dbe29a90930f8d295e52b840c84c3092c1304b6b858e352a5afcb1703b22c0a597c683158a38d43bdc77b06a60d1c1a68b2e90bb06e4282c51712350bbe24c8473081a0c14177426196be2da402f8b6916be09c4130848521a63434849885c84c32da45af8631146209dc1388261032638b43c5853516d6343428282f308ee25945b6cac50d0509865af8b690c6228c415d8dc50f1614d4686841f08ee09825b5cd2d1b7210423e3c5e10bba14643c587c721cd2da613b883696c700ac18542ef8ef60bba5afc27716c62d7c24c4b6384ee09c45af847321a607240eb4b5f81fe03dc20f8a310efa09861308adc905f20b42be882e85df28841774b3187a21052177c40d05dd1dee3bd834306962d0240fc82d103e0fbc412485d839a2b721f6c1b303f90fae1f5885d07da20d2503cb3115f127ce10f8682907b386c20043f19f0a27ca1f5c3eb07e220f229fcc5b022a2e52279c4f3140d14f629e853f0a82331a29ecc550a7a317a59ecb3d15fe14f45834b3198aa0ce462c4aef84ee18bc15e477b99ba0d4459841d78ef62f9c57781d7184d1dee626877b182d2d56026892896a301341854b3d8a7e2cf259fc04b1a86178c3d7851903852cee6078b5903e6310a586cc89190e0ccc5864b2b805600640804b23881a3d843694b2183fe356258ec3d11c152c2e062818694af18c41588f0d07a614224efd0ef15911d864ef835106862c723a2c76114ae1d145904ad78b46392a561c3a71c95147628e851f0dbd281e5038cbc951b12d425388b694af2dfc1968b1c94970934511c04b1a6128762a4826c942f07746274a0796460ccc661463d8c5e18f24f4cc3d0801277e590834b197522ae51a84ab115525a625784a9096e22ba44fc4ab0952227a45dc8bb0956295a4b1c07f11e701ec79c48dd80fe01ec10c4201840223cc2538a54918f0324031439586ee0e52461c1e711730a0c8208f108da70bc42ed86d291231a8c859455385f6154a445c1bd0f7d215e0bc88dc906305dc3dc4325864a126450b474197be1d043fd47ed9ea616943f3c0f90e911efe56b8bf113951ef6525889c8f7322440bf88be8aa703dc07f85528f2f3d4c2d28b0b14ba1b7a174c2e910ae38bc4d24709817a1c223c5c51713d11d762ee87be819f033c886474d890a3482043c0bd010d1bce01286f28b0303342c04733818a4362369c2f10da51cb63188d6a85e3146417845e58bca2e82389c7370eb1002602a80088e1702c43a647098072378a273c5e109cd08962c982248de7005c3c54615819641b22f8c14f19ad17b625488308b030ef4722456b850238f22a9cf530f2d14ae39f824c85d3222c3f3817f1171067e174819e89fb1c94026830c861303fc184447d8bc61c9421a8cf081e303c464f4477883e35f407b877c86db28c438242d9882a0ec2100c8f3147103c617586de80cf16041b6847d00ce03c42d281bd0a720b6c17d857d12d213f459d85f108ee154a078c47d1f72019e078847d06da1854137806705b20a24463857d12d2230c59d85f1023e18c425e80fd032237bc31084fd0ad611dc6b7870b0e121b446ce8cf920c214ac6ad82831e763bbc6e0820115b914ae08e908714d1019e2c0847d0e26047c23e858104de14ac5a28f790a2e28c417d8a0f0372108c03386de863f38647ff42d98afa2caa078c47d04de180c13c8fb306da1bcc137860308fa1604518857d11a6356c07c873f01e61d94078875d050a2caa078c2f105da03c4033c31f00ce0b622bbc191097a03ac0a245538c2e3aa223ec47d0afa16041b6861716aa09bc3018f470bda122c19185fd15e22d4423b8d6f0e161afc216843108320b6c50b872d0f7a00543dc447d88fa15f44b1447d8c063d1c2c0857d16aa2cfc23e8b730e1615dc1378af1148a298c1edc6bf180d019e28b86ad0706019c1ed85528a4b07244fb436d8afa0db2219ca3105f6327c50780f70842176a1b6c52501fa0db45a8896316aa10cc59f84ad16e615dc74d841b14c510ce2928b5508ee180c7a385811462122c1918433080a1ccc6e58779158510ce4b185f11806277c50e436d8a4a10cc1b68fb9023d1c4e245908f06462ccc6e587328abb082c775436d84de160421985171462180c5a2836d11a606e448d436d8a4a06443188a310b0210cc1b685fd0e2510ce27e8969167617c423b85250b02) (ReplayFast.packedGroup 6 0x1c944c44b2f9b220dc245ec07f00f6029c45e4b1d808634d473a4ad790aa0ddc41f49a9850e26a2452cba313822e8c4524acd943e29941bb8a8882e70a140b949899a8639c22aec989148d011e023855c914b08ec47244b7896e22dc25488a4896f12dc2558a12958b30f41264ab98ac6143a546c24d036a1b7a53cc405218923d652082e3143121a607f8868902f205c47a44e589ca34ea50ecd510b22395a4f9ca51096a232a1dbcf95076d0b7646484b7144905f616e817c93d3179c6a24295852a28aa4d6d0d313591fb63f6811e8dcb0b8c3724557948e11c453b43ef87de155a40fc3730642104a1f5c3eb103d277e022810090f705fc43d48ab915612d425388b491eb29d42cd8918918323d452d84a7147d224e0bb813090f705dc43d478f8b3a186237dc6fb112605fc46047118e221e3c47249ada07626b4788478f8e221e3a449c81d0df6224a4d6c1e92081244e63690a302d705ac13f413d9f1a04f4851490f896e02140fc48f791ee045c0898ab891ef2b3c08a8b82915b26fc14388ca90bf21c42d788728c1b18343f7484396562d4240bc59f0b2e247a3d3cff5076d1426566850917ed07ce63e8c2d03e62dc23d0c425201d1e7e7a88fa48f2b16642cb89c48c4318843c58a8a8f1f0a1c43f478b8b2e167451542dfa012085216ec2df05ba291a170ca8d146e12ac45642dd85ba0b8450f42df85be0b84504477b992e0764631471185120a1444946fb82f205dc4d646218b32165c50f40f1884603c2306c85f02f620722c2c527021115de316860c8a130ccc5fc44478962282a0bac175101d10fe6368e0104fd0e9642c8816864f24c414488ca864b24cc14488cc86131f3c822858485df121c175831d06dd0af609f83b6856f179c2f48a44852b0b8c5294293824a0986149827e80b7166c2cf8a8a80b339ac23240259f0e098414a8059004a016c72a8091041a0af2058c44304d9009602c8e550c020a5407e90bf004a06f472082b7014e02c484f8275074a0bba15bc059052a098472a8025037a0ae412e82750ac9009614a805901e639540128a3114c1009602c90bf1caa0adc01281c285df1e9c3d1856f0f310ade02c90bf0c020a5413080f31caa2cfc70d85e104da113c6c2883680b30a5415b82610c62123425e8059057b3d2402d87a1048e038c06a8c670aee10fc2238b3f04990ae612681b500210ade1308f6d14620a5413082b70a5600ac2dd86d300562c8c00c829501fa1264597802b0bfa0c9215bc2611eda20da14ac2ef0c6209842848e55217e0a5415e82b70c0234140de82b920ce292c21386fb0f12439215cc30911ad0ade17782610a12180485f8e55056e09b40d182b90396145c81789288573142472a860104c20bbc15b8ed704d90ade72a8601217e292c20f88d71f16350c29681c2852b14243008e5505de18c41308295055a063431082b711ae34140de8308852b1424177863104c20ae414a83270c43180485f8e5520ce24a4525802304da1bfc28b875d14f2133c3a74327890a12e446b832710861882284c26105de12344ef85090a3b06f441b450984c214244ef8d930801142670289df009628c417782610762017c42e8e730a1214bc76f8d0c8a13123446b89f31c4604021d8c48d106d0c9e24284b90a110bbe1308f6d064e39543bd81bd036a0bbc2d38601217e098428e8e4107621e1c3888a4b21c90ec603d83b11e611c4630087890e211dee19390bf1caa0bbc13086010ef629e4525878b12511dee20f80f71a862cfc5f881c285b301ec04080a701620b621d8c081014e02c484583b0864f0c9c3bd826113d2277a3bdca3113be012c42e8836864f0bbc28e877b163a28c419383d713be36fc02583b1058e33bc19481bd1c090c9e3bd851d05de09842fe83271c16277c6df804b0f1e06f47208b428f1f17f453c85bb167e178c074878b89321e2a3bdc51d14621dec4ef8c3d04c220dc0de84990d062b142008e051c151dee28e8261049a012c86985fd0f0e1264873451d85de28c407b86d3106d0bbe177827505de180485f8e5504c21474735877b0f1e259424c8929149634e23c7c26105de395485f851d0ef618043c4c929149628723bdc6011cd6107c07b8a310f5d1476206851d0ef61a0a28ec2ef217e098447b840d1f1614743bd878f0f3e1e8c3c490630f2923de08080230e210bbe1308f6d05dd1dee10f850515890bbe48788f70ef60984489804b15ae04041778fb300562dda56bc40d0932343423f868291ef243c47b851713be012c0dc81bd1e56246a4efc261049923de177877b91ee243c13080ff01ee20dc7d98f2b0eca3ecc795841f049a176c1798d6120b21dea489c2611f8e2b8a487c2611f8e10023bdc40d0aca176c17989f28e231264388439f9046131c412426194622da41cf826101e61b4a1d2c0fd09321dea1cfc26114620e9415882b316d20e7c25e8ecd0a1239cc489439f84ee28c4130839f081a03cc07e80f91bf233c44878b2e9227319c21f844701e603e43e3c7650bc51e6e0de87ec8a13143c28480e307a610421d2c26104e22da41cf83a501fa024484281c90a5e2b721d2c39f16d228c413b83a5038206e4296891b0bbb1a0c033844b8afe15b454843a584ee09845b480fd093209c4518839f08e603f48428d5d01f21d9448d81cd03ad0e7e1308b691462))))) (q (q (q (ReplayFast.packedGroup 6 0x183a36cc02512f9094e12980250db209347c390e1037a091420046d984a61e8c12681b9038223545c846af88e22e1a34dc2a10ed23c6a129c7a304e617e434d861b0c0e094c28b8c3f1efa06e4519876c84a73e1c4a089f5049607145a9802512fa2504146882d0d5e094c63182e718991abe11786af15f6077460846af902a244c44081d684a71abc6f6825305322bea129c115022e094c6ba82a28d5f311c57b811515762e4a34dc273128217d4012897d051a17e4416860921ee0fcc23589d313ce05fc25685858d02131c4ee431584e61232173c8150491098e3778262857712a43574263936608ec46f41f5847224520f9c1f303c6076457f41f39622076c62441ed804a09e201bc03703b2077c0f680cb045e0c546e08f870cb603740fa85cd04962d5c61681f318220e441af8c2f0f660fdc79386b70a7642b20facc3106ce31820f6cd97006e0c540f681df03b207ce5c58c1083db092c18a40438e4a1eba01bc1f3062a00dc0f680431a66036c42c825f188e07541258c2083db375c01b81f3062a37045b08c9110b2325c131825f188e196c07480a701ba32545558c9308aa39b43d7877a806f37044468d971f0e0cac1af80371aae0d9c64a8b611922324c62380cd077a15045728e2902f2286c35040379f0e00dc6eb8c20806f223401b8dd7192904260ea8c60806f0d7c1958d97111a37046eb8b611922324c01b852707220b0408482e70a76150434d8c470c9e3c9c0f68e7883e70c540f98dc102e209e46eb82bb0c361874125865b1dc203740fa8c21192a2d8442c8d97077214e464880670a4e0e4450f41f5862a07cc1258279004a1b6407e865b01ba05c46eb82bb0c36370410d86310c3a1fd46cb835f0772019c41881ed1dde07d42c281d116ad07d60fa8c31185e30b460885cd0a820a54084483191fe077c61847f5862a07cc12582790db203f40b88dd70576370430d821b1dc218c44188b4b03a207d43fa8c630f073bbc13e46d982e20c540f982791bae0aec30d8dc10496086c77086310f0620c45a5885903ea019c36c4859992e044c5cf4783862a196c06e817103e609e46eb82bb0c363704125821b0c6200946cb835f00ce1b640f68eef0b0a07643bdc1d5184116166088b5b03ea311a0f6c1ed18f61eca18acdc116ce02fc2c2888d196637045b38d97195e0e447c3803f06560d7c6998cb101b60ef41608c850b9a0fdc35b8db30d360c54569853b1eb21bfc6154585996a044c5d68e1101b632140ec88a118a107ce0f989ff1f0d07ce125827303e5084e0ef8c9483e72e5c3bd8d97111a28c42fb8f87007e375c1af81f30aaa1e0c075827e83e7432c849853b1b8205c477782130f6621640f987010a4e077c64841f383da07cc6408c7f0b0a2d725cbcdd71bb62e5c5da8b8b986620c4089825f17152ed60ef8c9702262e7c1398da2972f375c139883103aa077c62349a783aa311a3bdc77b091e3e1a3bdc2731bae073c770877b02262e5c0ec8b9e91b3353c23048598c5e0aea3d9cc31183a30bc5ab8c2d03da1eca418c8d918651fa63f4885902f2269a3dcc7b902f220c25d9c24b187d2ac65588f7c906320c44d54bb197de07645f242198c3609146f6868704312ebe51887728fef366c13f46af8a26163c68082250daa1abc2e487f695372a6c8648a969757122c7ef4ba9864617f487342119d9608446914ae58722349c71448d98226045c5c58ee115c9206e2fc860e8f433c3c3d085da87ef0cb41fb43c98cbe1a7c1e490470a851ffe40d87f1047e08e43ff4813902608fc11d88d89027242411c899490132024146881291ef310465581d118f1220605a8a48903708ec11c881a899323dc44041d78992075a0b9c23902e504f609e85070f9a29225d1c4dd10492d8e00a8b62950715fc2b6857915052e867cf8fc2973b168c6814975a0f205e40bb89748aef17ec2bb470191be360c48c405d8e0201725cdcc550792317229bc04b037214dc39c4b918a6e1eda46ac5170bfe182c126861b11aa1db47be46ef847235ea0dfcacd0ddd06de0db81bf193d06be0f381ae96fb3fe443945378bc21464211c60116fa00ba0dbc5a50a3606dc29b41bf8bc206fc21144479a86111a5c3cb871d7d17b626285ec970f35c46034b738c022e42521cfdd0171289e2fd862d0c1525a624290b4928b145479a4921898e275a26bcfdd09ad1fee4a28b72893f106c24f437597be1fec16d837514851e9e3d3840c90ff180451346d9924220040bc887e8a3f1b6421744479e460b7a210c9690a3e10842234ab59fe202a245fc07f00f6085a44fc1e704f91d4e300824d14961bfc1364735852209a217cc7350ea5024e261809305f121a61ba8e908f7b03dc43445df8bbe129425588be8bbf296c25888b4885f0b8c21743ed84760fb228fc9690f7906be28f81ae8843129444f40518842014224ac5df092920663188ab48ceb0a1c33a44cd814e20620aac1550999119e066846693ab18144ea4859853621625c2c41f18c92e0e11d81fc87c70c841f14b818916141a5bfc323091643b25bec10b21c92ae655c8f91099e18a25bdc0c316f52de62d08a1090b716d442d4b778bc243925b9cee720023c9c7e5826696e3169410d416982d202e25b7c5190a3600425b6c48b0e592da679390a49687076c62648f380fe02bc30f88f2967f) (q (ReplayFast.packedGroup 6 0x110c11582bf019f1ebc126408b98be022c62280df17c6015c1a1858518b2033c2d987070d6e16f41a1815b9b660c62067cbe318be01cc2c28c5906861724233408b80e6015c2c28c59077e0d0c05d80ad015608bc11185cb019e119c35a86b317c61934354815b0e4603643aa815918a22f4c57c854b172a00c462b80ef01160e241c8810f18a6099416a8d430ed5151606a87b286f33e6c62940d398ba034c1bc8d5318ad0fe60978bd286f3161462c83bf06860fe435b86b50c8a1aac3268379188a035406f80db16b22f8c57c80311e1241f43c843798b0a31641108223043a314462f8c430f722d641c680c1181e06941bc8c53009e078c2a28af886f30de424d827b17a5151605680a7058e0d6401783291a96151478747b9845e1ece068840087f30d0c2c28c5901760fd41c68b5901aa41a462240d38b0a316462e83bf07f22d6406880d501a6311422e8af917c6161462c83430176000c08b8791a1c61dd62268c5a8007014c35b86b30c8a17c4001806288bb0d0c2c2906918b10fe62c28c5918ba0efc1a180bb00e60fe45ca805502b211721fcc0ad014e0fe45f180d920ea1da22a5caf90062014c62280730b0a31641df834301760e345bd83f503e21acc621872302b62f4c13d8c5087f331740a780730b0a31641df834301760fe422ec6a90d661e8c1fa43f982e20d0c2c280a700a62be406d83f906be0d640328c1f03ee0c7422e84551a86108c77043f98f22113428343438b0a31641a1834d18b50d0e195858518b202b43ba835106862be462980db01a203641638445188a2d645f18329089a110462e85cd09ba053c5ca805507f2088c2a58c5e87f3161462c83bf00e602ec1fc87a387120e343bdc37f18ad1dd6195858518b2281c62a832d145e314a3b4c13918891d2e096812f1e222f4a38dcde70ddf03040f581f1181e18266ac8c428b772b445e945a18892438a045c08b03e209ec621458581ba2be407183ed83c631121efcda321c5061e3598679018e137c0c3823f16690806453820103d6047a1d2cc2104963212184c3df0aa1080645488c1114e1e6c2b9820085bb17dc30442ab8f7242320b9c7e9074902760b988c905ba293425a85e9013a26ec1438a91047e2a3c2c782aa85bb3d1c16e888b0b090b762c282dd0bce0fb454242dd951e28942c28a9102e60b7404e89bb11920a1c87f8797152216bc3668a250b320c241bb8a6a8b0b05cc4648585096a293416e87a31e8d1616496809d137605cc4648287047216ec51280850b4209142c2868d0dc61a1604f8a968b0b02744dd823902e6161446445bb925a3ca4542809d137608e40b988c9050e2a44122859b0b7606c43df8a4d1eaa1a342c245bb813a26ec11c817311920a1c2ce8a9f04962a722cec59b1e0e3bd468445538f36047a0b9cf470f3602744dd8f47152203e43ea892d0b36154c512859d03ca16ec0d881b902e60a2c146874b12d6146452745bb8b461f9a2cec553144a3d1c3ea8283024e1b4a2a9ca910b3602744dd859d03ca09f414585528b3b2a442cd809d137616742a9c0fd0aa629342f487c88b3b2a44145827f14d604742ce85e90ddd1676254859b013a26ec1428d370c321c6436086850d9e03f474b8a4d0b763b022a9c4a914d50ace0de8a7c8557186434985848127169c38d80930e81027604e82ab0b4a1dd2155c775004a02747d985530b3a0aac159827f107203ac09d89de8b3b29ac31b809d037a00942a98a8f1522167486981cd119216fc877886d087e29344b585f5117207943578a7b1c4e2894500837718e22efc1288e9e8d5f05e4357459d9a1e02442ce8a6a8b770e3c25143ed8bd21e5c526409d952216ec53d87b3144a24b43b488c9010a1dec012886d047605e41f68a8505f61eec54d8df7013a196454a47bb970606c450743ed8bce0fb23d9c7750ef61e8e17f85a301ee2ab23bdc769119216ec53d892d0c6e25ac52685e91522166c803872b151e42642638a6a8eeb2a442b98a848b7700947948a85086629344968769119218c45ce8a25010a168425a85e9051216ec08e8f4e8b7700947948a85086629343b488c9125a18c45ce8a250b4212d424582890faa09fc13082830ac61dd4283819305521a442dd832118c91dd61458433149a17a431b896b0bea1dd23b4c7d5023e1436012848b16da3f7c1e9850c8e6b122c01246ef81fa293236cc1bd1e8d18de3008ee7052209c479382688b3b29ec8318a248b0b0a94436450d804a0a4c2058712895f0b0c1c78eff12ba0222256c6010e6909d614882710ff5094e129806713f9094e13a889b004a25f41f9825313cd09d607e802512fa0fcc4f382751136094e36c825313de179c24e89a884eb17e41f989e713a612b4012897d04ea130c12987a3095e0a1447780f9012a1614720850d04e615667ca82b8895f0fcc4f3882d004a25f40bf84ad0db2094c4f785e7093a21f213ac02504a627bc4e3859d105a1b642f3897d04ea156444d427587e6279c416897d02fe271c257825313de167420685e70f462a8c47780fd0f760c142fc858504e60ae413a8bf719763e5414b8f9f0c6e1f4a2c2c82d07e6279c07e89d308e225f40bf86d9128217d42c246d98dde250414686d88ddf0a2c13982758dde1224377846b105a09d44be848d13ce05fc4e9827f023a127c4ee46ef8bf6) (ReplayFast.packedGroup 6 0x2f40058c59055e1dbc62b8d1d18ba27542578c53074e13f4297824c82b705945f18e4d02a705945f1826715f2051c29f80e902be341a0a3c05516b2099c57c80bd00a601cc0058c5902ca2f8c04584ff02a6065c710814702c231440ad832b06b60d8462a8b9b18a60b041898db31b6e08841138c4520ee2b8a0adc16517c6002c62c84ff02b6054e0b28be30016316427f805516b2099c57c8031017a022c0968153082a10341e883cf07aa0e2462a8c5718be0224162864f1b663b4a0a9c00b18b20d84629835b18aa0b04195816517c6099c57c81e3188a054c116c13717a5054e5188c5500aa2d641338af9017a01cc0058c5902ca2f8c6f08e4d031231443b3815318be14f4116884684cf0594106cd9117c501560b28be3027e002c62c816517c6022c6e08af900aa065c27f853f0aea101407740559b822be4029800b18b2035c629816517c6051c0ae816302c22f4c62e8c5100ea36542ba8c4507120e74063822118ae0b0c1e286571dfd002e0058dc100a9056e012819881df009456f4055801605945f1813f080236fc571400b81de314c166800b016e056c57c853f08720154163835716a2352c19484410a2e178a02acb5902ca2f8c005815d17a6058c62e8c5502b60f9450382cd00aa315c0778c5315f214fc21c83c1016e08340c48de0841b2cac1c3415b81de314c0abc08b213501561c6879280170b345ca83c101de314c5ac816517c6099c0058c5b0a7e2be4034832b06b2015462882ad0531015662a8a3105ae0154061807302ae083462e83e118be14f40ad907e841b315406184d9041a3d7c62b82b5871a3fa2106c62318bd002e1e0816517c6022c726800b016a09fa005c16517c603bc62983c107ca393421c804d001613e42788eb510320404126852f041a3032005c3c102ca2f8c15a82cd172a022c0778c531b2e2be47268c5102ae01545ac80c3032e04b409b8ee917a6039c0058c5d077e33ec6218203023d002e06180730116111462a83bd19f6310c005878d18be315c1168dbb1e01099e0b28be31c9a099a166c16517c6057c6d183c102ca0f9c5f142cb85960b347c443e79c9a1c5a1efd049058e315c5a38c5481a302040684195804a06521e0c08b01de314c84d8400850301bc57c40ef96b205945f18343078203bc726828081df05945f182d715f2014c1c880c300e6393462883df03d639e4329864d0d761c3c26a8de101de19640a38deb044e07fc57140ef82ca2f8c15a81eb1cf2192c62882d7031203bc11382031dd103be62880c300e61aa40ab8153172a2f4c0778d0687bf022c12343c186861da21bcc3910c9e1bbc37c4343807e099216bc3c1077e317c1f08c5c82cb022c0b282bf8cb62be2132c08b1a6505ae045806e82cb05c4030811721c6316c226806102e2438c0b2816b02ca01840b8811718b616845cd8c5d029e438c07480c500a60f7c3008443089e0afc5ac807b008a1d9403d8c55049a350c6bc8e3304161db46218c4518a63dac1329100857f03a422784430c022f4c62e80c5006204bc5e9824d1462350c3d7876d05ae314c2578c5682cb01840b8811718b616845cd90e3018a05947098b59057e04b47e542bf888631b407480610062180403e8c55049a350c0258a610eda38cc6298f6b03d60f9c72142659b66390a118c247188901de029814f09ba0efc03b821d014a119c33e8670830f0e444c08a148273039c5ca40d9888a08c462a40bb89be045c703907c8117022c1328b58811b045c029814d0c2a061a045c0a7015a022c0468be30d1e311405d813881a70eec62b40d18f5e1d52046c0bb15f200c40468c5b01160d0c2c28c5920fa190c32680d118a60fdc15f40d181762be40468c5b00620d0c83e86430c9a161462c80ab0e96285205dc0ab01a203645ac8be30e9603445ac858518b2034c629839106f231540468c5b01b22f8c26f808b068602ec50a86510ca619f435d83f5014638ec08984591729034e1bc8c5501b631141a1858518b20d64069437981a22d640468c5b0116161462c837918a60fb41fbc389071a0c621f6c58518b20ef406c8be3011a316c1a185810d6e1ad46d9864d07da001c18943ed81a22d6406c82bf17c50de606c8be301a22d642c28c59072241c42c0408d8b0a316405d808d18aa09945ac837901b631141fb8c53072217341f643f79b2e0de21f6c3f70d6e36cc6cc4379814e02b4045808d18aa0de45f1868f0ed10de657c85850462316218ccec518ad0afe05d80ab0e960222132c0d101aa1da2118c44904571ccc5ca40d38b9a094a046c4450117161462c8c5d011613745f180d915f2037c1f6408b8b0a316462e834301a631542a28b5901162f8c06c80df15f23114018808d18ae152c1188b7a811b036457c80df188a161462c83bf068602ec04683f50d6a1d5432686f903d607c4304408d8b0a3164056838907220de2045c07300ae161462c83bf068602ec056808b0be21acc132408b8116161462c83bf068608ac57c80db188a088410e8c511886117435b86b51b6619340468de518ad02362c28c5901760afc0608c0f1ab207ac13d83f901190afe1c48391220e0b24629422b8b0a31641df8343017602b411586b704cb0fd41c4838d07220de462b422b806201840b883430b0a316405580a71b661914784907d21c60f7c62d80e90c02))) (q (q (ReplayFast.packedGroup 6 0x2a46298155111a2be401a800b02d6018a0cdc0a918a605544468af9006a04b4005819a844302a46298155111a2be401a812d001604ec0cdcb5903360224327864502d63c220cdc08b07120e3c308876f18ad05ae0aa80a918a6022c0b28f6b166231620aacc5b00aa11cc0aa860318b602a4629800b01163b3c3178d2b18b20d040b58af91ae61904323869f0cbe1b2c6cc848318aa137c22c8be3172a058c694822d03350556301808b1d9e186c30e862f0502317462d80a918a6002c0458035069203445f1815509b231643d39105008a04fc1d941558016316c0548c5306922092068c4db0bae41f2054c2211b2e02a4005840d07d63162054c0d118aa002c57c80a918b20ea41cb8b5918ae0cfc08240a98442034462a800b067202a45f180d917463172054c00b01a23154676866501920ce41de8155009a015405481010d4e04fc3248f0916b108860688c550016022c62d82ad15f20cf415e8389044219941628c59077a0b340648be3015236cc35386b70c920fd478484d916b2317409f8163004a066a054c38901a2315402680550016022c6f2831318ae001c764806316b2190c054864d17a60224694812d059f34c45ca42cd877a0cf42c086b71b661914189800720f90b1600583a9072e2d640a98c56857b034462a833d00aa002c0458cf10592315c0a98de516b21a942ba8e8b027619f45f1812d17a6339c0a48c5d1c76103c62c42ad809a022c03542679b5237920aac0d100aa03b4074815518b611942fc84728443191c005833d19da3c2462c83a916b1055602a8b630932022c2fc806f1e1e14b457140d1809a015467780d117a6055407780e501d22e540ca821d8a2e28ca0cac151058e002c1eb896518ae3174694849b0cc219bc09140ef802601340778cee82ab015402682c7060e33bc261901d00aa013467782c70a55034602a80d081df0b1c2ed824c81a30134677807d01d60b1c295804d020102a609b80251b4d0156005805518b202a462d8155032a20940688c5504420b1c21a805518b2087457c80a918b605540778b95032a002c04584df09b22f8c62e83dd02c625946a5826717a634a433286471e122d6409f819684cf013403e80eb0e09088610e8af900aa31640548c5b02aa03bc5ca81950852002c6298d730c82197c11084df04cd08860058d730c8e1b2c240421d82aa05aa0cac08b06820d3c629807180e22be2077c0a918b6015462c834d0152316c02a8c5902aa034462a845918ba136410e40d182aa02a462d805518b210a4005808b066a107c15680e90442137c26c8be318ba01a40b180ef1c5a116c57c8b59032e06540188153025a314c1ef8c5707ce0342156c05518b205540458b950502002c67687330cca099e5f182279a52088e3e68bd2844302a462d805518b20cd40aa821d801620920cacd9900720e4455a4155815201546c7815505f60654844881b1e8d065605480551b1e055c0aacc5b18b2002c629837306d20dfc62b838b106a137c26c8be318ba058c2608fb08153121c02a8c5901520e240aa40a980aa316421c8c5302ca10a4005808b104a01bc57c80351ae61904321865f0d3202a41728c55001a11142268c5d0996370c5ca416581160cb41a28c551cba2be20aac43918a6022c1c88b5901fa026202ac00b011601540aa8c5302ca315c16181951c6e103c62e821d111a3dac1cf421d98ba3154214800b18b60cbc7fb8b8517c506560aa816518ae0cac62982c30852002c32a814316b200e41c782e50d2e1a7434f86491bca3c2462a835d15f1059602a81618116056a0aac055011605540adc3cf082505560aa836315f20cac02a808b202e315421c8c5b0852315c0ad8c5d07a6104a0adc2c500163fdc0a98be30aea2d620aac0550819051e0a98af8816b34a45e94055816a0154561814682a70cf4082ce0d1e1102d61c484290016223421c8af918a600d405a810518aa3dac054869d0c92031e784806316b2031c6ca8c44820b0d6c1e88fc2816b314c4468af9011602d45f14055871210a4045805517c6041462d81471a320bd41cb8af918ae054c5988c5482a7002c045833d058a3fdc6958c5c828f107c6c641058852022c446843915f2314c05ac0c5016a04145988f6a820b031401a800b00c61904321865f0d3202a41728c55001a11340828b94816b00d4005832b06b6018c62a86430d3202a202acd8f097e002c02a8439072e316c62b8d2d18ba1f345e9849b109a208c23c88550c7a2e8202ac61b1f860f3c15e8d4c8017022c0b28be3001631641338af9028e316c29f815f1c5a18040a98055033a3614239841f0e163f0a02ac08b02ca2f8c1338af9028e14fc0af8c5b01d238b405a8bd302a6180402a8b59006202f40058c5909ea140c62e8195025a34940aa824d0e2e39345188c4514c21ea43d58c5f18a6088c2578aa918ae31541cc82cf2189055627d850309ea235c20f83a70e163d5a05ac4ad0169054e0b28be304ce2be40a3853f1c5a002c62c808b02c2100c0a9815500fa264a0aac15b188a05945f1826715f2051c29f815f001631640b0840301161a1c621821d09ea317426a8e2d00aa2d6405e805317a6055462b904914f105860b28be304ce2be40a3853f1c5a1c5c0b28be304ce2be40a3808b0a7e057c0cb813717a60504096819d1c5a180402a8b590062) (ReplayFast.packedGroup 6 0x265ca8c57001a316c004803f0087012c571400d800201ac195800b111a0d6c57c8c55020a37945ac86a508022b8c332800d1b7d00265ca8c57000a314c000806b0656002c004835d18aa379435086a50c9a19946948bd3008604b409b813b17c62d6401c80bf0635010e005806b065600041ae8c551bca1a943328d2917a6015447c4009972a315c035832b00aa002c57c8009003a190432f8d2911f22f4a00ecaf900163c242008ae31b7e2d62004c00518a600d4035832b001604b43848b59027e04ec5f18bd3004241f2002c00100d60cac005836106c60d5457c8c55000a2e540048c57020a37945ac86a501ae1994006c13b0169002657c8c5518b60b140b040058002022c002839702b5001602a80e9009a0404045805500d60004518800517c60d5462a8c5706c62be41b08c5b065604b40048c5d07a605b405c400984ce339a002c04d02be34c4716813720020672001cd4709a5000600e8c5b000601ac62c800109be2cbc5f1400398b2000400e8c5b09be00345f14001800631740048c5318b201ac005800500862e5400083bd0776315462b835901020b5c200404381d238b43a38601049a114c0214001800a003462a800102a2088a006c00318ba058c04583dd146202e2000c01d18b63164035832b001600040038641001a231c57c400d9b2200160048c53003a316c62c806b0656002c0458be3019a00141ac8e1118aa2e541de814b000e19e43598c3720d20a6c5dc8c44800f1a7c32f8313001a370a002cc5917c6000c62e800918a6013400e8c5b00d60cac57c8005000e014c5ac4007819a002c045807b012e02641c483a318ae01e41dd83f50d6e1ad432286ab20fa00cc0038c0f06f636fc1028583188a18940468c50800b2be462c8be3000631740048c53003a316c035832b001604b40398b5902762f4c0a48e3b000a3fec5ca4073819a002c0188f090c8619340448f0107120c62002c12d15f2000c62e801d18b63164005813b17a6052471d867d08b233b462a4003803a316c62c806b0116000c0968005172a384457c80a900e62f8a054c08b00aa00145ca80e90006007462d8c5909b20024629804d001604dc0a08e2d02be2f4c3a3824d0596298438b819d109a0c34157849b0742315a039c4d90656002c673867b0cfe1b2435d84830afa1c1a002c003025a316400e8c5b00d60cac005815901762be4039865f0152370c5f180051b8d02ee00e8103098a002462980bb00d5000e62c801d18b613140048c53009a01ac02a800317c634c45ca80a900e62be405dc35908c101ce195800b00e502a6005865f044d01ce06483bf09b21acc36383fb0afa120a001c01d098a0024629804d00d60cac02a800b00062e5447c846117a60d640ae8d2880a7015400588f907f21f92001c14f18b203341df801d18b613640048c5300d60cac005808b1c222be402980030e0e0fd41c48e8b16b201cc0188f090176190414d822d0be1000e0a780cd00161adc35c80030c8a19f4784803316162d641198c0f1b7e3112004c01d18b63164035832b0016022c0aa8c5d09b20efc0548be300122e547088af91ae63fcc324812d0d76060c3874009829e03341df84d9001600245e980e71a522ce4333812d0d76060c1fa4009801603ac0b5818302560fd40b386b700123144331828f020d05ae096813b030e2d62054c08b02d6055462e801d18b631640548b9509b20b6c035832b00aa002c69486670d12120c0fb88448153022c0af8e11015105560aa8be31b22022c0aa8be302c63164054caf90152065a0aac2db003a01ac0458155172a384422c836a82ab05540bac34315f105560a58c59003a316c26f80cd00d60cac005808b006a35cc05d86470c920a6c33e86bb21ae04b40c183fd047e088206ccaf9001619140aa401d98b2022c00e80d9057d05966a48d9881b305946298be3019a01ac195800b1ae6192435d81750306036462e84dd0799060e0458389072202645ac4175801605946298d730c8e19f45f180cd025a32845ac813b17a605240c284dd01b231720b2cbe3019a01ac005836506ae2be462a8165025a05d45ca844918ba053c26e81850cfa33b20bac06b06ae31541b2873315f10596035835718aa0d9457c804d17c6015408080e90455057657c800b0cca191c0aacf0916b2031e2008cd515c5007662c806b06560154005808b018e314c026836506ae2be462a81551c4204046988c5d01ca2e5400e854282ab28c462c8af90192002c096813f16b200c478486430c9a0224780838918ae0b242958f92818f031c6c88af8818f002c0458d730c82197c054819702be057405a8b948153002c096813f02c901ae005808b0152314c0aa806f15f201ac5f180c718b235cc320869f0cbe366462a844d172a34a40b5cbd3026e42e2063c16b00d62f8c0548c53011601bc57c80351662315406386410d3e390c6968b9a818f002c063416b811601bc0b5406b811601bc0b5800b00d600940ba87e080d7022c0aa806f15f202a4629800b025a066c62c806b02cb32845ac406b82ca04b4045804502762f4c03a814904a601ac066800b01162be402980351ae6060c3208647053619f40c283e90d5208b611b8221849231120cdc1550116223457c80c504422f4c0cd822d0c821a54695840d082a38fc62e83d118ae31541c48b12845b)) (q (ReplayFast.packedGroup 6 0x22c7458cf116b20b247848c570c920e3483d400f8012003c629800501ae2d6421c804d000213b462e84ff17c6002c28288f9072e2f4c62b812f09361f8a007c00109fe2f8c276808b0cb62be40628b9b18aa002c199803500c6190434f8e428013315404580010cb62be4005800918b213fc1b084ed17c6314c5cd80c51cfe14ec2df853c80130004248800516560cac045865b15f213541de80c9000e314c02680d90d6e0fd48348389188a0c347d98246800f001400084d50016060c6b98df50e1d001600084d5001604b40028b59008a04fc09d8be317a605240038c530012316406681850cf619146b9826515f100260038c53000a2d6409f8be302762f4c0a48001025a1354005808b00122be401a80c5030a19ec322806306560d247b58c5b07a210441d684f6801300145ac80450116393c0028b59008a00040458c551cde001c62982c1111a316c02b800516b204fc5f1813b17a6052403a8045025a0004045809b001231a41058f1d1a46303c6218c5d007606846fe86a1001e384409c400989aa002c62280cb030a19ec6d98dfd18ba084460f4007800a2d6409f8be302762f4c0a48045025a000404580070752014c0048d1915f1002662a84d5001603140c2867b0cfa19140048c0f0066077419e8c4518b631a427b400980920ea44108205042231146218b9b0149001e0028b59027e2f8c09d8bd3029201d4096800109aa002c62c80cd030a19ec33f86450d76002462a8057077a36940038af9140e00cc00683fb046a303c0238c44800f31640048c55077a00145ac813f17c6000426a800b025a03340458d9718b60cd40034009811600247078af8801300145ac813f17c604ec5e9814900021354005812d18b203340c2867f0d7619ec3228061001200cc607800d008e1002006c3890746034c1fa400986a23162002c001025a13540028c5300122be40068be300722f4c03e804318b201541958a07069e0b1c62d852b2029015605e800b1e1201cc3238c5d0cfa1cea021c03917a600345f1800915f2001462980010086316c21c836109ee0e9c182852f15c5010e03e80bd025a1354005808b0086014c62a833d1e12190c323864d0cfa0614673814d18ba31441e987a50bde310c0438c4480a70d547894043806202f41c483a70112348c3288c5d0cfa339a01cc00d0106000425e8fea801b002457c8031000a314c026812d0002002c09b8bd3001a2e54716803918b20b2c029804307120e341c28c5680a7316457c834f0eea281a01cc00b09ea13fc68b8c5d18b6315c0a9849b18aa1d0c1e88628801b002c0a8800d09ea317469486610cde048424d8d1718ad00360738151001638e462c8af9006202f4005864b0c823c040448f0918ae0e241a782c91dda316a004c20d001a3164000800518a600240458d9718b604b426a800b1c1e315419a83bd000f001c7088b94800f052c86b80070cf100360028d1918a500260618d1918b1001600280bd017e083457c4005825a000426a808b000a316c0068b950012223472e806f18b2315419583bd030d002609684d500162be46508c5909fe2f8c00490d6801b001462d8001025a1354005808b089231747088af91942316427f8be3029e0614004c67b0c8a37c2002c12d011600145ca8009001a00565e9846b0072000426a800b0692010c65087091e120e2462c8c570c8e0f3c33e8f2117c613d4716860105aa0dfc22f4009800a2e54096800918aa0cbc00a838907220e3c62c86ad18ad005601c800b0116010c006ce1115f1002609b8be3000a2e5401c812d00021354005800907120224328867d030a053c03c4009826e2f8c03e8039025a000426a800b01160034044864b0ca21a5433e81850146053c0a68c5d18a20f741bf87a50c4a315c2c19072800b00e409680090d4a1944002808918aa0e24006c38f0ef50026096800109aa002c332867d1a52435c5e9813717c50016160832f062e0c4c6f2853b0796315c2e38c5e8003002c045806b065600040028c5300120034096801507120e745ac803900862be41ae8e1118aa2e5402980890c9e192c33183c91a5216ec62e405380d60004005832b001a04b400a838900120e745ac800518a600e40218af906ba31544468c5b011638445ca80a1017e3e8c5f186a5026e199405a40439e1202f4729401580020584004400d80120004045800d073a0262006c08b057e01ac5ac800100120f3c021800d002a00a4035832b001600140008009079e022c209805307120e6c6228de703e207ac6218ed10385014e0758bd300d60cac0058f090c86193405e800518a600e40008009079e022c20983891bce02240f5812f1bee065c5f1404380c20154021400d86562d640058f090c8619340458c0f08260e246f380c103d62cec6228df70d0d002602a808b001203a4708800d0087010c080400d800a314c04580091c222be401a8c5700d60cac005812d001a2d6478480bd071e394a006c009001a316c2248c5d18ae0004035835b18aa0f0c0458e1115f20014629800b027e04ec5f18bd3018a126c73f856710a500360068b5900aa0024029808b00123844002846b00d60dbc0068b5915f2314c096813f17c63fcc03cc45918b9014e0228d30801b022c02a80091c2200140358af918a6315c161832b00161c2405e838f025a3a1c2938a23181d) (ReplayFast.packedGroup 6 0x2b41c0836506b20d8c03380071b96423c00688a51caa3b845f484610a66186c30f909b163a353a006d0ef013a2d946548ca3071a003200ec00b0a72187c8148fab0a6a196c28d806503d22dbc47c82828017002c0208d33014e007406e802106d20c742ed402180420104699836713ee02b42e0835f06ce092c29e402186ce27dc0038014803b002c0208d33014e0bb42ed401580ce0272007cc770a8233a2006c5671455002e12580291f6600260f480eb0505001e24785f9000e2f3c00383f3091e34fc30d800900162fa446c909b0a61002e247881b1a7e186c004800b008234cc0558273021d002e29c853305fa426c05387648013001c24783f30bf234fc30d800906de0bf417b837107a6104c05388d90d461d942298d430a650026003848f06de0bb469f861b10363f64230853304e63cb42ed4007800e34fc30d848f1036002469c824b0a65002622a8b4f1a7e123c2fc881b0bc603a428d8f2d0d46092c84a4007891e206c1258323064234fc30d862f07e614e400390d506b20bf40048d4f1d1608640e58adc801334fc30d862f08ae408c00487490a5a1e82004c0fd1a7e18bc811844506b20b1c18680111036114422b824b20ae3c8c12a8b1a800f146c299400580ce43ba000c001000a00246298015172a03a40038c590306235c5928af90062277c5ac40078012000400588d7002a2e540048c53000e316c0028b2515f20d24007803317c5002e0068c5507a200545ca80e900120014000800b0042352c46b8455164a28c400e4021801a31540048007000a00041688edd165500763d78ae28017003462a808b000a0004202809916b228c4323867d002a2e5426a800b003a2f8c7908fcb17a500761e88e1c802b0014005801501d62f4c01a83430042007201ac00918a6001c1a38c5a802b0024629800718b6022c00a832b06920a0200ac01517a600d40ba8be30012314c0038c5b000a000426a800b0116003c323867d1e422d6403d8045012e02640808051151900d600a8bd30016022c69486650c8e0afc019c00918a60014000800b011635cc7848c5916b2140c04b8d05013100563e6801518ba001c62d800d18aa002462980010016022c5f1850700662be401a806701a100ce01f8e4e802b002400380050002308c76e9066801f00d483e400d8002003400488d6801b00140068b59008a0b3c0038103001e022c002800d16b2025c2d383110012314c000800b08c213447098d2317a6059462c400d800e0c44002800109aa002c0068c59002a2e540198460801f022c002809916b2003462c8311000213540058015172a003c5cd803389ea2f8c0198fd517a500ce7fd8f20802b003462c800718b60024629832f000a00040058b2515f23c24320869f1bfa317427a816d1bb22f8c3a58014801f001c62d800918a60cbc00084d50016390c35286cb00ce120a006c00718b60024629832f000a000426a83bd0306030c83883f48013001c62d80050016002462a800d18b2035c5ac800f18ae055c0a3400f801a345c62c400d801231540038c5b000a002c0458335001a1adc322800f18ae00cc5ac8f09057d00ce1d18098801b002462a800d0066001c62d8335077a0f9400084d506862be406483f507120dc46784033800a2caa007c00718b60cd480f400d98aa001c62d8335077a001400084d501160034164805118ae3a2c5ac80c30569003621a842918aa001c62d8335077a0f9400084d50016120436386c90d3e1adc6f28c57001a3194283400d87b2425c7ce838916b2030c1fa40098012003c57c40098012001c0028001001a31641aa848d01de10d40198fad106d00ce1aa83d101161042006c00d16b200243d180318016001c62d834f1e12192435d86470cfa190c32680bd000a000426a83f5077e0eec62e8c571936020438d8bd3188a3c8416b8be2801b001c62d80050016035c62c800f15f203241a7800d0d6e19140198c0f1b7e1002007c04d01162102004c00b0116039407480eb172a2f4c0a8800916b2003c6e186670d7601c4006c00501ae31640458099000e316c00084d501920d3c006400f86b2031a004c0e9172a03ac5e9800b00120cac1ac8af900423c22004c0e9172a03ac5e9815101ca001c62d800109aa002c6e186630cca19ec3238f2117c601a457c83531e11001e00280010012003c018800718a6013421c82c701de33bc67884bb0b4608741da40078062022c32d8af9004a0d2c01880070116002c3f9880f047208c2018c0070116196c57c800f16b200c405e800900160cac1ad835700c63164629864506f208c2003c00f16b20024045865b15f2002c0f5803918b2001c19583571bce0e44629400780723164004808b0002196c57c8445090a31741df800718a601347d98cee8073022c000800907a20d6c85b84f6801f022c0008005012e02642d3800f09ee3162007c001090a00040458005013212ec04b865b15f2003c6298007077e31742778d2e801f003c002804500120b1c1ab80ef01ca03a40758b9517a60f1c0ca400f8002022c00280990976025c2d3865b15f2002c6df820500760eac6228c4309ee31742808f7118b22f8c1a880768013022c000865b15f2135462a8009001e316450383bd0192001c629843900720e241fa80d90d6d00ee27484ef075500e60038c530192001400084d50016)))) (q (q (ReplayFast.packedGroup 6 0x10c13c8a8d063a0bbc7158ee111b1017632a861f00de22fc010861d090e092c5c78a8d063e017418e80e106d501be01088d7090e363c6ab810b048201ba085c021090e355c72f83728087092c7b140218caa187424388d70006107c021810b021a3d8c07b8ded021e0082086c00311a6042e0218d8f11ae121c120865b00df207c1b740438caa187c2608d8f090e086c01e814306e5008613c85f90f6100367e9802e8007003409f81470006180420f8d43090e2cfc6d6810b14621db2001c4870c02107c46b804b1a86000c4c4831d008601646a78d1b1c560daa001c487083e36b43028efb02160434001401980ce0082006c0fd028e3954243841f003210f47ae806f117a0032037c06f027e3d1a00cc147090e04fc300841f0c3e12e421d88dd1f16230c3de852100320b4c02c80431a36353c7bd4147827e01bc41b400d883e3e2c3b987ad001904fe7c585a5037a23744e5400d827e042c300800d084e36b40a3824b21c9051e09f810b0c0200342138dad001635a2006c601084e042c09f8b15098a03ac23583650916123c0068e550332093413f828b04b22b8431f80218df61832006c13f090e122c100848f08d6180421380eb05b606c41258b73001a1bfc0108511028e0a0c0f2826f143a1574218830f0d8622b437486ed0a520a7c2c3414781d6400209fc02b027e03dc5a84141884e15345b9413f884e180409d8b7321d206aa09dc273004d04e644f811e825f0bf419185170cd5048650e879b2099041e08385610ace2192083c8610ae621aa082c1cf1591040e63690f308c102fe05f89e308e2273a077cdc11c56086a073c0e921863c3a072c56f0139036654f8d1281af30940ea8c4a81ab3d9c7e040d3850e37cc15240c9855608ec06440cd95b6302c5c440c981920332068c0d103aa077c5f040d197b207645eb40cd8fbe1fc40bd87f8819321ec42b887480f320ac06487f300f203344028025003a203a066c82f04a61cf42b38573105201ec28b82730e720932065c1bd21b9032612980c30ace20a2063cfb9018b15cc03d40c381823ee403d40c18ae6094a009c273002502fe23d8475006502f607c87648177272429b40b589522c1200ec5f5003902c65588c3e81530bec0db40a7896610ba04cc631013102962538ec080b3109402c40a3850e224a050d05b0aad026e5188b26813302ac26640978a2e169452e8063123501de134826b034601dc2b5408d8c3a43da045ca31165a40ea044c6ed218102060588e3280f701ec040893b051a02244f0808b19ca35dc44b873101fa1b844e68f65104d022e044892113c102260408a2113e224ec14682530112225c04589cd21d612d4685858d00721e52045c2530f32159c23b89ea811303f44e68081144227c4316893b04a602244748a0313d9022649d828d0bea34144f689c513ae42a41bb872b1d3e1b440f290370945020604483150112094c4f0808104e6105c126823f0116225c1438fd70d1a19cc6cf811d04fe2dd414589ed153e43e2045c0fd104e27342388b8713ad022613789f0810f159c129408193c212944eb407b804a25da03cc5af04a5006e28a801a80eb164c79e407385da3df2038c4ff1741009e2ee800f004e092c7c38add03da096413e89f91611009e012802721c23e1c03940279f0e003c2008075049a01c40d2804b1462072c2ff80270dbe24a428b883680eb093403881a51462004403a824d034a3e1c007840100ef09740e540759f0e00948708073801e1002038c24d00963e1c0078025050603ac038807321c21002039c24d001e28c4530883c801f0094122800f00e31474126400f804a380c5188ded03da01c412280d5001e3cdc41b400f804a091410181ff001e09fc07588370eb61e5c159400f804a380c0f682450b8607fc1018e5f207a096441b826f0f2e30fc15982f1013a43bc3418329167a0d44007407193261d62023cac5008d01be2448aa480d717ec86640699dde364c10a406595ae21c2031ca2d0a6501862f98fc480af20fc77b87ee80ab1b4c1854053864617f423485e112350146244881a809309346ad80eb20cd011e0e28000808739ac22f40419f76437a01cc4bb1d85004e4ff8fb3049a06ec2fd90cd00da004c0da803304021edc3c3804104ba1df43bc860b0c1e042c5b980eb03321e2430d861d08d61d742a384c505060794102803907720f9427086dd1b3a010c2848f6f055616bc3f54043939a094c48389d08073103484b8038808309340da81bb0f0e1edc7d985fb219a01b43a98b770846183c2268f950e0616fc3cf840d1ede0604668401391e6004a01cc7450f96270a019ca3f0066240c2b98a390b4a06f461f8038807707fc86f40338066019c5204033947e00cc4c78f670073159c51d4033947e00cc4a68a03147900ce0198a3f040200d61398030806709bc5204031847a0a1414d81eb049a09140d88a9f0b3900761428239051a3f12006c00d13ee002c5188536801b28c400685170016068c39c8524801b1bfc005c01d0bfa145c4fb908f00420034584800b1666372455b8283023e33da010cef91f31007600e80070009007600580210b7e0072010c00d0016091470285c5213a2b2200ec01d03c6077c579401d96320784614400d800e002c52e8fb50a2e072c285400b9462002c6e0801d2136036c5b882ed21aa) (q (ReplayFast.packedGroup 6 0x9dc4d085671339031e06988b2818b019c06380c5019e034e2b388b4819f0a24143891715b2236a063c0c705120a1c48b8f6711b5031e43c88b7050a3d9c44440c592220a2445940c39caa06f456c826f1439030647d8022817f156c072407b8b6a16c4543407988e2018a021c0431e5d00a606783f3004600a2031c4c7029100a601280790ee200a406280c100f630fc28b806310b9021e7eb8693021901e603c8087112a0a1c05f8253047e21244f2408784a600a403c80bf0186021c0a8828d0f92031c47340c38bd200aa03cc0bf00f205fc14680c305421a2c67c8d7f04a642a426389da81870a6c061811f08dd030e0618028817f094c01480c70536091412988cf047a0a1449c808700f205fc4c2868d02a600a406980c520662ecc03d40878b2a00a47dc87da805300a403d849d010e24f44f1802900f600944bc80bf051a179c4d480fd113102fe1008087127a00944bc828d13c617d405f807881cf179c2cf87c88053033c043879d0bf203a430e80290912107c82a8f5d05e6039c3e34029810e24f4067862f12f20a341298201139e17a478388eb039e06f4067862f0f363e1c01440e9804a033c87b808712f201e40438201127a0a342fa89e3017f05fc05f8681098e2762069c20101fa20ea062c253018a034c012802321c2187c30d80cf1d9a25ec49f88ed003a16ac77883f081a7009401190e10c3e186c067857300f63b342b380d312f224f450188ea81a7186c16e85f70a2e41647d440cf80ce008c012897f04a6033c14288f111a606f406240cf8046250c129802512fe08fc42489fa819707944a24069852201a2064c725076d02ee02a8022810302044b9857f132902060338997000e26442b9899480e3244c5f484611f4e3e346e6406f829e2d7a036c4bb0e1901560978f7c8047008c00482530ae601ec0de81b9038228c402a827302821a0a02ac0230012094c2b9806f00f501462cb85e7047e034a014c079033225d45704023a1ba009a004c00900463e1c0288055027600a202ac21f1ba62ef2028c0cb0053008c004802500da1d14279802900e21422014c05100520ec4028c051049a012c011800900da13cc3a2860100aa01ac20682d90ab21c0a035c6011c36020202ac0bb05b21032028c023001201b43a2802500a201547d9824301922c3202ac02500a215e4174405180a200a6036802300121d146e9802880a3289c41b40298012289c5de80288047008c00480550bfe0144035825f1f5101ae28b85ff21021c9421a8b55146214aa028c83704e601440354055950628bc0118029001209cc513833701d22c8a011c0cf0bfe01540118273106e30fc28b85a308f9033e01180cb84e600a202ac60100aa14b42f180551462139a02ac055004609cc2b24055804609cc41b852d0012153c809852d0e71008e02a900b146209340e385ff2096008c05d8b6280470c0c0114055849a1bfc300826c805309bc22540098012033a00bc0670061002616380cb002e00240b2401794620b1c00b8f8b035a03f445c40178052005c02a908481970b1c0138a3104e6032c15c8a8d10850596518804d005d033e06782d3149d04ee1398836819f04ec06741419236145c0e140cf82ca033c7338a310282071c2a4802f205e03e483340cf8c02399c51881412016115406741658ec201b6036824c82c30bfc0b04163884a0c747d7416189263a220afc1cf1b260724379909282bb05740bc817713310576408817b1099056e0fa89a082af297c4278a5482ab08ec11f88da827f166c0bd9007027d054e54f8bed0dc606640a8c0fd0401053e0f18b42806b081c58f401395b226340a782010026240401a8a34829f18b424b8d8682970f4c0b441479e920094149840b08061c4a0a1c7351fbd04fe34684ea80873e3c03a403190e6051c42f8043103a00c413c880d1f660074400403190e6010c40e8567013a145c0a1883f0bfe3ee44008f8b109612cc01890a70611010e021805784e23ecc43f4043804a217c4388143029621cc40685f50ace02747dc88010476010c37e872b0b9e3b6c84c83e516fa0a2c262843304fa319c42581e50fde015c7fe85e9051207e2021c873004a159c04e8fb9100208ec406885f028620fc0a580430e5e18ec2e78b7d0866212c2f484b30dc60a2409f87ee808736742fa8871028621cc76d828b04fa0794021414390e6050c0128f79029b159c04e4143903a050c0a682851001050e40e814d100221cc11f814f01fa050c42588550bd2129c2ce414f903a053440085a310e61fbc0a7884b216a121c013414f847e17a425a859d0ace06c461f809c829b06f486a8026829721cc2c7887082930f6c1ba86dd1d39051e2b988668287200401381b10366002c433413f8ea2143208bc0cd0226045c560410f8bce1e3a086c5e71ced042e11f902a81c3124417c402b81fa00ca011c02300562a34606406f946202ea032c8d7090a03f40108003083e01bc07085071c5a0192070c06f0006121402e90b500423c146d1874c80df01740018485216a235c01082f30b4a35f407e841f09a23c44037896508ae145c2238f0f12c600ba037c06f04fd01963eb806480df2afc14c406588c22dac231405d804220da021c87100ca3adc43940219462008417586df01fa230a010c4870006235c32a861f0c3a008403788bf00ba) (ReplayFast.packedGroup 6 0x1760078a770d5e01745234085887e3f2c12d827e80b7009c45c81e500b6363c4d6405b924e2a2c11d805b118a0a2450f809f010a243c54b8a99048a0a9c6fb8f1104fd02d67eb8a8a8143028401284c51755028607e8e25148e003c5448a1f159a02d466c8a8a8127028408580fd01261794100812110f9024e0498a768143219c07e8a4714ee031c30b810b02fe3d9405086dd0d021afc2ea842c82170a2c13f811d001e29dc433817f01fa291c050849e81b3021c2d380951516049c01ac7d101f2398401785670b720272004c10b143e2a2c00480f911a600d41414009936a186c00784a901b212f43e8828304fe0a2c14b8f07124e08241038145031e290c004410b801e021c759810a810f2a2c50f862115122b3404385af023a003c84388330daa1b5c2e986ed0e623adc77a862682172a2c25e8e8f136a287c254862101b23c1c49387d115122b34801809d01cf03cc07c85b90019036607e85e4819f033c4628a4701a71abc00740cf89aa047a063c4d50e3902be26a81be80f3003c26a8201148e1abc03c88c4812705fc433408781fa291a038c4c3012a021c7128139012500e623f836b005100762f38876802717843db400f801e00a400980d3004a003e007848f155e004c07380c68027033c0078013109e02bc14d8070802700a4009810d019e3ee40738029003a15fc48a401d81ce00e400780fd01b202bc06785170bee00742d5815f0aa1039e003800e81b302bc00780cf07e625444ab8fb911a2166c4a582010bd22a8c40340cf815e033c4ab856712a9033e067803901b2039c3cd891081cf046406cc56701b2245400e85b514d903860bf8be081b3033c3cd8038819f004c09840af801e01ae5a780228027004c2b98a6c802700e4007810b0bf6148c03590dd01fa0a6c0118273015e13f400980e1036209cc01185fb0a4612cc1718c3509c6147c375846b08321b844378577131216fc0b18cbf098a16bc6d78f651eed01ae087806b0ae6255a035c039001e148c14d80fd21ba09cc07c80e7048a033c70d806b091a1c5c43782010516036414289150ace2442070c573142102be26185a7012a038406480af0571048e2bc8028823715c4014410f849e042e14d8579024600a400785f70ffa01c6191848f00e1039e2cf85971229038604a85a71b1210141be40c581f60382007c067001d01de1388637052217fc03b400f8276003c5388fb9029901860de8b6f01e609340048fb91122079c8358b69039d003e5388917018a1f1401c8a6f023e16bc00780e710c6268c3c0823d00c23f1404e85d11e0e10dc3e040e7801e00e408f8a7114de16bc06285690f8a25642fa80e7146e1f042f487270a1a1e02073c0fd0071003e01c828b01ce047c4c38039110e18c425e8e730a1e122c00740e7851629c453785af122e03142b48a1313461e04821823d04fa07940608a370f8217a42c481f9071a1b6a062ca710b6e299406282f701c9031601c85b714ca0c043cd80c50a32146c04540c58b6e404453240098052009400488d2810f06247f0405185c617640534039827e2b64097814f021e2bc406280510216053c09f812f021e213c01c811b040204d44058201051a039c486817b010e245209ac8d1126a254411c8d6502f6413a08dc14912a504665348a0314cd042e01c88b10ae622d2028c13f025e046c4278f67029e014445a89571342050452d4051825e008409a813f02363d9c097884f00a20e240f580c5021605741008597010e02044cc81191021042e09f812f0236213c10081350b2e3d9c0a785e7018a22240858882823704fc56c810f826a043c09a811b026a156c09a8597029e179c028813f025e03144598955047e0a34204902b135213146c488ba829f04fc13989ff025d04d609f812f007222c45a7814e80a304fc097803900a222c45068135029f254c09881498a763d9c0ab899b028308a4672868b098a33e424790051fcd04d656c899b14c608fc098853b10de055c23583ee8263298c2b38a5e80a30144091c57302371584534410f8ac22672028c13f025e213c2108f67018a014444e89831422282c0bd808680a304bc09f884f018a046c0878693024622bc52d80511099048e09f811b0ae604fc09788b504522d3c4ab411b9ece202a08cc5e70c3219dc31a866902f211c40988eab2176046c08c813502b2107437c864b0cda048a09fc067007204ee2db8a64825f00a401c8579021b15fc53140cf82aa056a01cc0cf0052043401c8fb90ada29a2086c0e5019f00e40de800a8073019c01c80cf122e22dc53888fb047628dc2f48567013a3de450981fd01d306c400540cf800e00e601c80cf01ca1c52067c039004a008c014857f048a245450888b512ae26840fa80cf010a0a3434287c88073019c01c80e9207e25a417040e9807203942ef8161115503962bf802880730094014803901a715fc4d04039804a091401180670072039445280d303da2a7a072c0290afe43f451a40398b46009401180670bd2034c072828d12ae220c468813f00722542072c5e901ca21e448a905f1a1503962f4905f0f91034e48b8a7120863c1a067cb791229031606980c5019e019c53240d380ce16dc067c0cf116a031406785731161033e56c80c5050e031e405899a818b03147dc80c500ce031c14380cf013a159c53840cf9f66))) (q (q (ReplayFast.packedGroup 6 0x28c4030817d0ac62e02023c02b03160a5c01584bd028a00ac01a8283040a234a021c42514620a0c0f380108057003c03080090092016c0c180430056056c0868151098e0ddc81280e70029010e02d802b00c2002402485af0086053c1bb87cf0de203f43608191014a00ca021c0490b5e018400484c705060794759858a8057047401580610012043402d814f01fa0644019841b05760122015c051023a016c2638049008e010c39586d119fe00ac036404380c2002428984c7213232640a8828b04fa079407e8043019d0146263811d00c2002403180710daa1b4437686dd00a203f400b8049094205647b280ce80a30144773407180c60474015804880c703f4093811d00fa0184004807f21ea18cc148807100c6046c0674063894a0464031407f898e055c67f86d50dae1bb4398804902a2045c4838ef50c5500ae1bb8cc5210e00aa036c0fd02ad016e51885a70986025473180f901e6398402d8741019201b41ff8407013602e409290410d22223a036c025201901a604a85a701e603e4730802f033e009a01ecf47037a177401e840b1e8e16940b6806d006a18c476685390b4a237417e8e8b05be297442886a300fe04a43a7403d9e8e169436c816d00da00d400a800f00920e0c2df80050152090404c821b00d200f40ba837715d631c2054c16d1e8e169436c88dd017241047a385a50db223740b68181017217740548005002a012428a800f016a07942c386f10d823e34283846b180e05720c0c193031a02e20bac56702a105b67a384cf037a17742018f4700da16fc7da8519070a0f8a0b2c573019d0146028804882c327dc004415d802a159c067415598da28cc3fb41178b5e0542088c2e902360aaa066c117019a2f140888b488297159c4d7402986a200a20a4c33f0051051e1a6802882870cec01441418ada00a209fc33100510466236802880ff01fc39b406194620182085ca310a190266056809881b30304469401981b205b400c800f0956057423b40d9831205b46c78029002a00644b4855f0011006608c80490b5e05841008d8f004a008c00c81750e5203640854119829a12c408640d98962036200cc0250031019e20d86e480a3144c0f2807480930464033804900ca01440338049029204fc0b28181029633940a041198302052c0a381550232050c013418181fa019a0a3c0671b1e009a0a1c0670092052447d80090472295a0a0c0c10281019e007806702c601240a4806702320a140a384a70bd21b8c34689b10282008c2f581b10366002c004406780ce050c0af8fb90147159c00a4067828e129c2f480490292019c0a581810c3219dc051828b027721f40bb80168147052c024814904fe0474051801680cf04ec0308050808f019c023403180ce00c2050c0670141002603380088243019c090419180ce23d20c4c067096d061e0338710830b019c14a417d80ce05f20c1c0670f15060603388ac82f7019c310417580ce40d20b6c06705c105ae033891c82d3019c192416780ce22920b2c0671e05058e033904c82c3019c7f6415f80ce28720aec0670ead056e03387dc82b3019c4e0415780ce28220aac0671451054e033898a82a3019c515414f80ce28620a6c0671199052e03388ca8293019c4df414780ce29420a1c06715250506033896e827f019c53f413b80ce1f6209cc067126d04d6033890a8263019c499412f80ce239208cc0671261043e033875e821b019c540410b80ce2582078c06712e103660338884819f019c52940b580ce02cc0368a1c8167019c656409d8d9e33e44718d7680a71314029404980ce02cc0248fb900ce0534549405f80ce15cc004405180ce02ca024c067016a29fc318805f001201244c384bd03de051c12b404980ce232c498805f001206cc2f380250092363c45c81fb14510126033805f001224c419389f3016a29fc48e85e70c6a1b043738a5103660094318804900a228a424584bb0c2610148848ab280bf019c01280b514fe24c447d805f14a22a4c8268a290bd208ec06788cb064e2e0c48785670362079404e8283214223e2067c067016a29fc3ec850c818f019c00f8def001102d602e8067004a2a4c0a684d5023e2bc44d640b38f0a0022057c067126616bc498409f813e24ac11f88e0813f08e411d89b8812700bc20080eb1bb6428a043c1b90a4902160d785b9002101e66eb8dc1043501de72a85a7097610141d788690f85017672a90bf00ed016e73080f3005d011e4b8896f20c6252201ac035110e050c0b780251e92158c5b68024806b09047a48191097a3a3c10781450e6a1cb40a58fde8063093c023809c801300c400489b50fa200d428680fd14ee033c03c80ae806b00c40078009136a231402d808500b90026049809f118a021c54580f30536036400485a7012a00d2049c09f01262312043c92704720a1404f88c5001e03f40188a470bca033c253841b14ee247475287190c6a344c23586cf0d820a2c052827f05b6021c5028405004d0286142891d0bd5027e50e8031025a027c02e805a813f04b43e8809f00b603fc01388c301e1027e0188177050e291c491868d016902160128021148e106c3e88e250142122c50f8a89151609d4012802121a6159c2d7809d064617f42dc809f123606ec0188103049a09fc14182a9010a440c05982a703ad027e28885ed1fb1) (ReplayFast.packedGroup 6 0x56c238817900a61a0200cc005004e05a401080f10b7200c2002c0cf0bd200141008019021a1c6400f802101e2003c263841b01390016002802b897600d4006401b9f7200f2009c41b001d00160a880cf000a002400c85e90966061439086c50085001606785e900320544259800d00260014098802d004a03a468440058092006406785e902a212cc38f86ed1f720054002801b001d004e117800d004a00ac009814c8057033c2f48151096600e4015402d83ca09f4145802c8073012400c85a51f7206f400a800501960852015c12d005604b40068025168a145c5198100805b00340128049019e054425985e900321b8c395802d0a2e42440678151096617a400680190e4e174c2fa8f3501e20794773402d802a001478d400d801a007a00cc0190165008602e800c8033057c0908019001a008200cc02d024216340128f79002a058c71281bd0186434c7d9810d0b7e001403c81cd0032005a016c58f0091006672a814d01e205e40e28beb18362c1c1588a16801b003401c805e801b00e40af80090bce003400c814d02b20a1c38f86350c321bb43608677007e01240018023001a053414385e7003200b4086804505b6061485780770106081481b8132808b033c021c0a5001d00fe01c815f001a006400485e702b2053414380f1051a04ea01cc1bd0092169400687c31f72005c0f28015000a00e4145803f204e16b201fc14d02b20a1c0bb869a807300e4006827f01d623e402288391bda04aa01cc1bd01b100d600f800d0c621c347a385fd14620094245832300ba040c13084d6803f007c013c013004d007e001801f002a159c015c019019e04c40b485e9002a01240b180051e4a3bd44a24021803e00640c38167048a00540248163000a16fc553802a803f007c28b8a3300422c244fb8026803f006400180090bca05ac00f81870ae600d200fc003003d00d6098857b02b100b64d4902d0ce900ae38f80890e31007e869903b14b23c42001c01f004e121c001841f1752007c47d8f46804341040958282803f00ac2fc8489155e000c20f80ff159600b400f8021048a38cc6ff803506b22b7200fc02d0912000c2fc8acb083e00d4163801f1c6100b60168035811a4152016c5f9083e03dc07f836c805712542fc84890006107c07f80f715963e842f1401f816e368c5d2400381821804001841f01fe007c004841f0006180407f80f7003e28c43b98f32803f38cc86e4013946200340098035023e00e430f861b09162ae2009c00f01fa00ac25385e9001a047c0488121007e1c643668cf9009200b4009801f02b204e42fa8edb0516418400a85170bfa09f45848308803f004c00780fd0056129c0168049024200fc2f48619003e010c2d786db01460f9428b85fd0a620b6c539846b028e02c484440438d2626c4078403f801a047c048802d0026007c14280f911a605640dc8567011616e400a402d805a40045188013003e00fc142802302b20154051403f824203f401585e9001e129c016827f0516007c009800d1462400401f81671a2500fe0ac859b0e3233e473d80bb002900b601f8a4f005900fe0938a31017a004a016c127001e03f40158a310026012409085db0cba30fc36186bd01120052009c02d002500e6055818b024a3e02016c039001a00b201cc00f0012003400f859f0bce267c01c8153050a06cc2f584a700d900e6006899f00920ddc2548009001a007c2d4803f036600e201fc2db05c6235c01540398a26167c4f48ceb050a056201ac61b001a031a00fc00d006a23f4098801f0ace002400a8f79004d00d60068131007e0e2401a8013097a003401c90a3149202ac7bf4039801a00d401f88d3036200e400a810f023a003c09380fd0b7204d42ed800900ce012201fc035001a09142cc812f047e00e400a83890bfe008c02480af007e047400784a106ee131430285b9026a0e144198c8b0a26429c0b0403f801a40ec14181ad03520c2201cc00d0ace04c201ac10b002500ae06780a3004e004c0488081001a04d40078a31006a055c254802b00e61cfc61f4035801a3de4016c01f001100ae00485e503660282009c11f001b0124006802b006a004c092829900c200242898591001a004c015803504f6003c092811d146201943008039005a0544067837700ce20cc0d88085000900e625e80350b4e02547ba80c909ca380c1c3402d80c20024289859100260a2c0068127001e04742d7802d06ee08948018419002a03e45d7402d80c22d32009c0fd001a003c08e802b14620184004827d0092057c0f28513002601a402d86f50dae340459b401388360592006c27f0056003401c803502de28c401682832146079c009402d8056003401c80f3005900e60b78035146212f47f2803f009a063c27884f52146264c1ee8038805b00ac0308035001a05bc262828b0012428c0248baf05060794002858a801b00ac518804301f603d4006802d018a009a021c02b146201a4023804300c2002402881850056018401a800901f203cc8518baf017d0146015803500a205c4030817b0516003c004828303ca0124289805b0de21bdc37a86c10d261ac405281570102033c2548377072617341514051805612f40a28051010601840bd800f00120a0c02481e50a26016c37886f50d821ac4052815709520e5202dc58700ea045a028c02b008e)) (q (ReplayFast.packedGroup 6 0x3400d8dd7005e007c011865b1b22037400a80d080370034145827d005e000c00f8079164201840278ae1002b00440bf8014801b007c21f802f002601e40398067004a019402d868700c20154071800d0992004401390b100bd004e017801f001e015c32d400f806e375c6c88bb0801b2b3c01181e117b5000e0018061003e0004017843f006a002c2df8dd7006200e4066400380060114010802908e20104003801f000200bc01a804d087e01bc30d8dc10436085c0dd802c800f001c0068075003e0004017843f0016158403b400d8006003400382b700420804007803f14ea24944a38aa2801f001c0068021003e048c2b0802f087e003c0058030801f000c100800f000605fc00e801b1211003e0018201056e247c4af8817050a40aa006c021001a001c0728003008a15cc021803d08e201f4023800f0646018c3bc802f0aa90036003801f001a15cc2f48075002601b448c801b88e2003a009c0030402166c142902b00964142006c003040200ac00f800700e200cc0bf8573120a006c02b80130019003e5c3800e800f00ec00380e480770084017802b0aa600ec02f802301a101e60118adc80a310fc005404b82fe256a01cc5b1007216d400f896c8073012c2da85b10071012e02581eb051a093c2d88239005615840e28141000e21940178c470042015c00980e114e9012e2b0807b049e16d42d8853b0b56012c4978021037a3eac52e879b1b2e0734004404b925e06f42d28a5d0f3601440e6807900960022009cc3b0025009e013801280370a1400d894f148a0a342cd8aa110f90056014828d12bd004600a801080130054004407d802a052a03bc015013d001606a8004800f001c0024075802a098a039c0151c0501c600a881280db0054380406b802a2022034c0150ffd019e00a8dec80cb005486f4063802a0ba2030c0151bc1017e00a82aa80bb005476a405b802a3da202bc0151029015600a90a280a700544db40519d8e0012027c0151cbd013669f8004809718b400240498bf20012023c5f70009011600a8080808700543bb4041802a1dfa01fc015136500f600a89a4807700540cc4039802a26f2018c015137100ae00a8244805300544d540278c0e0012012c01505cd008e1258012802f008c01580150052007c26a8031122600bc13f8017004a196c6ed8dd7015a003c26384d3178231d46048ca70226009a012c0250071005e00a8016807300bc009824b1f6d0096017801304960092018c013049600a4018402d800a06942fc800700b2002c29087628053004c1258015003e00bc40a828b0cb600a400a8ac702de0a62011c023005700b40154031805e0424618402f802a007c870402d800a0004016802f091e00c201ac48f000900c663981db03b22d046ab8ca4805f007c6c9402d8516007c3c18025182a07640ed8c251bae2bb2012c1d503c2077c5808dd701ad008e00a801f004a008c015828b101209fc3e680108057004c125802b005a2ca46188dd7042500b600a802b0026092c00f881521c2196c58081d515d900ae00a80130496007c015881521c200b40ed8c14805b00540ee81d30492312a014c013049636440148b29005707846184029802a007c40a88808047004c1258115022600a40118bdd15aa036c0ef8bf280530054009824b003e364457690e111022c0406f8af4804f005400f8251053a200a012c0150026092c00f8a3121c210fc5cc8b8d004a07440e980ab015a2e9c8378abc804b004c125865b171a074c55e40238cb62b52010c3f30009007e035800480373594215401981ca048c432401595b20012009c00513fe0002008c0050002125c008862d027a143a008c31500090006000801500263e1c00881d503b62ba409f8018802b009400a801e803300141f985f91f0e03f43f690cd15cd000600283f30bf2004c7c380fd0022009401190e11462000400c8aff003604fc3f690cd15f9006600f8011004a008c87081e1029200a463580191825007e0098f870046009407e801121c228c42008add03e6007c00dc00507e617e40a4813f02862c0c00d8afc803f00140098f87004a008c8708add08020fcc2fc801103e603f451881d903b604fc0a18b17161e006e30387ab0a5e1c9402790f50a5a3aec3da401981c60102009c00500260fcc7c38023004a438400c8015802a091200cc1991f7a03941554013800a0044012802321c23e1c56e85f907e6066457081111f52380c2e180088023001400c80130bf239ac1f98f87004600948708a310036437c701824503ce0044194809702222b8200dc0131f0e008c01290e115b9006600283f3004a008c5248017826e0662009c24b0025005601280230075004e002802500464384518824d009617e440d8e6b20b211043d781a701d6428c6f68092801b00145f6827315de205487080d11c563ef2005c005091e18e2004c19915c2041442d8172800b000c002800900be015c0064009801a009400b801500260024043800a802f159c00240138ae600160678027029a005c00280d3021900160678027001a001400c8169004203c401286170056006c01e801302a20024053800f0d7a0274262848b06463f6c7ec815480330034002802702d2053401080f10bea434c0128617019e056c1268031037600640178017149623e4076827f0516007c5bf810c803f) (ReplayFast.packedGroup 3 0x400f843e800300bc00180050002041c0058018800b00ac00f81bd000a1e6c6eb805d00420022001c001003e01e46e0865b00ae000c003883900d2269c1d240078002041c03c800b1f0d000e00080790cb6037400b80231b22034400f80ad1bb63e1c02a80111e22134c03587ed09ba137c47b835f2036041a000c01f000e10fc006801304fa079c0018dd71b8220e45188001009200d402680590c361484077808f0ec5000e01780790006004c13e800d005e2c8445140038026007c017800d000616bc01c805312ce0a340078079009e172400b40138516004c00f8025005e01e2006c001003e00bc02840038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27017 : (runProg 6 (evenMask 217) (s27017,get4 s27017 0) p27017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h107 h109 h117 h120 h127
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
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4782 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1105,Z5710,Z1105,Z1105⟩,⟨Z2058,Z7457,Z2058,Z2058⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4954,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5850 u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2264 u43 43),Z7655,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3528⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5269 u109 109),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1757,Z6813,Z1757,Z1757⟩,Z2499,Z3830⟩,⟨⟨Z778,Z5598,Z778,Z778⟩,⟨(R Z1920 u117 117),(R Z7192 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u52 (R u20 Z2686 20) 52),Z4461⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4839 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),(R Z5743 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z7513,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z306 7),Z5006,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6497,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z7715,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3644⟩,⟨⟨Z621,Z5296,Z621,Z621⟩,⟨(R u107 Z1796 107),(R Z6843 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z2556 u117 117),Z3877⟩,⟨⟨(R u1 Z817 1),(R (R Z5629 u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1956,Z7240,Z1956,Z1956⟩,(R u62 Z2792 62),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4861 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1222,Z5772,Z1222,Z1222⟩,⟨(R u107 Z2217 107),Z7561,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3351⟩,⟨⟨(R u7 Z337 7),Z5040,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),Z6763,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R Z7749 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3710⟩,⟨⟨(R u74 Z691 74),(R Z5451 u120 120),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1829,Z6874,Z1829,Z1829⟩,(R u52 Z2623 52),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R u90 Z910 90),(R Z5650 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),Z7284,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R Z4638 u109 109) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4889 u76 76),Z141,Z141⟩,⟨Z1376,(R (R Z5824 u109 109) u117 117),Z1376,Z1376⟩,⟨(R u107 Z2237 107),Z7600,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3424⟩,⟨⟨(R u71 Z369 71),Z5242,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1726,Z6795,Z1726,Z1726⟩,⟨(R Z2475 u64 64),Z7818,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3762⟩,⟨⟨(R u71 Z739 71),Z5492,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1855,Z6983,Z1855,Z1855⟩,(R u52 (R u20 Z2670 20) 52),Z4318⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z5687,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R u71 Z2023 71),Z7412,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2961 121),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4806 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5715,Z1112,Z1112⟩,⟨Z2071,Z7480,Z2071,Z2071⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z269,(R Z4983 u109 109),Z269,Z269⟩,⟨(R u62 Z1520 62),(R Z5858 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2271 107),(R Z7690 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3613⟩,⟨⟨(R Z519 u43 43),(R Z5274 u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1761,(R Z6819 u28 28),Z1761,Z1761⟩,Z2503,Z3858⟩,⟨⟨Z787,(R Z5605 u120 120),Z787,Z787⟩,⟨Z1924,Z7201,Z1924,Z1924⟩,(R Z2743 u61 61),Z4472⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4844 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R Z5748 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z7521,Z2136,Z2136⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z319 71),Z5014,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1638,(R Z6721 u28 28),Z1638,Z1638⟩,⟨(R u62 Z2356 62),Z7726,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3661⟩,⟨⟨(R u93 Z637 93),(R Z5303 u117 117),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1814,Z6851,Z1814,Z1814⟩,Z2585,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5634 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,Z7244,Z1963,Z1963⟩,(R (R Z2821 u117 117) u120 120),Z4514⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4865 u76 76) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5779 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2222 107),Z7581,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3359⟩,⟨⟨(R u7 Z341 7),Z5049,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1692 65),Z6780,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2409 63),(R Z7754 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3727⟩,⟨⟨(R u7 Z707 7),Z5462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,Z6880,Z1833,Z1833⟩,Z2655,(R Z4026 u76 76)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5661,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1995 7),Z7299,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u52 Z2884 52),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4894 u76 76) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1389 u89 89),(R (R Z5829 u109 109) u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2241 107),Z7608,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3434⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5252,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1739,Z6799,Z1739,Z1739⟩,⟨Z2481,Z7826,Z2481,Z2481⟩,Z3780⟩,⟨⟨(R u71 Z746 71),(R Z5500 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1865 u116 116),(R Z6993 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u52 Z2674 52),Z4342⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z5691,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2038,Z7420,Z2038,Z2038⟩,(R u62 (R u57 Z2971 57) 62),(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4830 u76 76) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1121,(R (R Z5729 u109 109) u120 120),Z1121,Z1121⟩,⟨(R Z2079 u120 120),Z7492,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨Z288,(R Z4988 u120 120),Z288,Z288⟩,⟨(R u93 Z1580 93),(R Z5866 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2279,Z7697,Z2279,Z2279⟩,Z3618⟩,⟨⟨Z551,(R Z5287 u109 109),Z551,Z551⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,Z2507,Z3863⟩,⟨⟨Z800,Z5611,Z800,Z800⟩,⟨Z1937,Z7212,Z1937,Z1937⟩,(R u62 Z2777 62),Z4485⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4849 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1183 20),(R Z5763 u109 109),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2162 u10 10),Z7534,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z326 71),(R Z5030 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1649,Z6750,Z1649,Z1649⟩,⟨(R u62 Z2364 62),(R Z7734 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3677⟩,⟨⟨(R Z675 u10 10),(R Z5308 u117 117),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u52 Z1821 52),Z6859,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R Z2607 u116 116) u122 122),Z3885⟩,⟨⟨Z864,(R Z5639 u117 117),Z864,Z864⟩,⟨Z1972,(R Z7253 u28 28),Z1972,Z1972⟩,(R u63 Z2830 63),Z4562⟩⟩,⟨⟨⟨Z88,(R (R (R Z4879 u76 76) u109 109) u117 117),Z88,Z88⟩,⟨Z1358,(R Z5784 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2226 107),(R Z7588 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3376⟩,⟨⟨(R u71 Z361 71),(R Z5214 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1700 65),Z6785,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2434 107),(R Z7762 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5481 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1837 52),Z6912,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2661 u116 116),(R Z4044 u76 76)⟩,⟨⟨(R u20 Z971 20),(R Z5668 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2010 71),Z7306,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2933 57),Z4688⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4899 u76 76) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 Z1421 90),(R (R Z5835 u109 109) u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2255,Z7622,Z2255,Z2255⟩,Z3445⟩,⟨⟨(R u65 Z431 65),Z5256,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1744,Z6803,Z1744,Z1744⟩,Z2487,Z3805⟩,⟨⟨Z758,(R Z5506 u120 120),Z758,Z758⟩,⟨(R Z1869 u116 116),Z7001,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u52 Z2678 52),Z4424⟩,⟨⟨Z1079,Z5696,Z1079,Z1079⟩,⟨Z2047,Z7438,Z2047,Z2047⟩,(R u57 Z3022 57),(R Z4771 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4834 u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u94 94),Z5736,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z7498,Z2083,Z2083⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z295,Z4997,Z295,Z295⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6061 u28 28),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2294 u76 76),Z7705,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3633⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z5292,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1790 u43 43),Z6838,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2541 121),Z3873⟩,⟨⟨(R Z807 u76 76),(R Z5625 u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1952,Z7222,Z1952,Z1952⟩,(R u62 Z2786 62),Z4492⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4854 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1193 20),Z5768,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u74 Z2177 74),Z7547,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3328⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z5036,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1655 u94 94),Z6755,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2386 126),(R Z7742 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3692⟩,⟨⟨Z680,Z5447,Z680,Z680⟩,⟨Z1825,Z6865,Z1825,Z1825⟩,(R (R Z2612 u116 116) u122 122),(R Z3998 u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z5644 u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1976,Z7268,Z1976,Z1976⟩,(R u63 Z2840 63),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4884 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,(R (R Z5819 u109 109) u117 117),Z1372,Z1372⟩,⟨(R u107 Z2233 107),(R Z7592 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩,⟨⟨(R u71 Z365 71),Z5237,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1706,Z6790,Z1706,Z1706⟩,⟨Z2459,Z7804,Z2459,Z2459⟩,Z3754⟩,⟨⟨(R u7 Z723 7),(R Z5486 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1848,(R Z6961 u28 28),Z1848,Z1848⟩,Z2665,Z4206⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5682 u109 109),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u71 Z2018 71),Z7400,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4929 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5844 u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2259,Z7627,Z2259,Z2259⟩,Z3469⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z5262,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1751,(R Z6808 u28 28),Z1751,Z1751⟩,Z2493,Z3823⟩,⟨⟨Z771,Z5593,Z771,Z771⟩,⟨Z1893,Z7017,Z1893,Z1893⟩,(R u52 (R u20 Z2682 20) 52),Z4450⟩,⟨⟨Z1100,(R (R Z5702 u117 117) u120 120),Z1100,Z1100⟩,⟨Z2054,(R Z7446 u28 28),Z2054,Z2054⟩,(R u121 (R u107 Z3047 107) 121),(R Z4777 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4800 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1106,Z5711,Z1106,Z1106⟩,⟨Z2061,Z7464,Z2061,Z2061⟩,Z3071⟩,⟨⟨Z247,(R Z4958 u109 109),Z247,Z247⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5854 u120 120),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2267 u43 43),Z7663,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3531⟩,⟨⟨Z493,Z5270,Z493,Z493⟩,⟨Z1758,Z6814,Z1758,Z1758⟩,Z2500,Z3831⟩,⟨⟨Z779,(R Z5600 u109 109),Z779,Z779⟩,⟨(R (R Z1921 u109 109) u117 117),Z7193,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z2735,Z4462⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4841 u76 76) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5744 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z7516,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z315 7),(R Z5009 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6509,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z7722,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3645⟩,⟨⟨(R Z625 u29 29),(R Z5299 u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u107 Z1799 107),(R Z6844 u28 28),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2560,Z3878⟩,⟨⟨(R u65 Z840 65),(R Z5630 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z7241,Z1957,Z1957⟩,(R u126 Z2815 126),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4862 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5775 u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2219 107),(R Z7568 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3352⟩,⟨⟨(R u7 Z338 7),(R Z5044 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),(R Z6769 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z7750 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3712⟩,⟨⟨(R u74 Z696 74),Z5452,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u52 Z1830 52),Z6875,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2632,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R Z913 u84 84),Z5653,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),Z7286,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z4642 u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z4890 u76 76) u117 117),Z163,Z163⟩,⟨Z1377,(R (R Z5825 u109 109) u120 120),Z1377,Z1377⟩,⟨(R u107 Z2238 107),Z7601,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3425⟩,⟨⟨(R u71 Z370 71),(R Z5244 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1729,(R Z6796 u28 28),Z1729,Z1729⟩,⟨(R Z2477 u64 64),Z7822,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3763⟩,⟨⟨(R u71 Z740 71),(R Z5496 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1857,Z6985,Z1857,Z1857⟩,(R u52 Z2671 52),Z4322⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z5688,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2024,(R Z7413 u28 28),Z2024,Z2024⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4743 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4810 u76 76) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5725 u109 109),Z1114,Z1114⟩,⟨Z2074,Z7485,Z2074,Z2074⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z270,Z4985,Z270,Z270⟩,⟨Z1553,(R Z5860 u120 120),Z1553,Z1553⟩,⟨(R u107 Z2273 107),(R Z7691 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3614⟩,⟨⟨(R u107 Z535 107),Z5275,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1762,Z6822,Z1762,Z1762⟩,Z2504,Z3859⟩,⟨⟨Z788,Z5606,Z788,Z788⟩,⟨Z1925,Z7206,Z1925,Z1925⟩,(R Z2744 u61 61),Z4474⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4845 u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5750 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,(R Z7522 u28 28),Z2157,Z2157⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z5018 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1639,Z6724,Z1639,Z1639⟩,⟨(R u62 Z2358 62),Z7727,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3663⟩,⟨⟨(R Z647 u109 109),(R Z5304 u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1818,Z6852,Z1818,Z1818⟩,Z2593,Z3882⟩,⟨⟨(R u65 Z853 65),(R Z5635 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,Z7247,Z1965,Z1965⟩,Z2825,Z4530⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4866 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5780 u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u107 Z2223 107),Z7583,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3372⟩,⟨⟨(R u7 Z342 7),(R Z5052 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1694 65),Z6782,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2411 63),(R Z7758 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3729⟩,⟨⟨(R u7 Z710 7),(R Z5465 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1834 52),Z6908,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2656,(R Z4030 u76 76)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5665,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),Z7301,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2888,(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4895 u76 76) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1390 u89 89),(R Z5830 u109 109),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2242,Z7613,Z2242,Z2242⟩,Z3437⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z5253,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1740,Z6800,Z1740,Z1740⟩,⟨Z2482,Z7827,Z2482,Z2482⟩,Z3782⟩,⟨⟨(R u71 Z748 71),Z5501,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1866,(R Z6995 u28 28),Z1866,Z1866⟩,(R u52 (R u20 Z2675 20) 52),(R Z4358 u120 120)⟩,⟨⟨Z1076,Z5693,Z1076,Z1076⟩,⟨Z2041,Z7422,Z2041,Z2041⟩,Z3018,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4831 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),(R Z5730 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2080 u120 120),Z7494,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 Z3191 62)⟩,⟨⟨Z291,Z4989,Z291,Z291⟩,⟨(R u93 Z1582 93),(R (R Z5869 u117 117) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2280,Z7698,Z2280,Z2280⟩,Z3619⟩,⟨⟨Z553,(R (R Z5288 u109 109) u117 117),Z553,Z553⟩,⟨(R Z1787 u43 43),Z6833,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2512 57),Z3864⟩,⟨⟨Z804,(R Z5613 u117 117),Z804,Z804⟩,⟨Z1945,Z7216,Z1945,Z1945⟩,(R u62 Z2780 62),Z4486⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4851 u76 76) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1187 20),(R (R Z5764 u109 109) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u74 Z2166 74),Z7535,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z5031 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1650,Z6751,Z1650,Z1650⟩,⟨(R u62 Z2365 62),(R Z7736 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3689⟩,⟨⟨(R Z677 u10 10),(R Z5310 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1822,Z6860,Z1822,Z1822⟩,(R (R Z2608 u116 116) u122 122),Z3886⟩,⟨⟨(R u20 Z877 20),(R Z5640 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1973,Z7261,Z1973,Z1973⟩,(R u63 Z2834 63),Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1362 u28 28),(R Z5786 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2228 107),(R Z7589 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3380⟩,⟨⟨(R u71 Z362 71),Z5215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1701 65),Z6786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7798,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3737⟩,⟨⟨(R u7 Z719 7),(R Z5482 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1838 52),Z6925,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R Z2662 u116 116),Z4074⟩,⟨⟨(R u20 Z973 20),(R Z5669 u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2012 71),(R Z7322 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4901 u76 76) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1424 90),(R Z5839 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2256,Z7623,Z2256,Z2256⟩,Z3452⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z5258,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1746,Z6805,Z1746,Z1746⟩,Z2488,Z3806⟩,⟨⟨Z765,Z5588,Z765,Z765⟩,⟨(R Z1870 u116 116),Z7005,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u52 (R u20 Z2679 20) 52),(R Z4438 u109 109)⟩,⟨⟨Z1082,(R Z5698 u117 117),Z1082,Z1082⟩,⟨Z2048,Z7439,Z2048,Z2048⟩,(R u63 (R u57 Z3029 57) 63),(R Z4772 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4835 u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1128 u94 94),(R Z5739 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z7500,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z296,(R Z4999 u120 120),Z296,Z296⟩,⟨Z1606,Z6305,Z1606,Z1606⟩,⟨Z2310,Z7708,Z2310,Z2310⟩,Z3635⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z5293,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1791 u43 43),(R Z6839 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2542 121),Z3874⟩,⟨⟨Z808,(R Z5626 u109 109),Z808,Z808⟩,⟨Z1953,Z7223,Z1953,Z1953⟩,(R u62 Z2787 62),Z4494⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4855 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1195 20),Z5769,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u74 Z2180 74),Z7548,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3335⟩,⟨⟨Z334,Z5037,Z334,Z334⟩,⟨(R Z1656 u94 94),Z6757,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2388 126),(R Z7743 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3696⟩,⟨⟨(R u74 Z683 74),Z5448,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u52 Z1826 52),Z6866,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2613,(R Z4002 u76 76)⟩,⟨⟨(R u90 Z907 90),Z5645,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),Z7273,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 Z2842 63),(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4885 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1373,(R (R Z5820 u109 109) u120 120),Z1373,Z1373⟩,⟨(R u107 Z2234 107),(R Z7593 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3386⟩,⟨⟨(R u71 Z366 71),(R Z5239 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1712,Z6792,Z1712,Z1712⟩,⟨Z2461,Z7807,Z2461,Z2461⟩,Z3758⟩,⟨⟨(R u7 Z725 7),Z5488,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1849,Z6962,Z1849,Z1849⟩,(R u52 Z2667 52),Z4226⟩,⟨⟨(R u52 (R u20 Z980 20) 52),(R (R Z5683 u109 109) u117 117),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u71 Z2019 71),Z7402,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57),(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4930,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1487 93),Z5845,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2260,Z7634,Z2260,Z2260⟩,Z3471⟩,⟨⟨(R u74 Z484 74),(R Z5264 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1752,Z6809,Z1752,Z1752⟩,Z2495,Z3826⟩,⟨⟨Z774,(R Z5594 u117 117),Z774,Z774⟩,⟨Z1894,Z7183,Z1894,Z1894⟩,(R u52 Z2683 52),(R Z4454 u117 117)⟩,⟨⟨Z1101,(R Z5703 u117 117),Z1101,Z1101⟩,⟨Z2055,(R Z7447 u28 28),Z2055,Z2055⟩,(R u121 Z3048 121),(R Z4778 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4801 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z5713 u117 117),Z1108,Z1108⟩,⟨Z2067,Z7469,Z2067,Z2067⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z267,Z4964,Z267,Z267⟩,⟨(R u62 Z1515 62),Z5855,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2269 107),(R Z7688 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3534⟩,⟨⟨(R Z515 u43 43),Z5271,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1759,Z6815,Z1759,Z1759⟩,Z2501,Z3832⟩,⟨⟨Z780,Z5601,Z780,Z780⟩,⟨(R (R Z1922 u109 109) u117 117),Z7197,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R Z2740 u61 61),Z4463⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4842 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z5745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7517,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z317 7),Z5010,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6521,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),Z7723,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3647⟩,⟨⟨(R u93 Z628 93),(R Z5300 u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u107 Z1805 107),(R Z6847 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u52 Z2572 52),Z3879⟩,⟨⟨(R u65 Z843 65),Z5632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1961,Z7242,Z1961,Z1961⟩,(R u126 Z2816 126),Z4506⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4863 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5776 u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2220 107),(R Z7578 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3353⟩,⟨⟨(R u7 Z339 7),Z5045,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),Z6772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,(R Z7751 u28 28),Z2401,Z2401⟩,Z3713⟩,⟨⟨(R Z702 u94 94),Z5454,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1831,Z6877,Z1831,Z1831⟩,Z2651,(R Z4022 u76 76)⟩,⟨⟨(R u20 Z926 20),Z5657,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1992 7),Z7289,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z180,(R (R Z4891 u76 76) u120 120),Z180,Z180⟩,⟨Z1386,(R Z5826 u109 109),Z1386,Z1386⟩,⟨(R u107 Z2239 107),Z7605,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3427⟩,⟨⟨Z387,Z5245,Z387,Z387⟩,⟨Z1734,Z6797,Z1734,Z1734⟩,⟨(R Z2478 u64 64),Z7823,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3775⟩,⟨⟨(R u71 Z742 71),Z5497,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1859,Z6991,Z1859,Z1859⟩,(R u52 Z2672 52),Z4330⟩,⟨⟨Z1023,(R Z5689 u117 117),Z1023,Z1023⟩,⟨Z2030,Z7414,Z2030,Z2030⟩,(R u62 (R u57 Z2966 57) 62),(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4811 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5726 u109 109),Z1115,Z1115⟩,⟨(R Z2077 u120 120),Z7490,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3120 u122 122)⟩,⟨⟨Z271,Z4986,Z271,Z271⟩,⟨(R u63 Z1560 63),(R (R Z5863 u117 117) u120 120),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2274 107),(R Z7692 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3615⟩,⟨⟨(R u107 Z538 107),(R Z5285 u109 109),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1763,(R Z6829 u28 28),Z1763,Z1763⟩,Z2505,Z3860⟩,⟨⟨Z794,(R Z5609 u109 109),Z794,Z794⟩,⟨Z1928,Z7210,Z1928,Z1928⟩,Z2772,(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4846 u76 76) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5761 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u10 10),Z7531,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),Z5019,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1640,Z6727,Z1640,Z1640⟩,⟨(R u62 Z2360 62),Z7729,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3671⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,Z2596,Z3883⟩,⟨⟨(R u65 Z856 65),Z5636,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1966,(R Z7248 u28 28),Z1966,Z1966⟩,Z2826,Z4546⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4876 u76 76) u109 109),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5781,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2224 107),Z7584,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3373⟩,⟨⟨(R u7 Z343 7),(R Z5054 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1695 65),(R Z6783 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u43 43),(R Z7759 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3732⟩,⟨⟨(R u7 Z713 7),Z5466,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1835 52),Z6909,(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2659,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R Z967 u84 84),Z5666,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1997 7),Z7302,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u52 Z2897 52),Z4666⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4896 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1391 u89 89),(R (R (R Z5832 u109 109) u117 117) u120 120),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2253,Z7614,Z2253,Z2253⟩,Z3441⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5254 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1741,Z6801,Z1741,Z1741⟩,⟨Z2485,Z7843,Z2485,Z2485⟩,Z3801⟩,⟨⟨(R u71 Z749 71),(R (R Z5503 u117 117) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1867 u116 116),(R Z6996 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u52 (R u20 Z2676 20) 52),Z4362⟩,⟨⟨Z1077,(R Z5694 u117 117),Z1077,Z1077⟩,⟨Z2042,(R Z7434 u28 28),Z2042,Z2042⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4832 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),(R Z5734 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u120 120),Z7496,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u62 Z3192 62)⟩,⟨⟨Z293,Z4995,Z293,Z293⟩,⟨Z1585,Z6041,Z1585,Z1585⟩,⟨Z2282,Z7700,Z2282,Z2282⟩,Z3620⟩,⟨⟨Z555,(R (R Z5289 u109 109) u120 120),Z555,Z555⟩,⟨Z1788,Z6834,Z1788,Z1788⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨(R Z805 u76 76),(R Z5614 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1949,(R Z7217 u28 28),Z1949,Z1949⟩,(R u62 Z2781 62),Z4488⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4852 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1189 20),(R (R Z5765 u109 109) u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u74 Z2171 74),Z7539,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3319⟩,⟨⟨(R u71 Z329 71),(R (R Z5033 u109 109) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1652,Z6753,Z1652,Z1652⟩,⟨(R u62 Z2367 62),(R Z7737 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3690⟩,⟨⟨(R Z678 u10 10),(R Z5435 u109 109),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1823,Z6863,Z1823,Z1823⟩,(R (R Z2610 u116 116) u122 122),(R Z3974 u76 76)⟩,⟨⟨(R u90 Z895 90),Z5641,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1974,Z7266,Z1974,Z1974⟩,(R u63 Z2836 63),Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4881 u76 76) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5817 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2230 107),(R Z7590 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3382⟩,⟨⟨(R u71 Z363 71),Z5220,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1703 65),Z6788,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z7799,Z2454,Z2454⟩,Z3738⟩,⟨⟨(R u7 Z720 7),(R Z5483 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1845,(R Z6936 u28 28),Z1845,Z1845⟩,(R Z2663 u116 116),(R Z4110 u120 120)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),Z5670,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u71 Z2013 71),(R Z7356 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2940 57),Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4924,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1427,(R Z5840 u120 120),Z1427,Z1427⟩,⟨Z2257,Z7624,Z2257,Z2257⟩,Z3456⟩,⟨⟨(R u74 Z473 74),(R Z5260 u109 109),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1749,Z6806,Z1749,Z1749⟩,Z2489,Z3808⟩,⟨⟨Z768,Z5591,Z768,Z768⟩,⟨Z1871,Z7012,Z1871,Z1871⟩,(R u52 Z2680 52),Z4442⟩,⟨⟨Z1088,(R Z5699 u120 120),Z1088,Z1088⟩,⟨Z2052,(R Z7444 u28 28),Z2052,Z2052⟩,(R u63 (R u57 Z3031 57) 63),(R Z4774 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4836 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z5740 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z7503,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z297,(R Z5004 u109 109),Z297,Z297⟩,⟨Z1614,Z6357,Z1614,Z1614⟩,⟨(R Z2316 u61 61),Z7713,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3641⟩,⟨⟨Z599,(R Z5294 u117 117),Z599,Z599⟩,⟨(R u107 Z1793 107),(R Z6840 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u121 Z2547 121),Z3875⟩,⟨⟨(R Z809 u76 76),(R Z5627 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1954,Z7224,Z1954,Z1954⟩,(R u62 Z2789 62),Z4496⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4856 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1197,(R Z5770 u117 117),Z1197,Z1197⟩,⟨(R Z2183 u122 122),Z7549,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3337⟩,⟨⟨(R u7 Z335 7),(R Z5038 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1658 u94 94),Z6759,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2390 126),(R Z7744 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3707⟩,⟨⟨(R u74 Z685 74),Z5449,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1827,Z6868,Z1827,Z1827⟩,(R u52 Z2619 52),(R Z4004 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R Z5647 u117 117) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1984 7),Z7275,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z2843 63),(R Z4626 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4886 u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1374,(R Z5821 u109 109),Z1374,Z1374⟩,⟨(R u107 Z2235 107),(R Z7594 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3390⟩,⟨⟨(R u71 Z367 71),Z5240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1723,Z6793,Z1723,Z1723⟩,⟨Z2463,Z7808,Z2463,Z2463⟩,Z3759⟩,⟨⟨(R u71 Z733 71),(R Z5490 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1851,Z6973,Z1851,Z1851⟩,(R u52 Z2668 52),Z4246⟩,⟨⟨(R u20 Z982 20),(R (R Z5684 u109 109) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2021 71),Z7406,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121),(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4934 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5847 u117 117) u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2261,Z7652,Z2261,Z2261⟩,Z3472⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5265 u120 120),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1754,Z6810,Z1754,Z1754⟩,Z2497,Z3827⟩,⟨⟨Z776,(R Z5595 u120 120),Z776,Z776⟩,⟨Z1898,Z7189,Z1898,Z1898⟩,(R u52 (R u20 Z2684 20) 52),(R Z4458 u120 120)⟩,⟨⟨Z1102,(R Z5705 u120 120),Z1102,Z1102⟩,⟨Z2056,(R Z7448 u28 28),Z2056,Z2056⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4780 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4805 u76 76) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1109,(R Z5714 u120 120),Z1109,Z1109⟩,⟨Z2069,Z7471,Z2069,Z2069⟩,Z3116⟩,⟨⟨Z268,Z4979,Z268,Z268⟩,⟨(R u62 Z1516 62),(R (R Z5857 u117 117) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2270 107),(R Z7689 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3572⟩,⟨⟨(R Z518 u43 43),(R Z5273 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1760,Z6817,Z1760,Z1760⟩,Z2502,Z3854⟩,⟨⟨Z783,Z5602,Z783,Z783⟩,⟨(R (R Z1923 u109 109) u117 117),Z7199,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R Z2741 u61 61),Z4470⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4843 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5747 u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7518,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z5013 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1637,Z6529,Z1637,Z1637⟩,⟨(R u62 Z2354 62),Z7724,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3651⟩,⟨⟨(R u93 Z631 93),Z5301,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u107 Z1808 107),Z6849,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u52 Z2576 52),Z3880⟩,⟨⟨(R u65 Z847 65),Z5633,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z7243,Z1962,Z1962⟩,(R u126 Z2818 126),Z4508⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4864 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5777,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2221 107),Z7579,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3355⟩,⟨⟨(R u7 Z340 7),(R Z5048 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1689 65),Z6779,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2404 63),(R Z7753 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3725⟩,⟨⟨Z705,Z5457,Z705,Z705⟩,⟨(R u52 Z1832 52),Z6878,(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2652,(R Z4024 u76 76)⟩,⟨⟨Z958,(R Z5660 u120 120),Z958,Z958⟩,⟨(R u7 Z1993 7),Z7296,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4654⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4892 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1388 u89 89),(R (R Z5828 u109 109) u117 117),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2240 107),Z7607,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3430⟩,⟨⟨(R u1 Z398 1),Z5251,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1735,Z6798,Z1735,Z1735⟩,⟨(R Z2480 u64 64),Z7824,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3778⟩,⟨⟨(R u71 Z745 71),(R Z5499 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1862,(R Z6992 u28 28),Z1862,Z1862⟩,(R u52 (R u20 Z2673 20) 52),(R Z4338 u109 109)⟩,⟨⟨(R u93 Z1054 93),(R Z5690 u120 120),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2035,Z7419,Z2035,Z2035⟩,(R u62 (R u57 Z2970 57) 62),(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4826 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R (R Z5728 u109 109) u117 117),Z1118,Z1118⟩,⟨Z2078,(R Z7491 u28 28),Z2078,Z2078⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨Z285,(R Z4987 u117 117),Z285,Z285⟩,⟨(R u63 Z1571 63),(R Z5864 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2276 107),(R Z7696 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3616⟩,⟨⟨(R Z540 u76 76),(R Z5286 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1764,Z6831,Z1764,Z1764⟩,Z2506,Z3861⟩,⟨⟨Z799,Z5610,Z799,Z799⟩,⟨Z1931,Z7211,Z1931,Z1931⟩,(R u62 Z2774 62),(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4847 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z5762 u109 109),Z1182,Z1182⟩,⟨(R Z2161 u10 10),Z7532,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),(R Z5029 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1642,Z6749,Z1642,Z1642⟩,⟨(R u62 Z2362 62),(R Z7733 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3675⟩,⟨⟨Z654,(R (R Z5307 u117 117) u120 120),Z654,Z654⟩,⟨Z1820,Z6858,Z1820,Z1820⟩,Z2605,Z3884⟩,⟨⟨(R Z859 u89 89),Z5638,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1971,(R Z7249 u28 28),Z1971,Z1971⟩,(R u63 Z2827 63),(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4877 u76 76) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,(R (R Z5783 u117 117) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2225 107),Z7587,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3375⟩,⟨⟨(R u7 Z344 7),Z5210,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1698 65),Z6784,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2432 107),(R Z7760 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3733⟩,⟨⟨(R u7 Z714 7),Z5467,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1836,Z6911,Z1836,Z1836⟩,(R Z2660 u116 116),(R Z4042 u76 76)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5667,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2007 71),Z7304,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2902 u64 64),Z4668⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4898 u76 76) u117 117) u120 120),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1393 u89 89),(R (R Z5833 u109 109) u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2254,Z7615,Z2254,Z2254⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R Z5255 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1743,Z6802,Z1743,Z1743⟩,Z2486,Z3803⟩,⟨⟨(R u71 Z751 71),(R Z5504 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1868 u116 116),(R Z7000 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u52 Z2677 52),Z4422⟩,⟨⟨Z1078,(R Z5695 u120 120),Z1078,Z1078⟩,⟨Z2044,Z7435,Z2044,Z2044⟩,(R u57 Z3020 57),(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4833 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R Z5735 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2082 u120 120),Z7497,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u62 Z3193 62)⟩,⟨⟨Z294,Z4996,Z294,Z294⟩,⟨(R u93 Z1591 93),Z6057,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2285,Z7701,Z2285,Z2285⟩,Z3632⟩,⟨⟨Z564,(R Z5290 u109 109),Z564,Z564⟩,⟨(R Z1789 u43 43),Z6835,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u121 Z2535 121),Z3868⟩,⟨⟨(R Z806 u76 76),Z5615,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1951,Z7218,Z1951,Z1951⟩,(R u62 Z2783 62),Z4490⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4853 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,(R Z5766 u109 109),Z1191,Z1191⟩,⟨Z2173,Z7541,Z2173,Z2173⟩,Z3322⟩,⟨⟨(R u71 Z331 71),(R Z5034 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1654 u94 94),(R Z6754 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2368 62),(R Z7741 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3691⟩,⟨⟨(R u74 Z679 74),Z5441,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u52 Z1824 52),Z6864,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R Z2611 u122 122),(R Z3990 u76 76)⟩,⟨⟨Z897,(R Z5643 u117 117),Z897,Z897⟩,⟨Z1975,Z7267,Z1975,Z1975⟩,(R u63 Z2839 63),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4883 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1366 u28 28),(R Z5818 u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2232 107),(R Z7591 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3384⟩,⟨⟨(R u71 Z364 71),Z5235,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1704 65),Z6789,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2458,Z7800,Z2458,Z2458⟩,Z3739⟩,⟨⟨(R u7 Z722 7),(R (R Z5485 u109 109) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1846,Z6950,Z1846,Z1846⟩,(R Z2664 u116 116),Z4116⟩,⟨⟨(R u20 Z976 20),(R Z5681 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2016 71),Z7398,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2941 57),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4925,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1433 90),Z5841,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2258,Z7626,Z2258,Z2258⟩,Z3458⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z5261,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1750,Z6807,Z1750,Z1750⟩,Z2491,Z3809⟩,⟨⟨Z770,Z5592,Z770,Z770⟩,⟨Z1879,Z7016,Z1879,Z1879⟩,(R u52 (R u20 Z2681 20) 52),Z4448⟩,⟨⟨Z1098,Z5700,Z1098,Z1098⟩,⟨Z2053,(R Z7445 u28 28),Z2053,Z2053⟩,(R u121 Z3046 121),(R (R Z4776 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4838 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7512 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z298,Z5005,Z298,Z298⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6493 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),Z7714,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3642⟩,⟨⟨(R Z620 u29 29),(R Z5295 u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1794,(R Z6841 u28 28),Z1794,Z1794⟩,(R u121 Z2548 121),Z3876⟩,⟨⟨(R Z810 u76 76),(R (R Z5628 u109 109) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1955,Z7239,Z1955,Z1955⟩,(R u62 Z2790 62),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4857 u76 76),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u20 Z1200 20),(R Z5771 u120 120),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2216 107),Z7557,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),(R Z5039 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,Z6760,Z1659,Z1659⟩,⟨(R u126 Z2391 126),(R Z7747 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3708⟩,⟨⟨(R u74 Z689 74),(R Z5450 u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u52 Z1828 52),Z6870,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2620 52),(R Z4010 u76 76)⟩,⟨⟨Z909,(R Z5648 u117 117),Z909,Z909⟩,⟨(R u7 Z1986 7),Z7282,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1375,(R Z5823 u109 109),Z1375,Z1375⟩,⟨(R u107 Z2236 107),(R Z7596 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3422⟩,⟨⟨(R u71 Z368 71),Z5241,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1724,Z6794,Z1724,Z1724⟩,⟨Z2472,Z7812,Z2472,Z2472⟩,Z3760⟩,⟨⟨(R u71 Z736 71),(R Z5491 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1853,(R Z6982 u28 28),Z1853,Z1853⟩,(R u52 Z2669 52),Z4248⟩,⟨⟨(R u52 (R u20 Z983 20) 52),(R Z5685 u109 109),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u71 Z2022 71),Z7407,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4935,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5848 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2262,Z7653,Z2262,Z2262⟩,Z3475⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z5266,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1755,Z6811,Z1755,Z1755⟩,Z2498,Z3829⟩,⟨⟨Z777,Z5596,Z777,Z777⟩,⟨(R Z1919 u109 109),Z7191,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u52 (R u20 Z2685 20) 52),(R Z4460 u120 120)⟩,⟨⟨Z1103,(R Z5709 u109 109),Z1103,Z1103⟩,⟨Z2057,(R Z7449 u28 28),Z2057,Z2057⟩,(R u121 Z3059 121),(R (R Z4781 u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27017 ok27017)
