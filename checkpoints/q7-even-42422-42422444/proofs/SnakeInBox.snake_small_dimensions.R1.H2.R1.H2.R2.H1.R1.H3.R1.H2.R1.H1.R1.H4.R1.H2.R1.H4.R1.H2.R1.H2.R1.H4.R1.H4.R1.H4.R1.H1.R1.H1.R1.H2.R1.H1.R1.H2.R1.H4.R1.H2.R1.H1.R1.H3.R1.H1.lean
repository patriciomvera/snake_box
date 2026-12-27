import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s32658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060024331) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1035940071326973992) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 1117018059967332442) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648378493358686254) (lf 6494001593950499291158) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 79174032212100) (lf 15032860683) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 1008923975818592300) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 6125057697579801018376) (lf 5839151123) (lf 5839151123)) (node (lf 1153058410315055288) (lf 891820483057057824) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 936845489248239752) (lf 774704900767809564) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802505339063) (lf 1026926274868150330) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401673) (lf 7453151215494289850380) (lf 5973401673) (lf 5973401673)) (node (lf 3227943) (lf 855785096081817648) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521691) (lf 1008922875233206300) (lf 51129505521691) (lf 51129505521691)) (node (lf 6644359235) (lf 954875276826345544) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 7674539170375017906196) (lf 6913040483) (lf 6913040483)) (lf 3260753))) (node (node (node (lf 1597573) (lf 123155772432412) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 136354475212840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 6272523563778688778248) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 7674701301061115166742) (lf 974965) (lf 974965))) (node (node (lf 80999653353768227677749252) (lf 117653516124167) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 123157516599350) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 7969741112153366380552) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105537) (lf 7010528450110397169700) (lf 2105537) (lf 2105537))) (node (node (lf 5704491029) (lf 7527046286976412385308) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 123159530078266) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 7969687071156861091852) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178801) (lf 7969930285327948841008) (lf 3178801) (lf 3178801))) (node (node (lf 1302559) (lf 94561892663336) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1117010363385823304) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 828753600833699860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 9328869416) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 963864884029112364) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7453151213295266594824) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 891797393312579610) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 123158993141767) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 100061598515254) (lf 12953460881) (lf 12953460881)) (node (lf 52232641470535) (lf 1071957875511640072) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 819742003734659206) (lf 85766739279900) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 963875879145504832) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 7010555458514021908492) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 1071965575314260038) (lf 3375425) (lf 3375425))) (node (node (lf 14966841503) (lf 1026920777309929512) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839556) (lf 1008923977966075980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15504007335) (lf 7231979442191768993812) (lf 15504007335) (lf 15504007335)) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 1026915279751708683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307602444) (lf 954857684640268332) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1712209) (lf 693629111553441800) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 882796790993436704) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 9150548930943806783542) (lf 12349489300) (lf 12349489300)) (node (lf 122609976631447) (lf 7969930263337716285448) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195163) (lf 7674701309857208188966) (lf 3195163) (lf 3195163))) (node (node (lf 1261056276323024904) (lf 9150449837458353291292) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1441187619047702560) (lf 8412670166292385923136) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1008928926440472734) (lf 8191327223218675843084) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342663) (lf 7969885260326791331908) (lf 3342663) (lf 3342663))) (node (node (lf 11476983971) (lf 105559156588584) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1117009263874228308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16644882660) (lf 7969930269934786052116) (lf 16644882660) (lf 16644882660)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 85765799510027) (lf 548871) (lf 548871)) (node (lf 30239321546787) (lf 123159530078248) (lf 30239321546787) (lf 30239321546787)) (node (lf 13758980291) (lf 1117019166458445926) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 8191102048734865047574) (lf 16040911023) (lf 16040911023))) (node (node (lf 9664798854) (lf 105562176553024) (lf 9664798854) (lf 9664798854)) (node (lf 11879702699) (lf 1026943871886327852) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7010501413119470108680) (lf 14430134467) (lf 14430134467)) (node (lf 761917) (lf 1071964470836232224) (lf 761917) (lf 761917))) (node (node (lf 1812127763) (lf 85766739132444) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 116553870278714) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 8781316788803793485836) (lf 8120901717) (lf 8120901717)) (node (lf 3375401) (lf 999900284157935664) (lf 3375401) (lf 3375401))) (node (node (lf 85837127663781805736280084) (lf 963856088204754972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15235326147) (lf 1026932871938015304) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 101165002129428) (lf 15369789603) (lf 15369789603)) (lf 3424597))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 7084369473998944649260) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 7969624018563054534664) (lf 121510062301325) (lf 121510062301325)) (node (lf 974899) (lf 7969876227838769135638) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 15033491528) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416572945) (lf 864791188845625398) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510599237781) (lf 7010555456314998652936) (lf 121510599237781) (lf 121510599237781)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051498) (lf 123159664312378) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955624935450) (lf 891789696731185164) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3359031) (lf 891817192172601406) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 954857684640038952) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 136347495645256) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 7674593213570546450452) (lf 15369543845) (lf 15369543845)) (lf 3375461))) (node (node (node (lf 4630683653) (lf 125351036780555) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1035922479140782124) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8781316786604770230280) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 828753601236353050) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 1035940071326973963) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 1116992771199664182) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 7969849198544423469064) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7305703377987562766374) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 85767947239452) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 1035933474257174592) (lf 4228309039) (lf 4228309039)) (node (lf 1008927826794610844) (lf 855785093665898508) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3506497) (lf 1071975470918910040) (lf 3506497) (lf 3506497))) (node (node (lf 35736342732817) (lf 4832313384) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630687899719) (lf 1117004865827717196) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577781959) (lf 8191210134026410508308) (lf 16577781959) (lf 16577781959)) (lf 3482023))) (node (node (node (lf 319495) (lf 954863185621057590) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1026915279751938092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252492816) (lf 747672307484590088) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2039929) (lf 972874282441244704) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 125351037190155) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1026943872557416502) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 8781623031379431981064) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 7674728331454972461094) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 85767947354140) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 1008923977160769600) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 6493929535256949604372) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490121) (lf 8191327254005001420868) (lf 3490121) (lf 3490121))) (node (node (lf 15235113123) (lf 1116998268757737512) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486529211176512684116) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973761226) (lf 792716001010778134) (lf 15973761226) (lf 15973761226)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 85770967253020) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1026938369496236072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 12348989472) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958065) (lf 855785094336987158) (lf 1958065) (lf 1958065))) (node (node (lf 352267) (lf 105559156588555) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7969732104954111623176) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449862207) (lf 972891874627551264) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403094675) (lf 123155771621404) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 125351037042746) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930391) (lf 7010438364923710062604) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 7674701315354766327856) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 1026906483659063324) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 116554273030216) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 936830091722489876) (lf 1859779) (lf 1859779)) (lf 3359063))) (node (node (node (lf 1335443) (lf 3892641803) (lf 1335443) (lf 1335443)) (node (lf 1333091880732491784) (lf 819749696221659180) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 990906280989769868) (lf 666607513789169672) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13651122103079349665842) (lf 7969885235038023893014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552966797) (lf 125351037042699) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681310224) (lf 864791190053584950) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990910679573217428) (lf 7969786148149640167432) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3514795) (lf 7305766427282834440228) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 819740898920677404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834533905444192282) (lf 136347495645242) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869909) (lf 7010501415318493364236) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 891820490707484740) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 1026915279751708712) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1035953265466703944) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 7010555462912068419604) (lf 56631493189671) (lf 56631493189671)) (lf 3506533))) (node (node (node (lf 11074084997) (lf 819749693805658123) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 7822284272944942678060) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 6493929528659879837704) (lf 14966989007) (lf 14966989007)) (node (lf 974951) (lf 7305766421785276301338) (lf 974951) (lf 974951))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 8412634131997808754742) (lf 1466515) (lf 1466515)) (node (lf 119311441748119) (lf 7674728314962298044424) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 891813892429758502) (lf 3293455) (lf 3293455))) (node (node (lf 2214780937) (lf 864776895194464284) (lf 2214780937) (lf 2214780937)) (node (lf 105565935550638) (lf 918839883140268096) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087583) (lf 7231979437793722482700) (lf 6376087583) (lf 6376087583)) (node (lf 3195205) (lf 7674737351848366751806) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 15032860712) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 8486529206778466173004) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 7969876226739257507860) (lf 131407143526567) (lf 131407143526567)) (lf 3506547))) (node (node (node (lf 1368199) (lf 1026920779659116598) (lf 1368199) (lf 1368199)) (node (lf 96768634421388) (lf 918828888023990316) (lf 96768634421388) (lf 96768634421388)) (node (lf 123709085556881) (lf 855758700152094728) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307144792) (lf 111063023042592) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 5436088337) (lf 126458870685798) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 9150611981338590085174) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076770979996205891734) (lf 6051198665889813790732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 7969903258232626429990) (lf 3522845) (lf 3522845))) (node (node (lf 711654513434574986) (lf 1116978477548503068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 140750441922744) (lf 1035933474257322048) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441489) (lf 7305586274501646270484) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293515) (lf 8191327255104513048646) (lf 3293515) (lf 3293515))) (node (node (lf 55528088969221) (lf 6040387624) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120437257) (lf 1117010363385856086) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857051963562) (lf 891795194289324054) (lf 130857051963562) (lf 130857051963562)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 85767946993675) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 125351037190184) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 5682227753418909384712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2105521) (lf 972878684648833046) (lf 2105521) (lf 2105521))) (node (node (lf 1400971) (lf 1026926274868150283) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 918834384642457654) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726246480931749908) (lf 7010510420318724866056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105593) (lf 828753601907441700) (lf 2105593) (lf 2105593))) (node (node (lf 12013723795) (lf 6715389547731715719196) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 112156226453562) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570708) (lf 7010456379322219577356) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391789) (lf 7969876242132420296752) (lf 3391789) (lf 3391789))) (node (node (lf 120956816408724) (lf 1117015863360159772) (lf 120956816408724) (lf 120956816408724)) (node (lf 46734412161093) (lf 1117009263874179144) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930162274341) (lf 6493992585651732906004) (lf 59930162274341) (lf 59930162274341)) (lf 3473755))) (node (node (node (lf 1089541) (lf 116553870016523) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 864785690750566444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465227) (lf 828743704423596040) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980775231620) (lf 136348770959432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460911) (lf 9150449851752004452406) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 891813890416492552) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7969876235535350530084) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 1008906382558543900) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 1117018059967332410) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 7010510422517748121612) (lf 6241820701) (lf 6241820701)) (node (lf 3506491) (lf 1071964475802632260) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 100060390408232) (lf 12819095707) (lf 12819095707)) (node (lf 954875284410613892) (lf 1008922878454431820) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400238163494748198) (lf 855785094202769428) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424615))) (node (node (node (lf 13221601413) (lf 954857684640038923) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 8412580083304722071596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040714443) (lf 7305586267904576503816) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 792723697592205344) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 117656804606038) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 8412670160794827784246) (lf 12416606357) (lf 12416606357)) (node (lf 135804250415303) (lf 7674737322161552801800) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 5972959253) (lf 864776896402423836) (lf 5972959253) (lf 5972959253)) (node (lf 105015575691422) (lf 9150503900445091135552) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269340878) (lf 8191210129628363997196) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211591) (lf 8191327250706466537534) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 105557948629032) (lf 11208532131) (lf 11208532131)) (node (lf 963883583311200390) (lf 1008923978502946900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633))) (node (node (node (lf 2751602697) (lf 116553870163979) (lf 2751602697) (lf 2751602697)) (node (lf 4228259887) (lf 954857685043019820) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 936823494652723208) (lf 1728595) (lf 1728595)) (node (lf 17249018073) (lf 882809985133166624) (lf 17249018073) (lf 17249018073))) (node (node (lf 14026940557) (lf 136354475368568) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 954868679756480570) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603593) (lf 828743704692031500) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 7010555475006696325162) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1117015865776078912) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 828747003763834900) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490125)) (node (node (lf 11611185315) (lf 954875276826345512) (lf 11611185315) (lf 11611185315)) (node (lf 12101460469257547055112) (lf 125359358771290) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1639370194458083372) (lf 6272631657866327261206) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 117656804573195) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 1117004865827602472) (lf 15369281669) (lf 15369281669)) (node (lf 12175202411205714526218) (lf 1117019159478976602) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958119) (lf 828753600967917590) (lf 1958119) (lf 1958119))) (node (node (lf 79174032212100) (lf 15033524282) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228243495) (lf 123156845772844) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 6272631650169745866760) (lf 14430150867) (lf 14430150867)) (node (lf 958573) (lf 936856480001851424) (lf 958573) (lf 958573))) (node (node (lf 1204243) (lf 819740897712603164) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1035933474257109050) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 7674512144379207122956) (lf 8120901719) (lf 8120901719)) (node (lf 3260711) (lf 882806693846089776) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 8412670146501176623132) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 963882476215304264) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7969687075554907602964) (lf 15504023779) (lf 15504023779)) (lf 3342673))) (node (node (node (lf 1138823) (lf 1026906486276390940) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1035953265466703912) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 6493884492663606050824) (lf 121509793849485) (lf 121509793849485)) (node (lf 958547) (lf 7969849206241004863510) (lf 958547) (lf 958547))) (node (node (lf 81000833945388945089052676) (lf 117656804573256) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416622121) (lf 1026920777309962294) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 8191102041038283653128) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248821441) (lf 7969759141945038684196) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 1026937269984591930) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232909840411) (lf 101164465258508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 8191327243009885143088) (lf 3244337) (lf 3244337))) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 15033122888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382180388) (lf 7010510426915794632724) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 15033491496) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 94564040261676) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7674512142180183867400) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 936833390257373210) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 123158993141771) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 123157516714038) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 7231979435594699227144) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 8781623046772594769956) (lf 3244301) (lf 3244301))) (node (node (lf 963857191810515078) (lf 918820090991296540) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592315) (lf 105559156654144) (lf 4362592315) (lf 4362592315)) (node (lf 14832804045) (lf 7305703363693911605260) (lf 14832804045) (lf 14832804045)) (node (lf 3408193) (lf 936859785516154954) (lf 3408193) (lf 3408193))) (node (node (lf 35736342749213) (lf 1035927976698888232) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630279) (lf 9150548943038434689100) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 7305766418486741418004) (lf 16577847527) (lf 16577847527)) (lf 3285391))) (node (node (node (lf 1105927) (lf 100064886734902) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 963864884029227052) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 7010456377123196321800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 972868784883023904) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 1117010363385823243) (lf 2214731789) (lf 2214731789)) (node (lf 101167016476820) (lf 123157516861494) (lf 101167016476820) (lf 101167016476820)) (node (lf 118211661586583) (lf 8191291192222633558024) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277083) (lf 7969849215037097885734) (lf 3277083) (lf 3277083))) (node (node (lf 1261056276323008520) (lf 918820090991411228) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11806208975238779502624) (lf 8486457142587358347328) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122609909481630) (lf 8781623033578455236620) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408201) (lf 8191246189211708604484) (lf 3408201) (lf 3408201))) (node (node (lf 12013854883) (lf 123158187737128) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 1026943874570682452) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 8781587009179482718228) (lf 16040878283) (lf 16040878283)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 85771235573788) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 9150621013826612281444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 6494019608349008805910) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 105562444988480) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1035951071141085228) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7231862342004387381256) (lf 14430134419) (lf 14430134419)) (node (lf 1711431637323710524) (lf 936857579513495584) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 3422740499) (lf 918820090991149084) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 117653516124218) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901705) (lf 6051207673089068548108) (lf 8120901705) (lf 8120901705)) (node (lf 3408169) (lf 1071957878195994672) (lf 3408169) (lf 3408169))) (node (node (lf 85837127663781805736280076) (lf 8412679153700431380508) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13624729795) (lf 1035940071326974024) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 855765297221861396) (lf 1892579) (lf 1892579)) (lf 3473749))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 819749695013699628) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 8190984947447971807240) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 8191237156723686408214) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 15033524296) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 7527136373262611120182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 7231916385199915925512) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 7969786163542802956324) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 9150359765465805717532) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051482) (lf 1026938369496236090) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765561280206010400794) (lf 936825693675978764) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3408183) (lf 936853188446388286) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 963864884028997672) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 125359358771272) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909249589412) (lf 7969741118750436147220) (lf 125909249589412) (lf 125909249589412)) (lf 3391845))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 1116987273641410604) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 675614713043927048) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 828759098794573850) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 963886877550231636) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 7822338321638029361206) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 8191210127429340741640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 7969786164642314584102) (lf 3211535) (lf 3211535))) (node (node (lf 2214780949) (lf 123155771768860) (lf 2214780949) (lf 2214780949)) (node (lf 96111964126363120197550110) (lf 1116998268757803072) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 882806691430170636) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 7305793463174249873470) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 112155286781992) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 1026943874033811532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 7305793440084505690132) (lf 16577781927) (lf 16577781927)) (lf 3359091))) (node (node (node (lf 581639) (lf 963870384875814966) (lf 581639) (lf 581639)) (node (lf 96768634470564) (lf 1035922479140896812) (lf 96768634470564) (lf 96768634470564)) (node (lf 1513254010118275088) (lf 765686706262507528) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1693419988264583256) (lf 104465953177632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 126450683035659) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 1035951071812173878) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 5534689831825006821388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391773) (lf 7969876236634862157862) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 123155771883548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197695665) (lf 8412679173491640680512) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490649) (lf 828744804740546580) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162443) (lf 8781623064364780814404) (lf 3162443) (lf 3162443))) (node (node (lf 8338730055520019054755) (lf 112155286896680) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973761194) (lf 101165136347158) (lf 15973761194) (lf 15973761194)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 918820095219302428) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1035945568885194792) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 104465953628222) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248936145) (lf 882806692101259286) (lf 17248936145) (lf 17248936145))) (node (node (lf 614411) (lf 105562445135936) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 6272640657369000624136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 210014640652382) (lf 999913472794427424) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 1026906483658653724) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 126450682888250) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930389) (lf 7969669056758351577100) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 7969849220534656024624) (lf 3244331) (lf 3244331))) (node (node (lf 121506572230805) (lf 1116978477548650524) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235375299) (lf 123159530078280) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 972858889278324756) (lf 1859747) (lf 1859747)) (lf 3359067))) (node (node (node (lf 1597587) (lf 9060286504) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1008906383632285740) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 6051198663690790535176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 126452897726536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132547092496) (lf 1008911881861595190) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 972894631594852500) (lf 8781442887394336833544) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3547567) (lf 7674701308757696561188) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 125359358771258) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 7969732107153134878732) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 909834889216999492) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 1116987273641295912) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1117018059967332424) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 7305703368091958116372) (lf 61029808136231) (lf 61029808136231)) (lf 3539301))) (node (node (node (lf 13221568645) (lf 94561892663307) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 7896071249239915102252) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730831) (lf 828744803935240200) (lf 16040730831) (lf 16040730831)) (node (lf 974935) (lf 7674701303260138422298) (lf 974935) (lf 974935))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 9150503894947532996662) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 7969876220142187741192) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326223) (lf 909828290939273254) (lf 3326223) (lf 3326223))) (node (node (lf 5972959255) (lf 7527136358968959959068) (lf 5972959255) (lf 5972959255)) (node (lf 105565935550622) (lf 1008918479602548800) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913148743045081579550) (lf 7305766414088694906892) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227973) (lf 7969885257028256448574) (lf 3227973) (lf 3227973))) (node (node (lf 3422871587) (lf 125351036928040) (lf 3422871587) (lf 3422871587)) (node (lf 98531217821735768159698950) (lf 9150611993433217990732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 8781532965983954173972) (lf 127008828350631) (lf 127008828350631)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1035927978913873974) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1008918478260371500) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 882780298318970888) (lf 14027432081) (lf 14027432081)) (node (lf 17249018103) (lf 114361557975072) (lf 17249018103) (lf 17249018103))) (node (node (lf 5436219409) (lf 126458870415371) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 9150620988537844842550) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061472918) (lf 6124985642184786214924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 7969930279830390702118) (lf 3178785) (lf 3178785))) (node (node (lf 86871888846986) (lf 7822338307344378200092) (lf 86871888846986) (lf 86871888846986)) (node (lf 140750441922736) (lf 1116998268757950528) (lf 140750441922736) (lf 140750441922736)) (node (lf 9445746397716005191888) (lf 7674521155976508391444) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3342667) (lf 8781623065464292442182) (lf 3342667) (lf 3342667))) (node (node (lf 10773096719422698307588) (lf 15032975400) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166948361) (lf 1026943874704900182) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 936831191234117654) (lf 7315693645) (lf 7315693645)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 85771235835932) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 136347495645224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 630578716770140168) (lf 114912724082885) (lf 114912724082885)) (node (lf 1712305) (lf 999900282413105174) (lf 1712305) (lf 1712305))) (node (node (lf 1663115) (lf 1026926277485690944) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 954863182198292534) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400518164) (lf 7231871349203642138632) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018081) (lf 7305658340891777351716) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 774704901707366428) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 123158993141818) (lf 12953526455) (lf 12953526455)) (node (lf 136354006221012) (lf 7231817308207136849932) (lf 136354006221012) (lf 136354006221012)) (node (lf 3440941) (lf 7674737344151785357360) (lf 3440941) (lf 3440941))) (node (node (lf 120956816408716) (lf 8486529180390187106332) (lf 120956816408716) (lf 120956816408716)) (node (lf 55530505183301) (lf 123159664312392) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426180) (lf 7010501419716539875348) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3490139))) (node (node (node (lf 872488965) (lf 117656804573224) (lf 872488965) (lf 872488965)) (node (lf 11611234467) (lf 94562832302124) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 7010429355525432049672) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 101165404782618) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 954875276826345483) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 918834384642572342) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 936849886690279432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 7674737337554715590692) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 1117019159478976570) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 828755799320117260) (lf 6241755165) (lf 6241755165)) (node (lf 3522875) (lf 936857586492899398) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 918834384642424872) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 8412670172889455689804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400242012120989734) (lf 891813891221798932) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457383))) (node (node (node (lf 11074183301) (lf 963864884028997643) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 8486367059599694495788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972615) (lf 7674521149379438624776) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 972867685371379744) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 123159664713814) (lf 1695919) (lf 1695919)) (node (lf 12013838485) (lf 8486457137089800208438) (lf 12013838485) (lf 12013838485)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (node (lf 3424537) (lf 1071957877524906022) (lf 3424537) (lf 3424537))) (node (node (lf 5972860937) (lf 1008911880116764700) (lf 5972860937) (lf 5972860937)) (node (lf 1581121) (lf 7896161332227578953792) (lf 1581121) (lf 1581121)) (node (lf 1008928926440472734) (lf 7969876222341210996748) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 8781623061066245931070) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 918839882200645672) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 9150548947436481200212) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892581) (lf 8781541973183208931348) (lf 1892581) (lf 1892581)) (lf 3449251))) (node (node (node (lf 4899086345) (lf 117653516009483) (lf 4899086345) (lf 4899086345)) (node (lf 7449485359) (lf 1008922876306948140) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 972852292208558088) (lf 5839167571) (lf 5839167571)) (node (lf 17249018041) (lf 936853181466918944) (lf 17249018041) (lf 17249018041))) (node (node (lf 11879456905) (lf 1035953267681312868) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 963875879145439290) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 7010429357724455305228) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260709) (lf 7969786166841337839658) (lf 3260709) (lf 3260709))) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 8486529200181396406336) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909264) (lf 7010456383720266088468) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833)) (node (node (lf 15369281699) (lf 112156226453544) (lf 15369281699) (lf 15369281699)) (node (lf 12101460473106039095304) (lf 126458870415450) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1957999) (lf 6493992586751244533782) (lf 1957999) (lf 1957999)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 15033491467) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 963886874261880872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1035953273654001764) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958095) (lf 7010510428015306260502) (lf 1958095) (lf 1958095))) (node (node (lf 79174032212100) (lf 125351036928011) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468967) (lf 1026915279752085548) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 972885277557686304) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 85765799608348) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1116998268757737530) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 7969660049559096819724) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 891813893100847152) (lf 3309863) (lf 3309863))) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 112156226453576) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 747678904554356756) (lf 1876195) (lf 1876195)) (lf 3375445))) (node (node (node (lf 1204359) (lf 1035913683047514123) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1117019159478976552) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301381) (lf 828739306377019400) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 81000834017446539126980612) (lf 9060433992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 1035927976698921014) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 6494019600652427411464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 828759099465662500) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 774704903854850076) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115739) (lf 1035944469373550650) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765570287955625001034) (lf 855760899175350284) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260721) (lf 8781623053369664536624) (lf 3260721) (lf 3260721))) (node (node (lf 2214846487) (lf 94562832187432) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 125351037190216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 7231871355800711905300) (lf 15369789637) (lf 15369789637)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 125351036780551) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 123156845510700) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 7969660047360073564168) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 972862187813208090) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 1026932871938015239) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1026920777310076982) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 7305766411889671651336) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 963870385950048390) (lf 954848888547131420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 123158187802688) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 7969786150348663422988) (lf 14832803997) (lf 14832803997)) (node (lf 3440961) (lf 972891881070067792) (lf 3440961) (lf 3440961))) (node (node (lf 4362346527) (lf 1116992771199516712) (lf 4362346527) (lf 4362346527)) (node (lf 56629748359235) (lf 123158993256524) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911047) (lf 7674701299961603538964) (lf 16040911047) (lf 16040911047)) (lf 3309935))) (node (node (node (lf 73735) (lf 100064618414134) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 94564040376364) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 7969687068957837836296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 999890383049900064) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 15033122827) (lf 3288473613) (lf 3288473613)) (node (lf 11946721428) (lf 1026920777310224438) (lf 11946721428) (lf 11946721428)) (node (lf 122609976533143) (lf 8781587002582412951560) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293467) (lf 8191210143922015158310) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 954848888547246108) (lf 1269787) (lf 1269787)) (node (lf 1441187619047604256) (lf 9150539929242110165056) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212121) (lf 675621310113693716) (lf 123710025212121) (lf 123710025212121)) (node (lf 3424585) (lf 7969930296323065118788) (lf 3424585) (lf 3424585))) (node (node (lf 15235080355) (lf 1026926274868150312) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 1035951073825439828) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040878251) (lf 8191327227616722354196) (lf 16040878251) (lf 16040878251)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1035944469373550632) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 666607519493423112) (lf 1679437) (lf 1679437)) (node (lf 2105583) (lf 7010555464011580047382) (lf 2105583) (lf 2105583))) (node (node (lf 106507) (lf 918839882200645643) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 1117015864433901612) (lf 12819243183) (lf 12819243183)) (node (lf 963886882651390098) (lf 7305649318299359805448) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2105565) (lf 972886377069330464) (lf 2105565) (lf 2105565))) (node (node (lf 5570224147) (lf 954848888546983964) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 6040387642) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 6272568601973985820684) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424553) (lf 7231979457584931782704) (lf 3424553) (lf 3424553))) (node (node (lf 85837127663780156267462668) (lf 9150548916650155622428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161600707) (lf 1117004865827602504) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 882786895388737556) (lf 15504007363) (lf 15504007363)) (lf 3490133))) (node (node (node (lf 1335435) (lf 94567328481320) (lf 1335435) (lf 1335435)) (node (lf 1333088032240467976) (lf 7527091331768779194412) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 990906280989769924) (lf 5534689829625983565832) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 8781532967083465801750) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 125351037042695) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215841098488869093392) (lf 7822284278442500816950) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510330671253) (lf 7305703361494888349704) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 855785095276511268) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 819740897981153308) (lf 14295474325) (lf 14295474325)) (node (lf 11584834534455803985946) (lf 15033122874) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765570287405265141786) (lf 972854491231813644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424567) (lf 972881985465417790) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 94564040146984) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 126458870415432) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8781397857995132813332) (lf 1892455) (lf 1892455)) (lf 3424613))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 864785691287486508) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 936849887898239002) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 116554273030155) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 918834385582129206) (lf 1499315) (lf 1499315)) (node (lf 122610110882003) (lf 8781505937789120135176) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244303) (lf 855785095410728998) (lf 3244303) (lf 3244303))) (node (node (lf 1543675913) (lf 1026906483658801180) (lf 1543675913) (lf 1543675913)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376087639) (lf 891813890684928012) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 7674728344649111994430) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808796176) (lf 116553870164008) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217785703672605851654) (lf 1035951073288568908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 7453367392674450538516) (lf 15503777959) (lf 15503777959)) (lf 3391859))) (node (node (node (lf 1122439) (lf 123157517230134) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 1116987273641525292) (lf 96768634470540) (lf 96768634470540)) (node (lf 15101206735) (lf 792708304429383688) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161204) (lf 107764488110112) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5435957257) (lf 136347495645195) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1117015865104990262) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 5682263784414951669772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 1026906483658915868) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624272048) (lf 123158187950144) (lf 106115624272048) (lf 106115624272048)) (node (lf 141302345490641) (lf 7010438369321756573716) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195211) (lf 7969930297422576746566) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 116553870278696) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (node (lf 15973564586) (lf 855766396733489174) (lf 15973564586) (lf 15973564586)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 954848888546885643) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1117010363385823272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 5460866824533992112136) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936113) (lf 891813891356016662) (lf 17248936113) (lf 17248936113))) (node (node (lf 1155211) (lf 123158188318784) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 864791188308705334) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 6494001586253917896712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014640652350) (lf 999917870841004064) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 1035913683047612444) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 136347495497786) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454570708) (lf 6272586616372495335436) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3309867) (lf 7305793455477668479024) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 1026943870812586012) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 1026937269984591944) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 999880487445200916) (lf 1876069) (lf 1876069)) (lf 3391835))) (node (node (node (lf 1597603) (lf 4832165899) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989720716) (lf 6124985639985762959368) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 7969930271034297679894) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 126450682888203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 8412580088802280210486) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 855785093397463048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3383707) (lf 7969849213937586257956) (lf 3383707) (lf 3383707))) (node (node (lf 3691175955) (lf 7822239228152575868956) (lf 3691175955) (lf 3691175955)) (node (lf 4094124077) (lf 126458870415418) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 6494001588452941152268) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 936856486981271620) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 100059450884136) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1117019159478976584) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 7674638249566820237332) (lf 65427854647335) (lf 65427854647335)) (lf 3359079))) (node (node (node (lf 10000375941) (lf 94567060275244) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 864785692495446060) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893198023) (lf 7010438362724686807048) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 7969849208440028119066) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 1035944469373550603) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 954863182601158710) (lf 12282388627) (lf 12282388627)) (node (lf 135804653084887) (lf 8191237149027105013768) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277077) (lf 936849888703545382) (lf 3277077) (lf 3277077))) (node (node (lf 5972877321) (lf 7822284264148849655836) (lf 5972877321) (lf 5972877321)) (node (lf 105565935485086) (lf 8412634137495366893632) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162959) (lf 7674701295563557027852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342661) (lf 8191246185913173721150) (lf 3342661) (lf 3342661))) (node (node (lf 6644097059) (lf 126450682773544) (lf 6644097059) (lf 6644097059)) (node (lf 127008023044291) (lf 9150621000632472748108) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 7453376399873705295892) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))) (node (node (node (lf 1122313) (lf 105557411708939) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8486421102795223040044) (lf 3288719403) (lf 3288719403)) (node (lf 15101206673) (lf 891787497707929608) (lf 15101206673) (lf 15101206673)) (node (lf 16712130777) (lf 118759604551712) (lf 16712130777) (lf 16712130777))) (node (node (lf 9731940489) (lf 136354475335800) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 105557948629050) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798001593970114710) (lf 6272559594774731063308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 85772310036618) (lf 918820091930968092) (lf 85772310036618) (lf 85772310036618)) (node (lf 140750441873584) (lf 1026943873228505152) (lf 140750441873584) (lf 140750441873584)) (node (lf 1013431976714764496) (lf 7969669061156398088212) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 125351037042728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 1117015867252473942) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 972859988789952534) (lf 7315693613) (lf 7315693613)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 123155772399644) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 125359358771240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 6051162634893771505672) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248690353) (lf 7231979443291280621590) (lf 17248690353) (lf 17248690353))) (node (node (lf 1155085) (lf 1116998268757737483) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 963870381587251254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237843) (lf 7305658325498614562824) (lf 121510599237843) (lf 121510599237843)) (node (lf 17249018049) (lf 7969741127546529169444) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 7084324429206577840156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1026932871938015290) (lf 16711622839) (lf 16711622839)) (node (lf 136354476007638) (lf 7305604284502109274124) (lf 136354476007638) (lf 136354476007638)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 9150611967044938924060) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 1026938369496236104) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382426148) (lf 7305649324896429572116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 6040125447) (lf 2483101701) (lf 2483101701)) (node (lf 11745452195) (lf 918828887084318764) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 7231790284410349322248) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 855768595756744730) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 112156226453515) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 954863182198407222) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7969885242734605287460) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145171) (lf 9150404801462079504412) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094009373) (lf 918839882200711232) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 7010528436916257636364) (lf 15101305045) (lf 15101305045)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887))) (node (node (lf 12819095703) (lf 954863182198259752) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276495052932) (lf 8486457149184428113996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911075) (lf 936849887495585812) (lf 16040911075) (lf 16040911075)) (lf 3506535))) (node (node (node (lf 13221666949) (lf 94564040146955) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 9150449846254446313516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 7969669054559328321544) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 792724797103849504) (lf 16712130775) (lf 16712130775))) (node (node (lf 7600842271574581133446) (lf 123159664312331) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416491669) (lf 1008923976489680950) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415255) (lf 8191246156226359771144) (lf 135804250415255) (lf 135804250415255)) (node (lf 3490073) (lf 7231979452087373643814) (lf 3490073) (lf 3490073))) (node (node (lf 5972959241) (lf 8412580074508629049372) (lf 5972959241) (lf 5972959241)) (node (lf 35738356162593) (lf 954868680159297600) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269340830) (lf 7969885229540465754124) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 8781650082664010203198) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 954868679756480552) (lf 12013838499) (lf 12013838499)) (node (lf 1035945575395639430) (lf 123159530127444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2040039) (lf 7674755343157132083220) (lf 2040039) (lf 2040039)) (lf 3473785))) (node (node (node (lf 4899282953) (lf 6040272907) (lf 4899282953) (lf 4899282953)) (node (lf 3154468903) (lf 8412670155297269645356) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 999873890375434248) (lf 6107603027) (lf 6107603027)) (node (lf 141303956054201) (lf 972881979022753824) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940553) (lf 1117018060974129252) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091751) (lf 105559156588602) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 7231790286609372577804) (lf 5973401685) (lf 5973401685)) (node (lf 3162407) (lf 855785095679164458) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 9150611986836148224064) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430691536) (lf 7231817312605183361044) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211601)) (node (node (lf 11611185285) (lf 123158993141800) (lf 11611185285) (lf 11611185285)) (node (lf 12101460473106039078920) (lf 136354475212890) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449927759) (lf 7010501420816051503126) (lf 7449927759) (lf 7449927759)) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 116554273030184) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1117018066946818148) (lf 13893214411) (lf 13893214411)) (node (lf 1958063) (lf 7969741119849947774998) (lf 1958063) (lf 1958063))) (node (node (lf 9195012228) (lf 136347495383051) (lf 9195012228) (lf 9195012228)) (node (lf 7449600047) (lf 1116987273641672748) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 828752500516749320) (lf 14295916691) (lf 14295916691)) (node (lf 892989) (lf 999906875724562464) (lf 892989) (lf 892989))) (node (node (lf 1812111379) (lf 864776894657396764) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 112155286896698) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 8191020978444014092300) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 972878686393663536) (lf 3326247) (lf 3326247))) (node (node (lf 51129505521677) (lf 9150539909450900865052) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 123158993141832) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 792714901499150356) (lf 15369789635) (lf 15369789635)) (lf 3391829))) (node (node (node (lf 1335431) (lf 1116978477548142599) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 819749694074175532) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724033677) (lf 7305541231908302716936) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931))) (node (node (lf 81000834017453136398098442) (lf 15032975367) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35737416605713) (lf 1116992771199549494) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 828759097586614280) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 1008900885000323100) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 1117009263874179130) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287955625000986) (lf 882782497342226444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309873) (lf 882809992917844030) (lf 3309873) (lf 3309873))) (node (node (lf 4228128799) (lf 918828887084204072) (lf 4228128799) (lf 4228128799)) (node (lf 97926681115941660810297348) (lf 126450683035720) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789605) (lf 7305658332095684329492) (lf 15369789605) (lf 15369789605)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 125353386082344) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 1026915279751823404) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 8191020976244990836744) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 828752501724708890) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 1026932871938015243) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 1035927976699035702) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 7674701293364533772296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 828759099599880230) (lf 3326221) (lf 3326221))) (node (node (lf 963870386419851398) (lf 963856087936090140) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228341815) (lf 1026926274868215872) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 8781442889593360089100) (lf 14832738461) (lf 14832738461)) (node (lf 3473729) (lf 999917876880851032) (lf 3473729) (lf 3473729))) (node (node (lf 4362346525) (lf 105557411708968) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 1026932871938129996) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911015) (lf 7969849205141493235732) (lf 16040911015) (lf 16040911015)) (lf 3342703))) (node (node (node (lf 188423) (lf 100064886849590) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 123156845625388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525584) (lf 738665108095631368) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1117028512710705334) (lf 101166881308704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 15033524314) (lf 5435957261) (lf 5435957261)) (node (lf 12349374612) (lf 1116992771199811638) (lf 12349374612) (lf 12349374612)) (node (lf 135804653068439) (lf 8191327221019652587528) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326235) (lf 7305793449980110340134) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 963856087936204828) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 963875879414054976) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025212113) (lf 6124994653782087483412) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457353) (lf 8191291225207982391364) (lf 3457353) (lf 3457353))) (node (node (lf 12013887651) (lf 1035933474257109032) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1117015867118256212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040681643) (lf 747680004065984534) (lf 16040681643) (lf 16040681643)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 864776899690758172) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1117009263874179112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 792710508083281932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 7969786155846221561878) (lf 1958097) (lf 1958097))) (node (node (lf 221195) (lf 954868679756480523) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 8486529189186280128556) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7674584199774221926408) (lf 1744981) (lf 1744981)) (node (lf 2097372) (lf 999907975236206624) (lf 2097372) (lf 2097372))) (node (node (lf 10134659219) (lf 85767947091996) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 15032975418) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043093) (lf 6493929530858903093260) (lf 136903762043093) (lf 136903762043093)) (node (lf 3457321) (lf 7305766433879904206896) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663781805736230924) (lf 123155772031004) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235342531) (lf 963886874261880904) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 891794094777696276) (lf 15504007331) (lf 15504007331)) (lf 3539285))) (node (node (node (lf 1597579) (lf 100059182333963) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508168) (lf 7822239236948668891180) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 936861435992506508) (lf 5682263782215928414216) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 7674737329858134196246) (lf 679987) (lf 679987))) (node (node (lf 112710479093893) (lf 125353386082376) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 7896071254737473241142) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 7674638242969750470664) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3449251) (lf 7231979450987862016036) (lf 3449251) (lf 3449251))) (node (node (lf 14295408773) (lf 7084369465202851627036) (lf 14295408773) (lf 14295408773)) (node (lf 11584825526706189451290) (lf 125351037190202) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810525) (lf 828752500785184780) (lf 1810525) (lf 1810525)) (node (lf 3473719) (lf 1071961177267748926) (lf 3473719) (lf 3473719))) (node (node (lf 6375596059) (lf 123156845396008) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 136354475212872) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365607) (lf 6494019607249497178132) (lf 61029808365607) (lf 61029808365607)) (lf 3457381))) (node (node (node (lf 10000343173) (lf 136347495235591) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 7527136367765052981292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 6124994647185017716744) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 999900282681540634) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 123159530496084) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 1008918478931460150) (lf 1466531) (lf 1466531)) (node (lf 119311441748167) (lf 7305793433487435923464) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 882806693175001126) (lf 3260687) (lf 3260687))) (node (node (lf 5972877333) (lf 1116978477548388380) (lf 5972877333) (lf 5972877333)) (node (lf 864796144030826654) (lf 7896125303430559924288) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 909828289194442764) (lf 6376087631) (lf 6376087631)) (node (lf 3178821) (lf 7969876249829001691198) (lf 3178821) (lf 3178821))) (node (node (lf 2617548835) (lf 6040272936) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1117015866581385292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143526599) (lf 7674728321559367811092) (lf 131407143526599) (lf 131407143526599)) (lf 3424627))) (node (node (node (lf 1237127) (lf 123157516566539) (lf 1237127) (lf 1237127)) (node (lf 95119165653132) (lf 7822338316140471222316) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206733) (lf 101164196823048) (lf 15101206733) (lf 15101206733)) (node (lf 1693419988264583256) (lf 108863999754272) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288604689) (lf 125359359058020) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 8486529194683838267446) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571222) (lf 666609712812425228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897410068490) (lf 1035913683047874588) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231119024) (lf 1026926274868363328) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709890961617) (lf 7231799298206673846292) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244363) (lf 8191291226307494019142) (lf 3244363) (lf 3244363))) (node (node (lf 55528357437477) (lf 117653516124200) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 123159664345174) (lf 48933703852101) (lf 48933703852101)) (node (lf 15168258218) (lf 882787994900365334) (lf 15168258218) (lf 15168258218)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 15033122856) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 5534653800828964536328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105553) (lf 936849887629803542) (lf 2105553) (lf 2105553))) (node (node (lf 1269899) (lf 123158187737099) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 100060390441014) (lf 12819226791) (lf 12819226791)) (node (lf 102762974708232082422267924) (lf 828753600028393480) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640521278) (lf 1071975465952673824) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 1116978477548240924) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 954875276826345530) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 828747003226963980) (lf 123159866687700) (lf 123159866687700)) (node (lf 3326251) (lf 7674728336952530599984) (lf 3326251) (lf 3326251))) (node (node (lf 86321998758028) (lf 1035951070067343388) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1035944469373550664) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 6272631656766815633428) (lf 59930162520133) (lf 59930162520133)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 116557292929064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 9150404810258172526636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 6493920521460625080328) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8191291199919214952470) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 136348502523976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 8486367065097252634678) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573102740) (lf 882806691161735176) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178761) (lf 8191210142822503530532) (lf 3178761) (lf 3178761))) (node (node (lf 3691241495) (lf 819740900128636956) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 136354475212858) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 828753600296828940) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 972885284000301124) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 864791188308672552) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276964839618) (lf 954875277229064268) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219110) (lf 7969786154746709934100) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231))) (node (node (node (lf 11074117765) (lf 94567328710700) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1008911881190506540) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 7231799291609604079624) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 747687700647411744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 1008922876978036790) (lf 12416606373) (lf 12416606373)) (node (lf 122610110881943) (lf 8781532959386884407304) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227927) (lf 972878685722574886) (lf 3227927) (lf 3227927))) (node (node (lf 2214764553) (lf 7896071240443822080028) (lf 2214764553) (lf 2214764553)) (node (lf 864796144030826654) (lf 8486421113790339317824) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 7969849200743446724620) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162439) (lf 7969930293024530235454) (lf 3162439) (lf 3162439))) (node (node (lf 3422904355) (lf 136347495383080) (lf 3422904355) (lf 3422904355)) (node (lf 127008023109831) (lf 963886874530332756) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 7674737328758622568468) (lf 135805726941351) (lf 135805726941351)) (lf 3408249))) (node (node (node (lf 4899020805) (lf 9328721978) (lf 4899020805) (lf 4899020805)) (node (lf 3288719399) (lf 9150503889449974857772) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 909801896485847048) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130745) (lf 122058139484192) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456909) (lf 136354475212811) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503480342) (lf 918839882200645690) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 828759099868315690) (lf 3195173) (lf 3195173))) (node (node (lf 86871821664394) (lf 1008918477186629660) (lf 86871821664394) (lf 86871821664394)) (node (lf 1597507) (lf 1035951072483262528) (lf 1597507) (lf 1597507)) (node (lf 1153045214564942040) (lf 8191029990041315360788) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457357)) (node (node (lf 10773348921001831055364) (lf 136347495497768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12101460473106039095364) (lf 9150611998930776129622) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 7315497005) (lf 999881586956828694) (lf 7315497005) (lf 7315497005)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 123155771523083) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 126458870415400) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 6124949611188743929864) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753461969072) (lf 7305766419586253045782) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 42334217805837) (lf 116557292929096) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 100061598400566) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 7674593206973476683784) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105569) (lf 828755800930730020) (lf 2105569) (lf 2105569))) (node (node (lf 1220629) (lf 774704902646890524) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 1117004865827602490) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007636) (lf 7674539165976971395084) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522861) (lf 7969903263730184568880) (lf 3522861) (lf 3522861))) (node (node (lf 120956816359564) (lf 9150620974244193681436) (lf 120956816359564) (lf 120956816359564)) (node (lf 55530236715013) (lf 1035945568885194824) (lf 55530236715013) (lf 55530236715013)) (node (lf 13134604253569890156580) (lf 7674584206371291693076) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 6040125451) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 954857684640153644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 7305577260705321746440) (lf 7449747535) (lf 7449747535)) (node (lf 135255098540210) (lf 882790193923620890) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 963870381587365942) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7969930278730879074340) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 864776894657544220) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 954868679756546112) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 7969759128750899150860) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 100061598367784) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 9150539935839179931724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 972878684514615316) (lf 15504007367) (lf 15504007367)) (lf 3539303))) (node (node (node (lf 13221798021) (lf 123156845395979) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 918828887084433452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 8191029983444245594120) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 101166210138144) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 12349489316) (lf 8412679167994082541622) (lf 12349489316) (lf 12349489316)) (node (lf 122609976631495) (lf 7969903241739952013320) (lf 122609976631495) (lf 122609976631495)) (node (lf 3522841) (lf 7305766428382346068006) (lf 3522841) (lf 3522841))) (node (node (lf 1261056275651919880) (lf 8486367050803601473564) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1441187619047702576) (lf 1008922877649125440) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123160269275294) (lf 7969930265536739541004) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511))) (node (node (lf 15235063971) (lf 963875879145439272) (lf 15235063971) (lf 15235063971)) (node (lf 1035945575865442438) (lf 1026937269984641108) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2040037) (lf 7969903248337021779988) (lf 2040037) (lf 2040037)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 15032860679) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1071931485487104008) (lf 6107619411) (lf 6107619411)) (node (lf 16711884985) (lf 999903577189629984) (lf 16711884985) (lf 16711884985))) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 123158187737146) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 7305577262904345001996) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 7969849217236121141290) (lf 3211559) (lf 3211559))) (node (node (lf 33537319477275) (lf 954848888949997596) (lf 33537319477275) (lf 33537319477275)) (node (lf 5570617411) (lf 9150620994035402981440) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 7305604288900155785236) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 15369347237) (lf 1026932871938015272) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1035953265466703962) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7969732112650693017622) (lf 7449927727) (lf 7449927727)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p32658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ce04a80b2828b01bc0a2414380de050a0b8c09702e105d604b817487bb01cc1ee43df80e60f7a1ecc07307b13eee1c58fbaa18303f481e422180e20882381c06f0e0542fe2c880368e3b1f2438e50bd844e40ca85dc60d0d1d42e63518f88a16f1dec23343e180e60f8239ec7a30e7942d654f834315611dce39f8772a1670234072824f00860282852c1d905323f4603890a48e23076410246cf8e2208e205fc6cf017d0206026806d010101460288fd0a16303fc22780dca15f03fc22880dca15b1ab405250ab925a0d1449f50a98c3615f236ac7c30da9429e4d18343134142962e3821aa1471d5c35b50a180ca024c3559092a13f19041a95027a04e02fa3b6c7e50ed9427604c828901b91b2603280bf0d921f8c35b807f000a422a15fc2bf01b9426e038828b01b942661f88462a12f11442b15093887201941be9092a12b0194849c3eb07991b3636680bea1231ab405046cd8d9a1aec03f46d38da602fa847c4ab0a3d1aa603286a8a11b1b2405f508ba0360842844c12d09691f363f587cd0c6126d61a189b4953b0d1454e50878d761c8a842c2dd06e140ce1ae82b0a04f40cc10946a784820b0a00bc017017e409c3535083821e0b8238ac7a30e2942060d3907aa0ff01bc0df84d702851b960d6808f0dc91d4e3e98752a0fb043c80e47618e7e1d82372c34b02d61cf43d186e48d5b1ab405f46cb8d9602fa814c327017e40a40b5507b887a3e9605f84691f4a1b2283cd06706cd41de07b82c2846b0c9c11a501380e2404a83ac28d06a941ce82e822b0e1e1f7282ec64120b941c619c82a506cd41be199834306bd1cd63f58734a0db0a5c1aa506b8f061cfc363506981ee099c161503f812a03dc133903ea0cf1f643a2506583da0b92831c28b04314186336905f8d161f5c3f587e88e1f1f24387503b818a034481d466f8c8211f428485310cdd1ac6358878ca0270a2c809505d8c9219b2801c7f90f2b1fac3ca4733a0ae1ccc3fb90028fb31f6c3ec46d18da202fa82dc11f05c11e1e3f587869fef3fdc399505983720d620bbc1b702ed415e16383470655415622f855ea0a704448115017818a032c80b501d80de06f480e5051846e1c4605f90270e21413e0288fcea09b01b407e8088a09707442d982148e031f4c38046bb8fa61aea043c06d009e021a040c0f5010140de03380bf206e04ea824c7f70e65411e06c83588d831f943605045a0320ab27c8c6970feb1a2c7c887f4a0873e043d450218b3a18c481087a8a07f015c05950358fca1c42819d0350e011c16034903e8dfb068c0be80bf01461ab636487e30d7d1aae3b080bf0d5a1b4a352c6fd0e0a1a9435586b70ebe40ca3adc6cd017d1aa605f86c90d9a1a9435486b70eb640ce819807ea0831f4c3ad503f83a2084281ec0511f5140ee0278080a073026c22680dc8daf1f4c36b50378dae40d63e986cc855f02fc36882af0e4f1aac3935033800e0f32371c7c30dc540c63f186fc8dc31f9437047578fc61d5a817c0bf0d921a94816c77b08c540ae05f90298dc2409e3f286ca82e7025c0b95025818a0b0a811c1b91f091c0e08781408db31b643e18702a0431fdc3e5501f8d561c1280ec2ff0281406e38280bf0d561b420bbc097022e05da80cc0bf0e421f8c364501780aa02ca80ac071052e404e0ec8218a02301c414b81d90435403e03e89b2a01b192434a8f830cd5402e02980829f0b025c0bb43538c923e121a8c35301ae0d42804c0d906a91cc62a184ae8d671acc39850078a1e1a02802c1e303ca18fa337c4950f1a19bc358c6b10fbd400e3a083608313059c0c446b58faa1ad43fa90018c921a5a7ffc2cd05c13ff632f831d0d010c7e32f869d063e1a027fdc74906c13fe60ee80369fef1ad43a04ff58e821ad43fa8fee9fe7076c02b82049fe3120c2878fea9fdf195434b4fed890615147f5c12d09613fa63a087298fee1ca23e7c7cf0c613f9e37687898fb61e223c9c7930fee1ba236ec6b10db93f963cd87a70e713f8e3fb87928d5f1abc39682f48f231fdc3c84fe185820ae406e4fdf8272132a7eec293047d3f6e32a834505e53f6632284f908f6124a7ebc01d00660ee27eacd5b049e3c627e9c4e509be04727e8c06d01f602027e7c06d010d13ce1c584f29f9b16fc31f4fcb818a03242af4fc980e60f6c33083d89f8f1f0c36c4fc587b63f0e2df85c90c7d3f0606780d5006d3efe32185a31f7b1a2c3d687db0fd907760ee81df0c7d3eee039845507b13ee632e85589f6f19fc28f4fb588be03727d9c11509193ec629f84309f5f18cc31c84ee9f5b043c0984fab8a7e10d27d4c06d01093e9e3ab8fa58fc61dea279c09b08aa102a276c4f30c6a13b27d1c56d0ace1a3a7cec09b070a3e727d0c44f0abb01cc1c183da8ab3157406c85589f3f11442af408380da03f40414f9d883611342054f9b8912122c31e8f9705bd3e66345835f0fd21fac3a14f97840607ec01b4f958a8e1a3a7c9c68b0f263e463fb87e69f1f078411f4f8d8c8219b42ce87d70f571fac3d54f8b8d161c743e487ee9f1314fc3474f878a9e14b422286929f0b19b434a8f838faa3e063fb87f49eff190432685030cdd3df6320864f0cdd3dee2428487006d3de616383411ebb0ccc1944f559eba3d542d98ee48443078414882209eef11fc2924f75841608aa335c6410cd5) (ReplayFast.packedGroup 6 0x46de0dc8170a36b194434a51b39e6e0fc47a251b188ba0f7a8d7c28904c646b60ed823ea35700cc8c88f7b026146a619c836085ef01bc17b51a78a8214347f5c4831fd5469602f90e8a34710442078cfca34334140aa8ceaa007400c293519f8a82435217bc07309d90bc6178862905ed36b613b827b1b594676291840082d70fd41f88e28821306ac084816aa3370a34161519981320a4c06e5197852e08628cac74306c1464e02f8036a32316348c7c6630c7d463606d80c90436007c7d4518b89a6462622d83de8f2f11543cb518781ee02da8c2c3471efa460e7c18696a303151c058819ea2ff0a341ac517d9f021a4a8bdc20b1d9945e64a2833b15f145de2c0859ca2eb1cfc3d450218b0240828b9c69d0d1d45c634d916f8a7a1a3a8b6c53d2265458629e84ae91e7192433748d5857a0dd2464c11102e122d619991608f2f0e2c1ed43c191e622d4464853d0f2e23521dbc3b700420f028b1c6990d1d44e602c8421070a0ee247fc63b0b5523ae3c687ec9193458c47f88258d361a3a3cbc52f11e644e429f85410f2e232447588250f120e6423e81210931458e8b1916b8fae41728b1c8f30d3e1e548b151698f0e1eac2cd862b0925459e29b83a1082d45962a6852ca2c744e4347516186860cb28afc1ff05c9457630785e8a2b70ebc25a51598cca13d28abc6650625455624184b2a2a70d1417a5151890612c28a7c2cd05c545363eb8670a2970ebc2d551498d3e1a3a8a3c5850bd145163518370a2870a4c1aa47518ea21df28a0c7d70cd544fe350868e857f16242c38036856f0adc15f51318a6244c289ed06706c144ee09682e4a273023c049852f0a7a23ac89888d4a26f412437451358a5e1a3a82fd05f0cd544ce351868ea26311f4295505985264162897c0690ebe410480f875b001a0842896c38307b144ae02c80b4a2531b043ac50a3879a428c03f5127830a028239ec58b0bd10d2e13c835d0da21cf41a54f15a24a3c741f98f14a24b0f9c1f68f18809b013405a457b836e045c0b845758af61a342ba512381f644860298fa8a23f06dc0a0511d840a0b3c17050e187061394870511b81ce011420a80a4a17f15c434745d58b2642fa2e7c5cf0baa18fa88cc5450d1d445e2a380b6a22b0e3c1c6863ea2271d841e55029812209fc81446cf812209fc19386cea223113c1ed510f86d61a3a886c2cd05bd442e3508370a213116c1f05107887a1daa882c06f037a0372881c1bf0281440630c868ea1ff3fa41af50b784fa074404880690eb61c0485b50fd81b611da87dc5430d1d187630e868ea1f30a340e090ae9f6b07047da50f78262044c16f50f58b1617ba879c379079543c630280dca1df12e40a150ed8c021f0c38350eb828600cc1ec50e9870e0ef2873c5370d150c2618683090c7d3ed614d8fb4a1cb16142f750e3a1a24352870c45b07b1437e20a80a2a1bb150c25850db8cfe0c8a86cc44f07b1435e2278476a1ab185c34750d3818e03141aa50d181f2065421480b4a19f41243f350cd86360d62865c035077543163b586d30d6e1d8486250c98b4e0812863c1dd0409431603f80070795430e263813a8de71bcc0e650b7841e0ba41a750b189c61f92856c6bb00fd428622e855ca1331dac85b509586f20f32846c1bd0e05422e3a5868aa0970a6c1aa503387060ef2813c5a907793f1607c8427016d1fde345874b06c10e1e1c483870c7d1fce0d7876a8fe3013c7d4431782861994188430f861e18dc18b47ef811a42b23f5c06921151fa603490268dfb038c37e47e580e63f123f1c44121411a9603586a4846b024411a47db81da42623e9c43d08d11f3e13c90328f9301ac825408580e602123e3c07321611f1621d909480ff019403f459f8c86167a2d0c6430b4105ae047816a841f01a410740a5811a029211bc091046d05b6047816c82df023c0b743cf80d60f3a1e6c06b0799028604680a08807024c20143cb80d60f2a1e9c06b07a50f4603583d0842b01a410a421180d20842109c069042504ee033813a8803024c20040a3811a028a053c08d014d125e32284968937191424d44998c8a126224ac645092908e60488238880b024c202466d8c8219b2338c6410ce1124e32284928b47190c2d1459b8c86166a2cec6430b391f063ed87ce8f731f6c3dc47658fb61d92396c7db0e591c363ed870c8db71f6c36d47ad8fb61eb23d3c7eb0fd11dd63f587748e331fac38c46eb8fd61baa37cc7d30df11dae3f1908c8e9b1f8c3b5474b8e9a1d2a39dc74d0e751c7e3a6871e8de31d3437846df8e9a1b7a3cdc7a70f351e363d3878c8ef31e9c3bc47698f4e1da2377c7a70ddd1eee3e487ba8eef1f243bb47678f921d9a3d7c7c90f5d1ed63fb87c08e7f1fdc3da45f98e7e17e23e1c73f0f8d1e9639f87a48f071cfc3c147558e7e1d523d1c7a30f891e863e187a08deb1f0c37a47518fca1d4237bc7e50ded1a2e3f9868a8fdb1fc434547e98fd21a2a3f3c7e70d151f463f7868a8f971fb434546318fa218c23e0c7cb0c6117e63e085f8a0c701c48314ff18a8a3fc2803c65d200d3f7604c8fdc8817026c20540b9812a02e205bc095016d08660388218843b01c410e421b80e2086a10fc071043d08fe04c823e9f1f02647c743db80e60f6a0a0c06f0281051e0378146829301bc0a4408980da022205ac0950169)) (q (ReplayFast.packedGroup 6 0x23c37e52ad8a3e4aae25490d4a55316042cd52a7a54e08941148ef30c363b2a953ce9d1d7e089c30d8eaaa4eb19849454dd38a8645426e6d2751b21369606a80c308ee183c79a8dd31b4a4a9c6e64da580e236942d98285089203540618477081a0df43b852a7883a4352813ccef034a33aa79ac42521a9384e70981511cd939061f38f349a5300a400c90269a3b347472081831a5134760c2817b1a394a9671281511d0137c6039806f1be205346c7515b8906150c8ad52a38c921a4a94ec0b1086942262a29088a5030df4200521981a200947ca8170a14720dc28f4e39983230c460a817d185d306660c8c1b0306318260cc18502f6306270ac4a70d1d38269488cb891a7005400290a290e317d490c48379bee20da435c07310d60fac1f88dca90d701cc0368869987e0f8c61e484780de01b4940483791a619fc7048837108e22a41f583f100e601bc70a8f31029a12ac6dd484791a619fc038806d192e234c41b850f10d2219442388a290d3234c41b850f0cfe01cc036886b108e177443983c91971211e09c88d30cfe01bc0368c52906f38e494e88d30052006470485df077a19fc434883300da20dc950884690d3177c2ee802900320ef4039806d10d221c4951820b196e32e41f188b2a54701b443292a1873a32da434c869106d4a767048e390bbe234c33f802900320ef494e88651066082c2ee88b2a53f04dc09a8016a53b01cc948c3eb07e23cc271cc8d30cfe38e4038806f1c06054472f4e3980e201b464b48d3a4d24a74469806f252238e294ec8d300da49a4673529b9c620544746528988f6124a469d28902ba05544694df78cbe0c7493548d380de234c6fb52899c1201cc037806d251231641f488a8a51301b40a98c7d11a74a244694ec980e201bc0aa815d1bcd3a6e74d82291d914a66039807100da0fa41fa8c9c91f722a427c88da90e321c410588faa52f088c94ac2251961421e039806d19d216cc66d42ada10e0ab2469d28d2516234a704d2691c11396e6ff8c9102a2396a949ce0702a2398a946c8db0a0222a2945c07300de120c27848d3919e141c454486991a6082c434528981aa034432e85609c133824946806f1c724a24945929182a23a52425c3c910954a367049289251a4a2c037815d1bed4a3e43688f10416210a946d2891c120554945c07300de01b46738c5f097e3372435c83b10d6082c2ee88dea51301bc704807309da236a943c1511ce94a1665e815318a538269348e08a50349fc9408c3900de01b4941c14b18a54a06037927f00da31ba93fd27f02a2055c6b5527f9b1205346f546d9842a1b6409d527d98b6052c621526981aa03442af4f098d3243ea732c1511ced382633f8e0924d2186c4218e65044e3c22732c06d197d36560a681511b293826038806f00da328c70481511cc949ee1a28fef24f30d7c93bc74b0ffd49d60a881571ae549ce13182c2a4e301cc037806d1c2a32e40a88e6ea4df089c1128ea4a4db07fc47f82dea4d701c403782cd062949a6037806d1c2e32ec0a88e72a4cf09dc3f546a58d4a0842932c6390c7a07aa931c1b724c3136c0a1525f86f20f941e5525d839e496e1428210a15b42b43bf525980a63f3a92bc021005200bc01a8f7b096549563a9876ea4a73f041ed525188ba0f6a927c58b0be14936210924b870a102a924c27b01ca1d6a923d00504311dc620186010f461dc20b7c52302dd491603381b30da1490e24483930c7d490613e8214a47f08dc38b87c30c0147fe8ff8600a47b44f4338523b8f121d128cac1c7232948e6038821b005a037291bc7d70f56166a3c9c793031548d624192338cca18fa917c5f3245d48c62a08578a45f0e6c2cd522d873a45a2915c7d10eee1062914c66509d5489e346840708614896168812705c9488e058826ca44317d419c81ef054a098290fc059017143d604d809921e93d0679c8cc107ce3d0290ecc971d9e0f9c76851ed8a7204848f6521b8a8644fa69dc24f1a7548660f785a2a42f186c1ba521586fa005a909c63d05c1484631985eea41f14448ec51f58a7e47d2906c7d70cd9391e68b82491c8d482e7c08694a413151c21852078bf61a526bccd891af205f467c52058d161cec82b48bf8a7614d445f51df812a02648ef5203812a025c2a2812d0339480629e850d22a147fe3d186d0a3fb026c04c90e4a3f719041a38352a3f3026c04c91f90c2217b28fcd13f0d1a033406591f2a3ef09241218d409d4f34c41228ea6a3eb026c04a846f086147ce1ac8372a3e31f2c3ec8670a3df11f424a51ed88f613f424a51eb8056006c09851e9812a025c0cd51e785ba06728f2c095013209ba8f1c5bd0c7d47863e887af0b35477e0ff826e8feb1fd434a4d25812a026415e826c9a33349468c51d58c9e477a6c5cdc70306355a692d1d51b16060c6924e3d8e6a1caa357c6af0ff5346668c8e3ca3bf0bd433591dd8d661f828edc6b10929476632e8680a3af00ac06581409a3f06140bd8d1ea0bf1f043fd48eb91d6124a6bdc64120bd34666bd81851a3147560bd817d19f5474e0c18d2ca3a30a440f0821aa39f0a2c8e151cd80b202da8e5ca0b13f20e6c4f651c988b61f928e3c1e703d218fa8e2c09104ea1b428e1c1d904354706222837d0b660f4a8dfc5b307a146f604984430ed546ee07280ef183546e611281cf03e5) (ReplayFast.packedGroup 6 0x452402548fd83a21faa37ec10b0096074c355869f00e601bc37e88fd07ea055471748fd80e63db41f888fd1ec11c1613e87048dfb1aac025810b03a63e8c0398f7107e60fd47b18f6f0dfa4352355c1d30096042c039806d0d5630cc66d8cd907de30bc6674c3380da30cc67083e3185e334a619c06d07d20f946688c2f8d3e23f2606c6b520b923f6477868e870300a400c838091df00a400c84ad119f14fc1dc489580e601b465c8cbd07d232ea355c04b0216074c7d186aa90db09dc0e7824f0fde02941e386c30e02084241bc22324cd1aae039806d19ce33741f483e519c6335435586fd8052006421284ad07711aae036807319ba339c1f490d519c5074e025857103a50d4e25592b283a70d4c025810b00da00a400c86ab03a6338c1f18cd509560ee434f92b283a7074c02546ab86a601b4039804b03a633722dac53123dd0d4e025835307ce0fc42b685718ade43522b6c07300de38bc0a88e8a86a7042c1a9804a89ff39cc1f58e6e89933a041f58e8287034acc1dc435380e601bc014802500320d4c25583b902623e542b8856b0702054471983eb1c6d0e0674983eb1d1d0d4e039806f06a60fac952435386a60dfe71381511d050d4e2b48e2b02a23a1a025c381106e23d41bf88f106a613dc325866b0fbe1b7427f8805021601c4036856d0a3e12a40af816309920f8c02590d5193d012e1f183c7078a01b42d992bb009616d430792688b6b073c0d2806d19ca186c65980ef04464a7a264c83711ea23c4325866b0faa3e0426492b88adb20dc47a837f11e20d4c27b864b0cd61f547c084ff00e201b464b84c98b661a4a1bfc353106e042c847810b09fe0d4c1c0806d06fe32dc1f18cbb0bb623bc1ce92ab119d0dfe0858353070213dc41b851f09520dfc95c806d10860b746458223220232aa1bfc353106e042c27f838107c6147c254806d227e225409690d5103a071c63c435389fe042c06a80d106fe0d4c1f583ed099215b447892750ac201c437e8f468adb03540618071079215b446d8ef3251611dc20d860f0c6617a21a9c37f09fe0354068807100da0d4c6738ca10ada23c493a85608adb20dc47a85b50b66130e335917d0fa90dfe27f883711ea01c403688cf0a0a15b4650837f19a60f8c1ce8ce10d5623ba1bfc071106e23d4467850500da15b4650806f18ba13fc03983970ce21f5c3ea87871f02125c23c86270986236c278866506fe1a5a355c60f0bb6421c478456d906e23d4467850509fe0fac2648d2900e21aaa264c3e707d601c47b28eeb0c36132489244ff906e23d4039807100da13fc2b688cf0a0a428c66d8eef1ec20fc47b6861b09923c722b6c381021615b43dac4a900e601b489f8c75112a071c096881c8adb01cc036856d06a6336a2b6c4ff01aa0344061807306a63dc47b083f11eda11dc2a184af0906156a27fc10b00e601b427f84610f6a12ac2d883530ad91ed6230883711ea01cc03688cf0a0a423c2b685b08dfb0b74355d2a7108513fe085883711ea13fc79a86aa86a720dc1a946ab80e601c40368f3b1dda336484782ee89ff03540618029003211dc1dc84ab0b621aac27f88db25161994330928e8d5703540618477005200641dc84ab0b6201cc036856d99b63cf4177c2dd05de15b22d8c07300e23bbc94c8eec8adb3af41fa8eba8217042c086c07300da30fc0378d7102a2363a085c10b021a0e02264c22710850e0603e884286ff0bb443642ef844a210a086c10b07da0fac037810d1b2a35da086c06f1b9a01bc2b48d7502a2364a085c06d188e042c08688370a2231141f483e503aa310c1778c3c821b042c0368c4700da04341f483e5188630f40ea82ef06a7142c47a42ef80da018c0148019240215b47ce8d29077230c46208c33081a109c90c80930882305437e8c2e821b12e40368c45099a135408681d38aca15ac347410d80da31140388c3500de30b46068063100a23d43558c4310d610ec0e982ef2582312408685ad0c2230dc0368071186a210c2f082230b5230ca086c805021a23c2177c06d01e230c20e9c06f00da30b40d28c30821b01b40ea8071186a01bc6168c0d00c64b041778c49058a478a085c06d188e042c41b928d0a3a3112085c06d00e230d40378c2d187203540318c31034a054c6228569188621ac21d83e301e219fc08583c90986132408681d503a602340498c15249a31020eac06d00e230d414282771892184461b41d3834a1b4480f81d2821b01b46228c390cfe01c461a8c0d039e07540868c330f521f542d4859f0cd623f20e9c139042904360ea81d30f69042e0368071186a01bc6168c0d00c6200c47092c106a60a0c176875b206e4104009810b021a0f4c2da85b1257d0d4e0368c0d06a50bbe3ad904107a6004c1c0837f206e0bbc95f52c18b660a143ad904107a6004c1c0837f206e0bbc17592bf8cd61ed43ea4dad988a0fa462146ab81aa030c23b806d00e230d40378c2d00e630fc031851f0a3a150c25c8483096a30c420d8427034a310460a80930882038c30d860f186e31246d686ab23814af62af84eca57701b495d8ce10c1e33a295dc83700da147c25490d505ba323a95cc07100da32848478c9a8dfb010c37e52b78a864aca95ac6390c6613c2959c02500323e5409852b18a864352934d26919c54a7e13b80630da2407c94f820ea55f))) (q (q (ReplayFast.packedGroup 6 0x1bc95e484b8096053c036804b029631ea2b7c04b023e211a215c029003210ac2b7483b849e028203bc04b00ee20ec08f8df09077012c0ab80768f6b15141dc456f894e0ee22b6c6c1014110a621490d4894308947544353830a038c05142ef8052006429e88ce821718e425a4077809601b4039806f18b2052c63a404b821601dc2b682ef0096035406184770cfe0d4c1bfc51f0a3a04362a184830969012e177810d00ee012c039807100de01b40318019187232e464b8c53196e111c0d984c706f2183c30d8f41194e16cc1e987610ade438c61242ef821a01dc039806d05de32e465b83e319750bbe03b810d06fe15b4085867f0a3e1ed403b810d06fe042c33f82ef0096152c039806f0ada147428f84a109ea198485d807100da212c1f18c9b1076335a425c07100da327c672883b8b6623c2401c07300da1bf66398c7907c631d22b7c08d04ee0394369456d821601dc086856d229107de13b81f68adb009400c856f0a7a1504098837e893f01bc0368c5707030f8c62d437f80da21ac62141f784fa3292086c10b03ee15c40fb810d02160dfc1c0807306a6363a1c0c10d00e639ba1bfc1f7021a042c938807300de0d4c0a88d7083ef07dc1f8810d0ad90bbe0128019095204c42a0851e841b093c05241f780ee0434039806f25490436106807d07d60f9c025807700de04347138dcf098e07dc41d410d841a11bc086420d87d60f9c03b810b00de0834177837f02a20d4c713437f9d060d4e33f92ac85df36946e7420d80de384a086c3eb07ce01dc085806f021a0dfa0fbc04b0216152c01280190a1a04c42a0869f0af1043606a80c30ae211da03bc029003201dc1dd810d03ee08342ed807d109620ea106c10b05de19fc0fb851d003200a403b806d077212ac253810d0096152c0378c2d098e1a7c44a857883ef012c2a5807300de042c014801900ee0ee424f84f50c6e12ac1dd85a905c901de177810b06a601da0eac06f00da06a40d98c4a80ef07540fb806d00ee11bc62140778216012c08681d503ee083426381b30a7e111c038910107021be421384211b5236d46ee809306fa01da37cc15119dd0e06223840d0a7e08340d9910108de0e046da420d8a7e01bc85f8d7283ef07540868397009601bc0fb84c71b4a35ca0fbc1d50096043422382ef072e042c038806f03ee36946b98da903661be4681842b084237741be91011b6a024c03bc277044e03ac031875b00ee410494f83d30022083481b46f9872e3694206803b01c20e046da86f9221e01c46d480d30186018c16186110482378c14287ee8df3129c7db438181c200ec0388da900c60064013822704ee21b43f78d9f048216a410241f780da111c0378c43185a07dc20d84270366310460a806d00e230d4031860f0c36312461b91c1208249220fbc08d012630542108c4083ab04341f5804b081a111c03681d500de30b40d980d500c630c407884670ef646f43b58c41011a493460a410d809601cc08683811bae01cc0368c3f100601bc6b881b3087a03b40388da700c600a400c86fd0eb61b4c37c878303ee0eec206846683ef16542d48d9d007a08940e781f69197073c107480380e201cc6d38277050a36cc3088dda8dfb0354039808d012633fc9268dd487030bbc0858029003212ac1dc835386a61a7c1c046b18d6219c2086c10b0ae20bbc08580d5018611dc1c0810c8b631a3c33e851e8703423c33e835285df0e0486a810b00e601b417784ab187236ec1f58dbc85df012c1c0810b0a9601cc0378d29097a15e433c851b05de0b7a25ec68f0cf2147a1c0c10b00e61a3425385b1097a0e046dd45b180da129c3468381187112f601480190216129c1dc868d2432107c212804b0a9601cc03783eb1c2e3d0c72684c70a4634a416f88d905df18f431b84f483a7074c65c83f31e61074e1f683e5196d042e25e8029004a0064085853f0a8214f41dc81d302620bba0e9c025003204c4039806d03a630fc1f98dca83a70fb41f28c3c8217042c25e804b0a960bdc06a80c308ee10940e9928d05df01cc0368c451bb20f9c6e841d3897a042c06a80c308ee1a3495b410b897a012c03986fd11be200c0e9810b05de16c20e9c54b10060bdc03681d311f60fb41f484bb07ca232c2568cd083a7152c17b807100de074c1f58ef31c6a0b742638ebf044a20ea401c0250032150429e8130897b012c2a582f700e201bc036910121aa1bf446f8c2f097a111c46d8cb119c2317465080f304ee131c40182dd248a324480f81cf0446083c17482ed1992074c619857291b712f42a582f70976236a25ec07300da152c17b806f19b6316425e88db91b615cc33d850b11c130be2a582f700e601bc65985b11aee0fd47178f1b097a30ba6bbc07300de4a6a659c6fd0a960bdc038806f088e0fb41f58ef31c6a3c8416e81b3098e03ac1138ebf100601dc0e79267078a4a7a619c0d301a21a8c1ab4c2f844e20ea44ac06d00e230d40398c3f00520064237860f077631242ed889491bf01cc46f8c2f1bb20fd46eb4c2f87da0fac6f048df80e601b46d68c3e912b16cc46f46fd80e6225437e83ed11df0fac7a246fd9e7a1aae1fa8f3a83a7152c17b806f00da317426388da8217152c17b807300de01b466d8c59097a236a025c10b0096074c35586fd07d60f9c1f68c2f11de3da42b38f64985f) (ReplayFast.packedGroup 6 0x163c31f52c180aa03dc05952bf8a9a2fd295ecbfd0a6a266295dc6390c6a085c2ec52b9870a4ade02e83baa56719048f852ad8cc218fa7fdc6ef1ff54aae4cc853b179d4a9607781229feb3fd41b0529f96a614ec4ad529d8a76244294dcbcb0a76265294cc05f00b612d2947c3451f314a361528f98a5172f7429a8980a4eb17ec14f861ea4e317d43d352678a72499a934c5f3074223aa933c531131d1eb63d68744a4c7017c1de525b88fa23aa8b4c3a122d12f162988537178915ce29f8572a24b048c67947b1a24a1ec2924c5370fa149062c0864b1f1948de331831491d719144755219813a063a2bcc46f0af1483e3c786df02c515ce2378572a3ef14147be51d3838e41c28e0c64b0cd946fe02b80b8a37717745d851b981fe0b0a8dbcf8b04bd1de604f87ed0ef2105a8d9c3b90b5546160148864a2fb45f44c0853b177145f629b853912ed45e602b80b4a2ef2d3429d8954a2d70d141b05165853e09aa893c0f9016944963c6849aa23f45a48a65117889a116430f50e38be601da86fcf571ea60f8c7a750d19f7a167285fc29b0c3d428e33085d8a10f059c4b645258a9a149283cc6530a9a3e42814c0d906ad3ec60e38f8e9f2700a445b4889805222227c7c3451c2d3d1624480369e8741e43354f358caa0d1434a4f318cba13aa78dcfe522613aa67c991309d4f37cc3fd4e9b8c7218cc2754e93872e1262747c67f18dd3a1e11185b69d03122c31f4e55891604f48ac4e4da36632f2722c1210cdd1ad635a866a9c6f0d0c59c4e3381a600da715c05f0869385e89e8f7c9beb0ecc10085aa9be71f6482e4df1857a210a6f1c3b3086937763d3916a9bb700a4408489f8052227a6ebc655230937560d690288d9f06b4367483781de20da6e7d1f71d4d373604692489b9703cc15847e381da1f8a0c4c33703110836021820c82df06bc0b74dbd807a46e26ddc449237d36d607390de9b6701048934dad88fe459211ac27f04691f4e07887d28f9f03bc3e747c985021f22630c1e318c1236602f88d8903b06ec40e435380820d4a6d4c5472539235635088d49b4f045c9314da581d646ea6cfc3451fdd367608b911e8ad717042b54d958d36483a6c5c05521a135de1488f8e8d4b16cc3524d73852a0372694c45b09a644b2690c08f012611e429588e499cb1f643364cb38a261a0263fc1ef0bea45da63ec28b043d31de11691770f561c2a630c2f90439317e0ec821c98b744548884c498ed6003c1e548d38c7a0c52352c8d30d49310622f81c10abd30d60e89240986745e4199833712a9255e199833712ad30be29885390a6e25d247dcd8b1ca9225644a91d31c8923d629e84b091e3199433183dc91c30e841ce89ea91bf2fb41d08bd4809b03d402648db809e3eb246cc2630b5221b60ed8204831314d40c4486b8b1e00da261c6490985212e1c190d890871a8430f483b8b8a4942250ce9b044e128240ec4570abd20162c884090bd11d462a091488adf043c17d81408ad718cc31c90050516086a25dc0590165127e1f7841501ce10ec1bc849f24be41043bf8462893f0fbc20a804501ce13f41d1875108c510ae2818be685ef03ec04442ef81123f3c064802107b107562f9859a80ef192c2c092370cd9018e2f98f8c809716cc92d40478186006488b80b2805300a40238077009601bc03183ed01ab055c6fa406380de01b462e83e907ca316c62b886b05de3e8c17b8c5f0976018c41288e080c701bc036850b18b900a6037806d008e01dc2b58029189601bc06a80c307d6018c23b8df280c70f9c1f5806300de37cc03784251bdd018e86a83eb00de37ca014c04b02ae15ac02380770096047c06a80c300de01b4014801900c6305c0c281d508ee127c1dc881d094e067a0eac04b008e01bc0368063182e06142b5811f103a151c0cf406380da011c0378071189e15ac2b780771076127c62d842b087619fc88088f518a209dc031806d00de01c4627802900320eec2d48c4d0446210a031c40d100a03c4031909903aa069c606483b81aa030c2148476906f061441d456b8ae201dc023856b093d200e2d48771859a0b9224fc06f093e0f9c1f58e2683eb150c25a404780960534023884b009615bc0a581f50ae2011c025814b10051bee1f18ce283eb19fc28e811f01aa030c33f851f090612d42a184771005011e025814b109615bc025804703e91b562ed83bc8cfb14c423e849283eb19fc036814d18f215c428f84a721a906ae23c84f4808f012c0a580468247073c41b404780ee10ec1f5884b009604142b7811f00e201b40d5856b18d2306c33f842b2202147428f8c6d091e09dc023840d0842456c63b837d0bc21a3c2d6860d0ee231fa023c06d00e231a4061802900320eec05b80b50b2a16a4120817918ce011c0e7822303ea1bec36a81228ad70bbc8a441ab9096012c03b856f0ad6129c082811f10da039c04e808d08760fac038806f00da0094347867d0a3a12e4634819f220231b413b86a121b60ba433282cd206e0c640d591b718c121b6425804b00ee15bc2b584a7229116c634f8f888ad7039c020809d07d601c40368063005200641dc840d11b2107c2d88d2918d2319c7c4856b220231f463681b3044621b246cc02900320ee42308fb11f6d233e246863e912b06140bd8d209097012c0a6884a90d74a3406a80d100e6)) (q (ReplayFast.packedGroup 6 0x2db2598c33306860d824dbc125013a06640b29243136e2cc45258b2713ae0ce489882a50f321c7412c49b786662a344db8a20a487027482e87d70e321cd445a8a450672096415289d08987147c6e484c30d224e8a919c0b70192102a914c585228e17bc0ed924c9d4f0b349194e7f866a415a6e4ccc91cfa05447114317862e0c3a123d3a5048e2da62c38035081249ba123c247085612249ad8035274a00842c385db016e031c06280c9047e157c21584f70bd643942fd879709d648a43238f8326d64d7454687ff06721d2c96a8a208a2b157c40e81bf03320b7428f928689873a547ac835d1e45091e3da82470a8e102486a842c848f00d49d280210f6a161c2d585db016e031c06280c901ee434c11f855f0bd643942fd824709863a9c5b48b6c898714542618dc9257e2ff26e4cb3706863d62261d05d0986427c3eb936506861e1c9b3867d1659091e1c88797048e2de457f91fb1566147c9144247978a091c92186470cca4dac7c187f90ffe4d743c3874b151a0ce496a8a0f13ee280c1cc939095e7332c73f81571b91091e16b82cd1f062a34579935d06721fe46098efd1e02091c3d34f838c9241747c1936a89ff13fc63753a58ea24e940568095274e18ec2c481ff05ca04944548036a74f1ed49a24f499e5a3d1c3488f48a74b1ed42c39344a7473a5c792835d213d4d9e9b3834307322c6a9b1d3631b8d4e7e7cb938b273d4e8633193870c7d4de69ae9378a73f0494170539d86862a5a9cdc5f704c14d9e5a2834326cd4e161c19252a6c30e0c9c549b786864b547fb832c936b4e144da89b6a4df49348a34c87a6c2321c9378e98a7330a9412c4eff9e263ad41218efea72f2d941a18b26a72b0c549c9c11b0c7d4e4650d867d141d4e3e30c8f94a6f71994740524d8bde181c11f51cd824a00da3dad24d00b202542d487b5227210848e680c326f54e363eb8735116a29129c5c2cf05a200da9bdc3ad26f5460e3248671067e460a9c3c2d3270d3f1602c8fc4a71303641ed537589ba134431f47b58b4a49348a385ef0c1a181c7ca823f006a01643da5361a6ea4d829c3c2d5006d49360ff924ca70b0d141a389c6a70700a441953818532086a9bfc50917254df659d834316fd4dee0969376a6f32c141a38ab88d631ac45f35377a44a0b941678036a69b124c33e847b17dd493602c934d0b0a451c2f59139070a08ec92692251f814dd61148223192d4dce09682e6915300a445447b58f6a1a3a9b8c66509160b5431f534d8bbe4d329b5d36b0d294d369a6860d0c221a3c9b68265032a4dbe17382e5059a0c8a9b6c1ff04e14dae79a8343154148260589208a6d318f41885367961a15345854a9d86862a729adcb7916be14145a24af39e6a4d6c3288af2a6b73cd49ad8694a6c74d8c7114f079e5a3c1c1ae8e749ebb0d0c7ae536597b215345ee5363829a33229b0cec724de329a9afcaf9068e2ab29aec34526b70d0c5534ea79d4e2de29acc72d0ff520962a088248227044c08a863ea4ef192493b535793ee283c27c8a14a6ab151c21953539f0a065a9a8c2c7269f082c7ed534d83fe1844135534b823213c2367c1d10d9d4d26510820b181141e62999078a68f0d0c84f534583fe16aa753cea725454d0e1a2900ca26715048994b5b96b6141c9a14b5b96b6140459f534389fa2d025edcbdb0a0e13f45d053418d363ff2713c5090a162982712c5030a16298a5edcbdb0a022e6262bce2718ae0fac712533f89e2440c275533d968204e4554533b8052215299cc0c7018a0d5a99bc38307b94cb62a6847f1fbd3f561d0932c88cf41ac2334ec39faa3ae26b1cf251ac6093c76153358a2215da999c5dd23854ba697487e6a6630c8c16f52778ca619545705003a4ee1a52349c6530a9a11fc8018692a65f03242b1532d873a2e32995c39d10e14ca62988bf8a64f140c5f9532595ae14c457153238d423f841ba486b8cc218fc2c6c58d10d54c869618036a63f0ea425a531d80be0eec98dc03504094c6631785268d6b192435a52e186724b8298bc05f218d4c56244858d25594c4e8358462a6231d3435f51dba3b619c28d4c32305c1422e19c908b23514c3e1d0839d170d4c361a2835ea61702fc3d08552a613194c23f854d20061a5a983c2a514114c162879150a607016c38853018a8e458a3d9c25f0e3e1eca97fc20b0b6d4bf65b7833915094bee36d8744a5f313bc278845b0abd4bde2a58c0ca5eb141c27e8b9aa5e748ec24d4e938a6211f417285ab023e3a4a978c0d908ed3dd61528f74a5df12247cb520b823605123c2d20b0f094bb6244863ea5d70c747ff52e99fc6149a973c12904060b92972c3970cf94b8e3288b9e854f0a9c15080bea5c30a9493d52df87323f6296cc16503311b9614386e4978b2f1496c52dd8732496a96dc01f006a0ee296ccbb90a662f728c7c583231d378e2a380af1bc51ac62838bae892f1ac424b52d78a622ff296ac2a506bd4b4e56b850515854b462988b6ca59f0fac4fb442b88564b44967442b88562f62968c4fb0a0a2e6a967cbaf09f22fd2943ce19250e32f2966c51d095d4b2e281850b1735156e064855aa59319343278adca58f3f04065855ea4f349e434a52c58a9a4a8a5b4c54d16d13dbe241850f095d3d9e0b2852a9e63120c7984ce39ece3dbc1f38ce29e63143c79852c38cc6) (q (ReplayFast.packedGroup 6 0x4f061ff85e8a7770b1c17953b98e6a0ca29d7c07100de18ec3198314a6ab325c2d98cb8a4d7198c935528b86360c3a41bc041106d372e13d8dcaa4cf02c49aa52318d4648c2106d26725150396072820c9b67038c6d951ab806a46aa1a5c1a7069549c632192708577190c3d342b585760ad406e53a582ca04b40cc539f8a661f2a9c7c1ed24493f5e02e8fd7026138c67468cdb02a238c296fc53725bd4e3602e83b8a6f70b44170532383da168a89ed13d0cd94bb629a847d024212547f38188a5cf17ac6bb85d8a5a7025404d8432a59f04f494ac4f1136e13ba941c13d06294a0622185232501496e9c3937aa44f025c04a8196a3cf14c492d4e33819a38ca8d9c15702963142829c63b0c660c4a2ebc5d70c7d3ede23e8498892f113423b423da5a62bb2023c047047a125c0ff938f04e1125e023823d03fe09c48808047047a07fc750827120a6151430885a5228e125c9b74f69a28606e40cd4f499d9a089465a4f238c3639326bac5891ae93bee1058b569df34bc42af4ea3812e3e1406880369d4316142d54e9f8cca4bb26a2c203273d10d60cf819b024a10d25fec2cd232108f66a2823d0ea21ac411e8bfd20a6011c9ad905d0fae1cd42c293910686427c2fd819b0bd605947914e818c0e4ec430f4de3a4fe31bc9418c389bbf01f41fc4dcf846605941964d638bee14dc946423d8ea208f46a2cbfd025a011c0cf4d3f875a121425a4b698c0617aa28ac6611d0110d604b8036847b08f47c98bfd008e161434785db16d216ac86a860d040607ec91484350bd608fc7ee80c701ae036c7d4851496d32ff48298047151a34fc5b493bb07661a3c829809b0f2e106c9c5851f0b0a186430685a90bd60b948e8808716f2351451082a5252a3b2a6a2cc911d563a7475e8ebf044e4b3a69fcd3f07720e149148dde9a7f4404347820300ba4b9c6ef82e7033a0b34306881d1f6e0d447514d3d84664a1a69dcf691e9d130e77b8d3b1d3d125e2d5805d1a7d0c1e6e78ef91a7a093c750423d8bb608f2180c09b274908f682986710fae1e1c5fe868f0b0a4ebc02390d50c1a17ac8a380990f2e351491384351bc620141cb85a927724e2c28f82e505be04940438037064608f4180881d03350c06172811f0ce21f5c3c393b90b0a17ac04c8efb091a18fc1808307098635846b193650d223a4c24b8f5309822fba261c4c314ad3bee276813f020203726a2c58517fa1a3c30685eb228e414c33893af008e35140fd8fdd047e031c06b80db207a145628f840b0a2a00cc7a48f8523cd351611985ab1a7e007c02e8fdd05ce06740b2881d1f6e3514751cd611ac61a4475a8f13049e355a6a2d38d14ad34fe99191b29a6734cc77d8d4504923aaa699cd330486093c69f4d339a6609147514f23846622d26b0cec11ac2093c7914a27868a0d0c51353bf86860caa9dec4510ac14eee8a3860f08614ee644f80290cfa22927b5c0c1019a0b0a7b4cf690d223daa9d5c0db27554ec6144828f0bd54ebe5fe9100a19b0a2411f4f8384162dc25fed0cd03f64ec482985410a8e15143468585275e48a42058391277617ec5fe842b26b63a9c7c186b097fb17ec2a3840b072215042a3854527722ff45bc53b98a8219c43ea8f810406151c2a2852f0c924ee484f936b067e0b3428f8f070c7e3f3c16e830701a94eee30f85eb08ee031c11f53b98c822bfc52b83351bba17dc5a950cd8a8a011c86652f1818a4bc29dbc1b702854ed67808d49049e3ab29a9c2d126a5409606b9024a763414c2a393a92761466e869919a9c33054470c53b38c22451a9d8c5850b5618448a385eb070a0a2420593ab81920b0a829c6a120a64e662a0868ea0a7414c842c6a1223136d60228db4a0a7011c9cc93ab0d42066c0cf9053210936fe65e8dbf029a38629d7c605222e451a9d5c54727321a8402393a906ea0dcc16e831b032e06e41ac80c701b60a6c9d553ad9b3a03529d5c4770c3d4ea68d793a78b0a3c7e30885ea9de33bc466f82271e3d4e6635093990d1d4e961c28036a7470e1488b840aa733011c12390cca7232c3c2828b20a6470e142d550cd8a8e16146ef85ab070a3f5c8d9840b025243326efcddf228d433606c93529bbf16149268d75803e00d48d940d581aa364c62281511ae90abe504820b17c9091e15e8270808f091c35091190ea2091c15781ff00ae1a8434786a1012a151c02380b7018e031406480f7264643341b942af848e44fc2ed824706b602042a3819505ca0b9c31e86370c760b3c16882cd18c216ac28f805922720ee4937838304820af499f842b0ab2051406a8ddf1bb2110415740d5a6ce035462e53678296053463d4de59d0a334c6e8c1571ba10abe6d58d931b6e377c6f2806904ee06a40778093055d1ed61c8840a848f1ed41238545025a12d425b84830ea21472977c315062206f40a14bfd951a0ce45fe52dda5de3a9a5fecbc5179e2ebc5f38bfd0bee4b729aec33927314bbe9bd92eea65f17ec84f52d586724b52123c751048d4b66062932ea50f17ec2f545218e6a1f34290832aa487123408a82e0a4670a5c10d49b788b60f6a197c0db06a9091e12393a50f6a025404e85850b5607b402b922907fe48cc2a381fb1f2a18342f58233047e034c7cb89b716f2049482e8aff0fae1c6439a879514ae0cd412f868525b20cd4197862f0a56) (ReplayFast.packedGroup 6 0x45ca3a907f1a0944960df81429f4b10e4078806b012650348928d0703523e92892d041279212e489281a5034633ac9db8ceca24b50340358093087203c43b5877b224a03c48c5d4751a09449621c8093209e33c489294af19fd44968c585ad0b9a4492a57c4390ef6496467e91a307c6118aa06c27304ea09dc13d8cf519e6503468454ad87c652ae92c8cfca24309dc21d806b01e6032422f84591a0e34040498cef03521dac3bd94ab07c6448467e54ab8876118c89091a2a9530da467c4149829233aa0f1c1d903c60b92a53c0ed00fd52960798468a9470c0c67c523f850248faa50c289058618f413182e4a93f0bf467c48fd812223f2a4ec223044e33c460a949b2182340aa4dd497209e3052a4cc7a30c01525e0798285044e52561f586a4a927106c67e5491889216cc048828500d20f343af9041203e1f241749491291e1d6aa48c0e919dd523e6ce948d99da068c677548b87b2522627294878d22341a8f1c5b306f211241e945c38b86478a7b2d48719a60fac7b2548787c60f9c67046b18d624dfe285937ea90b0b7c7ff8d7980b604c268bcd171af1520e1a189cc9c6f38dc5be4ab795462ad41a38b0095470d141a18aa2954b2adc1a283431549520626c84cf0c7d51fe5138a29068e28e2a3ece7528f731bc0aa8deaa8f32acc1a38afe9acb16042dc4d0f82aa056c0ae8d649a17342c12482431a1d342e68582451bf551de274863e9c27384c65b50ad81da42b49f4547588760fa4234547380420f6aa38c2e90f914fa620793e8a8df47448e7826ea8db004c1e5546b98fa4fec5b454699cbe380c0a88c96a8cf17dc3d3546586860d1455049e393c6071c488546384360c62a30c0fd0fe125f6a30897d0a0e259aa30c50109fa25929cec3452739097e2fb825e8d27059c349545f86760ccc4a04187830e4882971c65325c551762f98a5ea55b0ce419d891ea3eb107ca094d83803e00d41de48e789064ab245fc47b09f6125244ac47d02421252410c69f22dd10d644a8d828047008c04a802f003600b429788bf086a206c299881323ea208245fc535117e47d447352d38a860ebc969545b8d161d2c5984d99849209146cc4fe59fca14aa927c09b0132493a90ace6b02a238426bfc14d1b71218e1a188629a3b110490a4c85819a032c1aa4c23812a02641364c219a3a35fa60ecc21190a30741218c22990b09141248c8490c70d144314ca5813602642f74c8389560ef2610cc211906093c65254598c6e0b7a085c543075e042c8a55457965a14d44a5545592b614d45b654538a76252aa28c4590815513e13780f70169400e1a19003166151368e8856b0bd5512e2dc82f128931acc3df544784ee0842a22c7570e9d510e213912aa88316048f0522b8c9e44f2248c5f3245501260248490a03303cc80c543f8cc60c62a1ec58b0bd54bfe32b92fea2cb0ccc1a08f7906be08cc8b240a9815209c2a1dc34128730ccc7cc534ba6964cfaa1bc4d31f75491e14b92469d770c4418a81bd272a48d40a14c8f991e0fb475d50cb803e432aa1ac055017150ce831901328630b3c16f4f1987e23c62a17c543075e12ba92dd25b006d50b61a3864f23bb4eec8ee905ca8570e6429b94298be6447a9ddc20b2775509e032942681d703ac07780f318f1509e033806b18b149562a08170874b0dec201925507495096900853d0a1a4da602e84aea50b0d1c163832896d3162c5b44d17a6d24a1468b41f38dfe1bdc0f954238a8a12d2a10c6030e794da60c28d16960718d49b44ab796060d1c55b46a588921a92a0fc1a701e21b4aa0ec44f07bd38fe2a184b69a4f191429c87a69a37346c0c1817b1a4d346e68d81851c7d35fe6bf8cfea83700847d44d839a0a360c0be8d92a83335f40be8d8c9aff363c0be8d7e9a2f348c0bd8d16a50b060c71d4e65844e381a70cd28502ba3862628cc5102ba05447074c51a8323142626cc4d02ba3992a0cc1531961313664881531899505e01783baa82b471c11f541388ae492aa08c1a70d69503e1be8523080930b60a98c2ca81b07847e8540b837205caa04d1c71fb9501e3518372a80b170431f5403803a500a9e3c2c7065546ce0df8146986f4f1c8d98c369a2b02440478d14a03309ec80c8dcaa80700cc1dd5401829633e23aac7550d8d4ffe34d857c9f3f06fc7cf53fd927224441058996a7f707841488218a077043c81d8140a7f34f2c10f811b01ae05029dbc117276d4fde22a838b07c14fd6166831b00b60b829f9c00f002a1faa9f8c3e908c54fbe0878144a7db0a6410f53eb837a051a156c0eb055a01fa9f4c43908c94f9e29c81210935476e23d84fb23b54f960968ffea0bf417c34b520fa41e126a9f1c457081545ae19d916aa7c318f431b84eea7bf154c0b686e10f3d181688b86050bd14f7630285eaa7b70cfc1038310a7b30c6c7ff53d7866e1e9a9eac641066e14ec6ee53d3863644329e8c6a106e547c6320853b067647c29e7c05f06014f367f285268d5f19543578fee832306440b846cd80ca1b329e5d005043920b604c809504d220b292fc43b097e497a9e4c44106fa0f2a0f4c23f03d217a2861c1b3218512461bc83e509220e8a9e3c15702a235a29e2c5850bd54f0e3c387629ccb05446ff4e1b81d601fa265d01f042912060828481099532fe70d8e65197d3cbe79785b31e51))))) (q (q (q (ReplayFast.packedGroup 6 0x6b46dd8453017e10dc22e845f08b21b4c67f8d071a021dcca0740bf9b76046c08c85c3006636ec05f8453022e33b410c8cf30232046c01580250176037439280690176139c31f85e50d9d139e2738562817f36ec229811719da023c18681ad043233cc03480330232046c01580250176037439286d30ee602fc37181031a0e42bc680852302de0c9c67a85e50c7e10141be8cff09d2534a857cced00d2179c367c6cf19e91c963928d07088e110c67f8d010bc7534c2f194768e4b02ec2e78cff0876340c39284411a011c9623a85e30c7e139c2b045cf89ca534a05fcdbb08a6045c67681ad043233cc034808f023604641868033017e44246838725087610e467f8d0109ca173c9fb47258066046408d8dbb022e33b40d6808f061a0864679806908a602fc0158025017610dc06e91091a0e1c9468190af01fa33bc67b90bd182944262238cff0b9e4942229c025005602ec06f941b01ba114c6814dbb804a00ac05d8d091b76037ca0d80dd1a061144a434dbb9a12045c67681ad043233cc034808f061a507ca36875b2082442425c948919fe16cc8f18dbb07a633f400a87eb24b201f460a5109a90e51b4019910919fe46cc10c8cf30b6601a408b8ced011e0c340d686d1203e0ba461a82150fd233d40e7949d19e246bc67b546d8232045c2258449088a341c67f8d011fa64fdaa0fc0bb283e19843318146a83f046c08c858b0c7d0866a5182188baf02ec0a38661280908660188218861b0c34139803104320c342eb8d09050e527a7e8c3eb295a30522ebc30d04e600c47e845d18ba2175aa00c15d1a090c36679827d19ea09dc67b828319f60a14684827301760d641aa82d519de0da42f29395061a500467552c38bca18fa861c1b5291e0bfc67d507b8176050a81bc14319d507860f281e10bd540be0d4907a9f8f0b4c95d92c29f4b33cc2e391d09f0b10fc143875a9c3733ec0d88ceb035a33b408b80bb1f091f1622485b307991aa61138e1a85030de421d806b079a05443b08cf919d6135ca6891b3276e33cc17f8ced050a33ec047941e8247506c034925919fa048c1f18d07106a41ea121d4c307d6506c224806b0502024405f876b0da63f1c35b876104861aa42d98cf3239e31f467882e9007a01fca588ceb098e51b486146a981220a04224824300d6506c368901f0da61d841f580bb0d52536c1e88ceb097252c46799471028d090e035941b0da2407c369876107d602ec2d687c529b60f4400a8ceb0972051c1748215295d078e1408236824733bc7d28d0108ae026c05d812319ee03ec84d861119e616cc68441238b5a048c8278cf1044633cc0448fcf018e5332091ccef28ea048ca0685ad19de3e94680843b283601ac0f18cf50bce34242d991d119e5078e04882432089048e8278cf0817753e405d94f71a06539c67f80d907e233f42ae85c529be342205dd4f71a0602ec21c8d01087a341ca738cff024650dc6824123a9ee340c05d843d1a0e06fca7d8cea817753dc681941b205e40dc60a80bb29ee340ca0d81e319e60684062903d05ee33c40918cf6aa03054c68240bba9ee340ca0d94e719fe078c67980d90126023c05d8d0119da0e2c0db81b919d633ec36c84b907b140de6779037011e33b40db94eaa06f078c67994df1a12540413b9036aa03537c68494f71a06506c81781e319e606843648227206d53c63088d08a83703c4677502f8b5a40bc60a94e719fe0364062941b07b540be2d694e719fe53dc68181e319e601a40d080d929e20f6c3cb83831a02024c8d1902ea9e3078c679828329e153a62ae8cfca9cf53dc68181e319e601a40d094e919d606f40db81bf19f633b46838cef0506023c07894e7182a0fac83d54ff807e33f2a7ec3e321e553ee0a98ceea9ef53dca7cd4e7182953c6a788cfaa9ef537ca7ac60f1a1153ce30d8cf6a9e306f4a77d4eb19dd53960778cee83c75394a5181e2a9cb539ca72549fa93e33eaa76c5cd04355396a728d0929be3052a72d4e5018a007c7d48cef182a53ae0a88ceaa9d31be4a73c0c50111539606b8fd0a9c73414a70c15d19dd537e677815119d606f467d81bf290d5376224844b088a33fc68394371a01536e26383d083c7035c0f18218a9b3186c68154d79f523052a69c45d07c1534621d828b01da0faca6b94d3007a5342a6bc06b0d6e1aec3ab83cd0b5a474410d821f19ea00c41858cfb296606840d694d59f0a33b2a69c3eb01da10ec035828b294e4edc676808f296216b42e383cd1a124104a69830b19f60a1c0d6875aa9a708640188144a9630a2c8e7821f296233c2a68ccf119f20c0c80954cf88720dec20154cd803e086aa4cd4871a11522e3488cfaa06f184467b42919a1210fc07985ad04e6036c25c948b19d6019c0d886d919e60a4467a949923891b660d8806705da002c3ad90370e02004410a400b8016003436c548b87aa522aa65c11927251be637c8c14a9930544a63c14119d5531625c84c70291530e0d48ceea983139468354bf85ee33daa5ec5cd231a0f6aa5dc01b01823ea2a5cc3eb07da340c2b48d04a96f069c13c876aa96b05c467654b3812209fc3ad54b1844a52be67c830319e5464e1c391929f4b52b47d25475834206940d18ceb19da135c08b81429f4b03c4035843901260bdc67b940d1f4a1dfc3ad81a9034a068c6838ceb19da) (ReplayFast.packedGroup 6 0x424c820877f03c633d404c909b19e618442328d0923460a1439288d9044a33c20f1ccff088a002c60a8d03004e3404849875f203e078c1408cf304fa30d412187e305330ba4a478cea850308cc013823101760a020f1c233004e340467f8d03046202ec0f18cf3050315ac14c85f083c711140058c1521261d6481a81d104fa1f8c3088d091c36078c14686a682930ba41768148848710ec0058c152836019467c836919f6386c17694b30e0230d2013c2310176026c84d8cf31a0633fc222800b182a184468482850e4a08946788cf904860af47f08369004e00640378cfb040a33ac17685db063621ca121c6111a12340c30c868f001630541428725044a33c41448cf50486341c1f5844523ea33f41bc949123420a046774289851249ca118ccff088a002c60a84372202178c36786110c363424681875d19e615aca3786c90b96176c3e78d0108ae341c1218cf5294208c431f47cf801630541f5941b212641043bf93e908ca33f420683b7094e462a3aec241086e002c60a82850e4a0894678826319ea074491f472580163054a0d94948d9f0af42f146c9a7f6404c13745e3888a1844684800b182a186c68193ab009602ec2f18cf309d333e467784e92991178e0058c15050a33e41b48cef19f6069c3f18d0108ae521a22fc3eb294d1116a6c85e30c22342422f8cf30b6633fc2d687971a0211140498073050a002c60a8065009602eca0d86c905124274161845b04c6341c6788225039e530c3ad8701041e0ba4a648cee8d931844684845f19e616cc67f85ad0f2e17b22f1c45f19e616b430882b91a1216cc67f80bb0bc6116c68394a92915178e03980dd005e0f6a22fc5ad01760a2c91c845f28de4eaa22fd1cf27a631f20f0d0050435048e7d4918d28e5002e0058d09024633fc41d80211f9d048e0058d0905ee33dca06904d1a06506c677872519d60694033843b02a6341492c904f19fa33c41f181e10eb641042f186cf19e6088c09141e1812220d467a82231f49002e17b8cf719de1c94675800b2a0233fc8268d030d9233cca4e845e80174134681843f0bf60bdc67b940d283633bc3928ceb034a33e40f08cf30eba0244049808f19ea34046768fbb0f2e12e42d6800b0db233ec17490588ebb4134681941b087e1c94675806705ee33dca068cef034a4264206875d09e634023aed04d1a0649648d141e18b9a52f48c68c6103c20e3c1ef8e9f04391c96392904d1a051c96677804b01761c940d194d48e4f012c83d4725a97e012c05d872519fe33e404482ef02823f3c06484e305f600843f24725a9560de41f1843b281a506c67c806b19de012c05d8143203a12e467d83cb06ba1d7482086f50eb60734047817929691b3e21d83e321291b2621d82f701123f3c2f18cf7018e007c3af827b04361e8c35cc5ad0c01117e67f827b0876117c679949b0b6633c4876925c88bf117c39190410bc710ec04492591f9e031c67e801f07c60de410d85ad0799117e6778dcb0f9e0d6c67d8cf905fa436a03fccff019233cc03f8cf10bc63424a4b8089182901fe13b806b283610dc064804b0176526c684845908be3404683809306fa3f44a6186d10ed61d6c80f86b720820f2ca6282e900fe40f460a45e384ee1164680845f1a0e3f44049941b086e448460a803d29861b322ebcc7d19de173e67c84e9860653aa081c277009602ec35d870102064684174814089cf539423443e18f2e44441c785e8878f0fb41f98cff1f4233f214cc2990b8e48e2186c38310750be60d491bc84630be467c4219834a33ba025c01d00963f3c60a41ad8b6652740b7d12f27e60f4a08bc07d046102fe67d919919e9012e02594ee80ff02fc03f4103844e1aa405fc005041d021626991a080f3116c22e949880970c340818033022e046408d8ced011e02fc10c804b1a120a3c14d8295053233dc67d8cf519e653941938069283e01e467f85cf1a0e178c680816f088640aa03cc01d017e031c0258d09053233cc1478cf7010a0a5467a807903a20c341088fa9182a01a4a728219022e33b404781ad0d721b2c220843b078e340468186a91f3a53fa0d6c0bf0096342414d8117052a33b467d8cf5064e0a642734085844e535a03cc0bf0096342414c8cf3022e33b414d8cfb052a33d419381d1061a06b437f404b843202fc08b8ced011e046c08c830d010a33dc14584e9009601e47e18cfe80f333cc03484490d96506ca6c404b89d21bfc05f808519ee0a2c6798069022e33b41448cf503a20864047830d28da1b2c1f08cff00960bdc03c8c1487c302fc0428cf7022e0a3467d811901b600cc1f08fd3290d13a608b8ced017e021467b828d19f60a2467a83270516139e67981d1061a06b681a8238810b02146798cf90232046c01883030bae0872042c0bf018e00740d68227293a30540428cfe835b53940d68d0708960864034811719da023c186875b20821b4480f80bb09ce33fc2d9804b0fd2005417483d30972051a273c0bf01b6046c08c80330fc9114e36486cd0b5a00fca7441ad806606b421f84491a0633fc27290d8835b01a4a728219017e045c676808f0236046418680330da21c9c80f81ad19f61f3c67741ad81b60a4c67a81d1009606b467f4219822e52320d6c4e51f860f8205fc0bf19f602ec1ac82ff19f102fe10c8cf300d2045c676808f061a)) (q (ReplayFast.packedGroup 6 0x44fc834407f8222064203cc43d01ce1044291816d0dce1b8c3b986c50802001c051404b8d1a067a013c1b9032d00560789106801b0164180400b880e1cf2001c00319d6002c37c400583b2464a001c00501be002c60a8065009602ec39384b9000603fc6818cef001a1d5c00a94c902ba173c67c8d0519e60bfc26d8cfb19fe069c14183eb18910056002800301fe340c393843b087a530467f400d8ef633bc0058c15280200140018cef01fe340c393800b182a136c26b8cff1a0e0fac3e940038e4e000c67f84db1a0a002ca708c14800733dc0138cf304ee002c60a82270e4e12e400186b70eae40c4006807902d2084400a83ce80f3002c0808004801b000c35b8cf7004e33cc13b87270972002c60a83eb07da340c682816909ae003468340038016305467b802719e61c9c25c80031a0e135ca71400384ee002c60a8227088e530c00280df00163054032816f02d2340c1f58002804f012c05d94a30281000e862800308bd00362238757000a037c0058c1500ca0f4c00794c30ed5001600690270e4e00340028cff001630540138ceb036602146834027817e340c03f800519fe078c67980270016305426d8d0507ea040c3bf84e6801b02fc681807f000a33fc039802703c633cc13b800b182a089ca72804b017606b467a807919fa00fc1f881490d9a1adc049800d20623404107845505d246641404079800a33fc1c181ad19ea026405f8d03000a33fc0398027017601e41ed919901ba0f6467d8295052101e60058c1500ca009ca7281e319e609dc0028cff08aa3404113845b1a0e46f439082b106b606b467a80bb00f2450c67d4079800a01e467f41ad817e340c03f800519fe009c0f18cf304ee002c60a822729ca019405d809103a223f48e2875b0b5a1c5435d814919fa0e0c92883db1a12036c80c823906b60d0c85b8cfa829300fc1f894a6817f183c0028cff029216b4a0e80bf035a530c68341ad89ca409a0a4cd09000a33fc22780bb00e602fc70d919919ea078c679807f004e09dc0058c15044e43b438240bf82923404049800519fe113c03f8073004e078c67982770016305411394e5017606c447e81ad017d06c601381e319e609dca7281491a02024c0058c1500fe001467f844f044e114c2d6941d078e341426d94ee835b01fc01381e319e609dc0058c15044e539402580bb0fd20ba41184149800a33fc3cb85ad029233ec0028cff1f7601fc01394e503c633cc13b84b90db233ac271838b089e1f9402580bb02820bec67c4149800a33fc22780730176466405ecb690f2d01fe0058c1500fe46840028cff00e602eca6e8d09017a341c21e84431a06340481c86090f2d02f6a6e8d09000a33fc26985c5236101fe0028cff009602ec0a184e51a0e10f422594f51a05001602580bb000a02f403f4005809602ec00282e9298e08640a44005800a340c0058c15004e078c6798277044e05a43078d0921da084a0a4c04b017601fe03f90ef029105a62d994f4829305a422084471a0205246834169800a340c01381e319e609dca7281ad29e905260028d0308a2002c60a814907ce52e4a49847682930014681802703c633cc13b800b182a089ca7286a529e901fe0028d0329ea002c60a802703c633cc67580051a0609dc11394e501761a9422481ad07da12e42638d051a0e15a49de40058786009c0f18cf304ee002c60a822729ca02eca4b807f07d610ec684814919ea026414a80dd00de33ac10c880100ca1d6c36690c50e02001409c820e8293078c679800b182a009c113827708760faca4b8d09078601fc02581d1029233ec14d81b1043233ac8828097013633b468081af06fa341c83f81030e261dbc11c8169080906c60f18cf303a2024421d800b182a0fac0138277044e5394032804b01761d6c86287010972083c09c90368293078c67981d1012210ec0058c1507d6009c13b822729ca019402580bb03621d6c86287010972052410741b18876002c60a83eb004e078c6798277044e012c05d81b119d60a3c107870720621adc3548007028612e4889428f83620a62121c2d72325078e0058c15009602ec27440278016305467b802703c633cc2e685d683c753cc6818cf7004e01cc05d824303c610fc21c8d091a020a3c04d80dc83c733dc0f194f0850333ec118c2ed298d078e67b844503c633d413e94f31a06506c0058c1500ca08c40f18cf503a233e467b8445017a386c14683690c220b0c6848241247d090e0f18cf504fa002c60a8cf929e6340ca0d8cf7004e1114032843708b611746838d090462430c0d98cea846302448ff41e3801630540f18cf9044a33c4a798d03283633dc013807300ca02ec84e828911b2116c22a845d06d233f46838d011a1233bc67d83f101260a1484041e3a9e6340ca0d8cf7004e01cc22280bb19f208c484e81e3086e116c22a845d19e2341c6808d09039e024c92e8285203e0a043f5423199f253cc681941b19ee009c03984450016305403280bb19ea024413e87050e02407c121823101ba10dc22d86d11a0e0a06861924519d508c604d82311099090e67a80912836002c60a8065051e0a346848cfb1c363e12118c5bf0b8a17c20f1d4f31a0633dc01380730016305405d909d11b2115467e8d01007e0fc485640278c3608c467f84450016305405d8d0328360fac21d80271a02) (ReplayFast.packedGroup 6 0x3e4a214d73805e46aa6b5c2d527290d2e077834a9a3b053c9b34bdb86664efa48ec91d17b534362f485ef08ba35ca685c05b1ff102161338084884301641c28421077533660dc919891a718d44694237846e3d941f683e907ca334211bc2371a160fcc1f78cd89a173d7c1fa8cce846f08dc7b04d099c123cea683c6330c7612022b9c69f0ae51f8e34e87e29a0b0a5c10f4d0387060eea680d0650b450e262878389200d33fe0908d9299fb1cb417946598cb20f242c0820b0b7133ee32b93ba99f304849074cf7826613d267ac0470bc133ce10b81ea99e318b41794cef8a2612c2676c53502ce4ba2675c1c71661320e29b916898d319046ee4c678b024bfa629c6430b0217cc7de922e989314e409091da9873071c7bf8c35a0ce2cc22bcc69f0a7e15e260ac505285508de11b8f6c97e7485465a41f38446073c127804303e52fbe33084f097b30c5c0a04b8f8352504256ec33d013e14ec7c58260955f190c3228b9495031ed431f4a5f83fe4dba48ec50b0a0614245c7491ba5ea2e4c2808bd891fb024482848e180ba320a367c6cf1a1634323f5c4f1021e4cfa318c84d0c611dce1898315052e0782318c7eb145618c404389a514c219fc2ee8a6b04161dcc53193ef09fa04e46ff8c5d1c0e08a463e8e0e8ee7177c53485dd14d6160451586570fd6269410586310cfe19dc043832114c21dcc42b885511fa007c01880350d8a0ef4470821f03ca035c06d814107b6115c2768a3b28fe11e42a582c720bd23869808a5f0742326c775815d11c123f62ee86310cfe19dc16c885710aa087447e8125025200dc2f89115267d23f63f586310cee0b642ef8a2b134a1774535820b0d5229a41908a4d14c2247c0e388e19cc20e8453385b114bd18c616f89a50c62298c043865d0bba18f431d82cf2796321c8668f1e8c6328ac51d82c70d321fac530811f0ee611ec32c82df0c6e1a0427b85df0bba29a453585810c621e3424a88d98a5e458a439c1b906ad213618e910c90030eec33b83868fd704b448f811f0d32299c2898ffd145629943f18a4d0f9e28ea3f1c3210f211f3e0b38337038e0d040c49137278d1e7e25491628f230b7c3bcc6370d011dce3218a690c82177c536456f8c7a12142438f971d421294172438989064544257805d077600cc1c4838309d613c40df81410ade48d23b7c2cd25b91d767f482f28eaf0b1c3e647558f724bfa393c43b08c91c9602283a30eaa028a382c57f0c4a481c2f546f9859a18fa373c15102a630a230ac6150d1d1b962e393ec865740043fc87350f2a4c6419546e38dc62474199891a8dc70ce419a893e8db30cf419b8a4a8d7701cc9b046a78d4e1aec4ff46cf813a342c6fc824f1c151b3604e824509851b2688a83d88d8b007c01881308d77472c353839913e91ade09481250b191aa602e90e88d4f23848e543d3888e131c1e9465b889a102a221c4432339191e0cd8055033118260498d1c8be304547a245e38aaa15d422784ec8baf4eeca2492fe8b9f0b345fe93208a4f1a648034525857e4d1227dc055224d13a602a80b489cf0b440a24481a22a0f720f1c1e311fe0b9222bd38b0c7d114e54e8aae86c70d047bc8ff706c5114601a823f052a2012222c44508a231b41128e5c88a308a41118c68888b396463382271cad1106018801d040910de19b8d7a8857071c91544018c0e43c21e7c3a103a90ec61d881f4878f4fd49e9436982520b92198c2cd05be455c0fe813d006d0bee0e383610e9614ec34542c3838e48f2158c33b0666252214cc53912d10a466df82911ad6056c629429182aa053c61c428fa70217aa140c0d7043508e66738ce90d22332211bcf6507e2336a002c0710009086670c947c8427120ca1741e3875a0ed4256937683630cf42fb8778834f0cf42fb809f0a7646da0c8c5fb278905b60b686610cb618d42a2812d032105b60b681e3042606c40d342138cc2196c21541a7834e176c5fc41e3834e19842ed8bf2834f191c906816d0426083c0b682130cc2069c0f18735150208640b68347058e05e432385090ce2475435a900d0faa04dc09a844b0aa61ca49ef879f05e60cc481a823183a209f411b42198f0e14c423e85090cfa12541d0811f23022f02109c66102da078c3308b290a1219c40b682130a9a2cb2109c47b0faa1e443238fde841f0d1c16381390a0647520d3c16d0cc2069c0f1cbd917ba140c0d8c6470ce21f543c8932c834f069c0d8927109f61cd40b686330a622cb4942834704664a1c80641b189f619c40b68335165a1f543c886472659069e33081a7066a2ca20d3c66124e214c45f7416f868a4b520b6c66320ba1f5c3d581a715d205b451985f502de18dc31a812d28460b941cb932282df198c0d38ae902da28cc82e87d50f223e043eb866115ba05e43238ad708f613ec3ca878715c64c942a691ef24e2149c951900109020cd419c86e482db198c0d38ae920ba1f5c3ca87870cc22b740d88ad709f605b4567866315ae05bc9728ae282df198c3308add15ae11ec0b792668363198c3308add22321a845599465181a153457141ad8a8a4b320d3c65b008d064628e84b082df2b8c99283ff0a4905b623d83a10a6e124a0b4c125033105260fe812f05c9040e96b8be6817f03e405940bb8c7618cc18840b7887a06d43b5408581ee015c05b903f0a8e))) (q (q (ReplayFast.packedGroup 6 0xafe00c82be856b006415a430180320c026a2c0191a891dbe00c876ea18b00649c550c380324dda85fc019270d35ce00c8d72a17b00648cc42b780320ada7dac0191f6942de00c90f89fc300647f04f9780323e5a7cdc0191f35037600c80dc806f006401b4f7b80323dea857c33b06cf071c1b342fb86760bea856d2ad12a20cf452650ab8742258a84ecfbb0bb1407e9dc87d69fab0ccc19b89509f2717d4a2e4f678a7214dc4b14ec98a7225aa732c2ff27d5165e326847b1af619ac3eb87870eae165c9444e0f91d6189c6bd4e0199064502667c509199d37ee1ff9420833b02c4933819d07fe3d9a6fbd4210bc1376e2c592e6853314c414c4db78c9e40aa667cc83229922a619a83331499229605c921f00ae3a82451cb991faa2eca44fc3850775211e31f85d580321752176c3a90e61030e263902680df006409491cc80db043c0a14029a996050a00cc0c300520c8400c4025993616cc667401980de01b410c80190052144c4544019818600a434e8025003222a4176884690cb0a1480f43a386f20e8a039c53d0a3501c62f9939e80533e4c014807110ca01cc44f85091efa1f5c3c388a9113e00a43a88ddb112a2292176d399026101ce454916d018501c603980291146140c061807100de4a2c014833f0d6a1534452407385da01cc03784830cca13c48ac84f70a96460c03780c300e24a2a176c0c300e201bc44f8db725161424061833f0d6a152c18d82ec9b6f146c061806f00da0c6c10c4dab9bee0b926b4c12d227618f4a114c1d825a44ec31e84b091a73b0467382251de906d609b81b523a9034e06982e4916f192429d902a91130f9c74540d38c7a23d2061c0d3018619fc7c980d3018619fc45b909d067e13dc4448d69247a0cec46948b781a6030c33f85e101a64e0c061867f09ee00a444488b70ce21f843a58dab267630748384dab9112034c061867f005222dc27b86710fc21d2c9c1807100da07fc52f8d69088a0a7c1b39101067612a47098dda9ad3222460ec1c711a722a43a88dda90230b7406a4229888a31440ae8153189a03461118c4e818722a4014888901a2030c01280190452186430d8751102215f40e3853f0a7a495405a813111a610d2114c2290ea24e0c0698029111201c40368811038e111416e88d2845301b4114802911121d4440881c718f508a69c180d31ad237ec0a68229183a0b746db4229a706034c0388229044e3a7416e8daa9bf701c40378e651c1d35a69c18d69044e3b226b4c15502b6034c0378c1d05ba35a260ed38300e230740aa8eab044a3b2a60ec07100de37ec1128e008d9f307469981550d9d422e21d83ca9c2f17d48454e138ea2147a6fbc63d0969234e037806d1a1e22ce625814f186122be096907a845301c4036822904463282419c22904463262187c0b104e10bb6039807100de234c8ac40d390662224038806f00da00a47c980d3072e22bc42a8ddb0676071ca348deb28f60c3c43282ed1c2d22be44f8847023e3e4c01485090ce21f5c3c385b511492156096921328450c3e014807100de0c3c19f923d0d0e0ce442a926b221a07fc45981ed248222ba069c83301a6211c9d7806f00e2234c03682191bee12ac753851a9bef01bc0368e1281a700a4432888901a60344037806d06ae0d145f948339bee222406980d106ae46142ee8345005201c4459917b1065416e82d85b4a13b01c40378323059a50fa84dc2291941425619a83371255424e02f911ca1030cd419b891e852b17a42f78295282941ee2a284b6a0cf3d4c2d98ee29b230d048ee417b82f6060c0be8d9082f7000c0bd8d2aa0cb11543da4b4392a2059c5a15061932615344c6505f82ce4c2282cd2d90ae9414622483d0a07b199427892b50c7a2ff281bc6430c8a2faa81ac53d096d40ce7bd84b4892314dc1d0849097fb3a7c92d439187222ff23fbc34506761fda2b6c56d0eb140c623a861ea05b164c11d85ea9aff35fc65a502b8c824182091d4bd0b9a00d409180c70435409e6ee912922351fce04787f285f310e407882f920592ef65c58bbd073a2f4280fc0e10d493db67b68faea03314ec29b89649b3336640015005837a442c8125003a046065a7ecc09104ea1d6a548c4b90f634b2c5d744bb838e400a1e7c53707421ec41e7442d886212ec21644f989f22f4c2fb8a9089f317d42f98a7687ef13e47ec93c307ed116622c924aa00316049174ffb8d9217620f5c23b0b2607aa3aec75d06c13fe6119832c9c7b0d0487f93509c33386471e93508e670d043994ff7956a17cc5554ff5870626da0c4cffb03113fce00d94169fbf0d0c7d243a588720e923f7c0e70fdd3f4e0e383609fa3047c9004fbd8a12142c4b24fa9987605546b6428d86aa0a3485f4fa586c2419c82e4f8b827a04727c2c23316d124fe49f853515f93db64db92b49ecb4f349e3432b82ce14d41954f6189e61ed42784f5f80be16a48194f45868a3fd279dd0ab1cc30d0c1a3892e8fdf10443f74e5d890645823f7c4390fdd39662df855c9caf0d043fb4e1b8c522f6a70cc341278d382e31d8772986b30d43384e09838e252a141cdb91cd6052c708427f850609fc7624e07868e3fba641c5f31905225629888949bff111ca6d4df9881e533a677c53d19dd377621d94fc9b9709947f94dbf8a864c7a68ac08d1a2936ee24194249b27) (ReplayFast.packedGroup 6 0x14ec500520d8a662fea8a8d15104d5481e0fd8f7aa40b15140968d3f183a12c42438f96a3ff0eb41678b80a3df03e48bc51e38a7614d456651e1a4022e541ea87eaa3bb26442998978a3ab14d45e351cd854a4c328e5c33d0676268a8e2c9b50d2946f61998339148d46de34f851ea24b043c89251b3896600648d5c53d0a3946a603482f8a34f29ec2988a828517474414551a3822604c28c2c48b2309464e1d69192a3433dec25750b786e215dc85b857ca33b27e429d890ca33314dc485511d8b0e4472145c21b051609aa8c9c583076a40628c6c58526e145ee8bd8b76851f4744147518b83824be28c2c665259d45ee0e38996a2b3247c2fb8962a2a345e413651299f2e161c3b7511d8b122e02889c5871ed943e61cc85f711d528e652c8335160123ce08f88f28dc71b8c6eb8337067a28e2843c03500420812841c53b1775420624184f4a07b07a42f64e5d9cba0c522adc0c50ab5251e19d8946a0333dec8764f6780ba0b92246c441091935ce0108d729d930b84981910c9cbb0b3417f908302853806281850b16152e060978b809be7251c2a689489baf0cec3714ba58a622cb25d1c6390ba613d25cacdbb17292e769b484b0972b0eec72e4b91a90a1b145c2c13d20792b762fb8adc9703049c01b4b43854a41ba05bc279016d2c260878314960f3cd493a930c957b254429d8b3c92d30cec6934941891221aa176cf7b05d919be88e911312d110de7b3901917010cae19c8c68836b04d456481b5086e2ebc5d98b1522da25c45cc8ba9066e0b1c321865502ce11f482b87370e721f043cd8581065644c221bc1350ea22eba195cdfb176906d609a8baf026a2ecc34f81b516962c54199864315921d444b89169175106d62f98f89171904d609a8437065606d43378b0f17562e8c19b86a10c8245a42f990fb170d19be410832a836b06d409a8437065625044b583470d424bdc33745978a7a165a44ac50d1cb919be29e820f12ce165e2868576865710dc0da859722b245441958ba3066e059c6f9432ba2b245445ca84f70a122e4419b83470c820cac8b4854b0be615cc5c04597886e04d40da866f0b2e225238bcec91725165e33887d70e6a0cdc942905702ce0b1c3ea87290c9e0d1c1798dd7201a112c8ea81b3174a0cdc320829917223fac2cb82310aa61e9438b4895836a04d421b866f0ce21f5c3c38b09112a2c32337c6710fae193c4b2896d12820d1c80685fb157a19bc4b54abda102247c14c92708cdf37c42378e0112c510de56181b5026a2b148b68ac312622af429c8649152e1a8484384370be63e2455d4135836a45347ea866f026a2d144b581c71f4904d6583914d026a14f434f84f725ee15da09acfd50ce21f5c39a8b9d278e2e945a1853d1f1e071c09a4b079faa45345628a9712622aa45618b0709ee1924320869f0a7a42142bb8abb0a9617cc29d8f90960f071c61a466f836a19bc87c86b109ee3f54583912922f613dc8428b85170217cc80c8c68970b13dc842853918d217cc6f98167170945ee5d28df3a0ae37cc39b512989ee25944b6908512c63d9c5c150858d3e4212583c69f1faa2c4458489410a7231a42f99085160d43e633784f7036a3f548a68ac5152e24c455e8ac30a722b04195854b0ae62aec5c1c5f318d119be0da866f170542162378fb18a7e15f2337cfd5229a19c43eb8735173a415c5a18f8f038e19bc4b24b9d9faa2bd47d88940970745345628a9712622af432486b50a72152c21b85f317062b0a0dac1b5210a2e7435881b5173a43e48948347201a17ec16391d50266375c2a5851f227e151c7be8faf09da13cc2f45129973a2c3a87ccb9d15853fae19a9270973b44cc0da4b838af22aea0dad17b230a462c0da8b45173a2e0a7becba30a9a2e6a5cec4f70a8a3fac3d84b83858e15147be87d70e6a4e945ed41b5a2f6462c8a69185225206d410791a7168106d62a28179173a04d427b812d21f223d209ac69f058e19047be8dd7268647543eb87d90a9606d4225820f026a1cd42bb857917b614345c1807127bd2e7610791a7173944a634f9128a31746145878545229146168bd914d230a1d445a28b9302f21ac4337c2c70c9e3df46eb9343186a47543eb844b0352052c10781350e6a19bc9ef8bdaa30b1d4458751838162151c0cd517b8ea22b0a8b4c1670a6a48125cac509172945662848964a2a3142458450878a122af20cec54703392e968438ba485330a644b285390a6a2e428a6d39d15524e741a38af4a13b427439e51418c86478289bd1150fc944be02f8f7aa25344647ea47938f2614aa893c48310d544867bd84b0a23b14d429d8b84a22714cc4b1510b92d614ec5c35109896a36ac243848503fa07e401b4fd5a8be3f5457a4f338b8e16f475d4d4f9a9e10442078d4a9a9f3ccc20a8d4ea0f712d483d84830a39441e6288e68a2034e2438148a991522bd419c8a3aa1f304b487c50ff80520c627fdc6390c7a3fea87cc63d235140ce36282e480330064819503d803240f25fec01917f9342e00c8d0a9a1b0064686456f803215ba66cc01919b1149600c85248663006419845f1803217c22c6c0190b1921ae00c886a8d6f006435b41e38032078a22bc01908ad173e00c85ce880300642005039803240e2006c019001943c600c91928487006412150ef80324f3a876c0192741)) (q (ReplayFast.packedGroup 6 0x156411b8f46a42f1a8490b4bf58b662e2a3d8cbf50f61484e2859290a3e743149b44bf5a5962fd264ad2130965030e0618c949e6f3b5c0aa8e0283a7074c79b4ee9993a0f9464d4c9fa3e6327c1f98ee8a3e70fd41f78c9a8237046c732c6a1209e02249e980c7018a0b048f9411b823640cc9e986a1252e0c8428d891d278e0dcc73293cd0c06199c2f08585271a3a829e6c11b20664a5c35093c706e63994190851b123a1a3c42192b501aa362c1238fdca78f046c819929706424ebe15e8611219a4ad294bc6a111aa0dd416f8611219a4a5a95acb69278a178294bc63b0bd5465e3019421092e210a79ec86d1d9523be79e88ef1979337676883eb1da91bee66a86fb19b9426e95a8ad09e8f3df47a34ecb8bd617b404d85d49d570c8434e83749d3b418c8cb837299233a7494b8c91044e3aaa74ececb21363a729c6c0d51d7f01748d14ebd99223afc1f58ebc94d728ac5368a6b285a28ea953c2e505a2115a75cd2a7044a0fc475c51db936626ac8ed89a8a6c301741de531b846e06d208dd36126360c8428d891d02361a841b98e6501a93c6678c8f2082374d841908e4126364f6415e851b123a046c00e8457828a035208dc91d0a3603540a2811b006611042ed85a70cce115a9b0d31b275e378a98dc2dd05b64ebc46a8d790bbe146c10c4497883a125a649cc9319413bce21283b69dd750749c690d89947016c0ee863f1a16161c1024c939dd60fc47794c4fa6c239ca60fc5a92635030e64d8c1f1946327c64e8c4f192609140614eed9dda327c1f48c9c9ddb0fb41fa8eeca7734ee46504eef99423bbc1f58ef2a7873c1478183e7194d4c6e98d83bca77f00cc0108130a77717243644f159e2a089c9dcceeb07ce3bba9d7c957059a3eb272ec2cd0cc60c441a682cd0cc639729d2c5c5046d4e862e49395a22a3f04364538d8b9244529c5c3df046d38be1f883e71c5d4e1e02e805f05cd4a462808a149c830c6c8fc4dab810e413c92c8daa9a132fdc2a68c00997734249488e4119752fd62808bf4a1870c6c8fc90c28d571aac65d83e919711aae1f686aaa707021c82782e6a6f7021c827925926ef0b9431e84b2a6d32e0417050f78272285279bd0f71e6d4d9e29c853113254a4694883e3196d411e06d9046a6c30fc47364fad85be0b8402d8faca4db174c18a50f7997a0f9c79e48eba4da07fc87b82e68b3719143e887af073a166c31588eaa67717049194e8f9d1e31ea1fbc3c907ed483615f90bf24692c669068bcc94e314cc29d898e8a07140c5a7492594e214ec299892494e3248429a8a7092932c6429d853312912c6658c85351285254e99d8b510a6a254a9a5cb1d0a7625325aec90f0a6224324aac9550a6a2d729a2c91123c714d450b5191a32216348764a9596a60e845af492fa3c624cc2998936925b24b454a4919923224ba20cc185083116d63d587870b3618ac24c419d8b6a19f408f819ca65b14e4996533b8a7614cc4ac42b7969a19f45a840a9a3ca0adc05480dca6534ca45f14d3f9a7e36ac1da90c2a54b4b5454451238102448c1384b8f971e4a92996c53112b148ae30d84fb04e1424e327866d0faa1ca419982c706820bd40a9922a9a8b351484953258b06239a991d04f010e4dba379c1af0de5351642a9203075a3512990c90523e2272a98fc3ad21894c66199833913414c2619d82c2a607089c7805093a6e604b48498854a5ff18dc93551e18cc2120c28691e09c1f17dc29b83991c1d4be619d8339124524b619d83331259246619d83391231042e8a592d3223a042a292d2250a4a16ac31d8148932b26540e38b74a5ef0f741c684aea227160c8894ba38c662e8a09ac669026938661998e18a0631a7c8184d918c963642972c0f125c9073607881cca3bb480c8ee5205a40648126ebc35b1bad3eae2378faa983b151460e50378c8240da2ebc6570bad0e2632e83888c1301ac30441b18a7606c297ac2cd29090d8e19983628d9b0a7c36641af81de52da00ac1a9002901e60d780788d4b0a1435252e588764fc20e6c1a9039915be8fe856e8a4b477c2924d459a8a499a87bc05d21ed255e9f7937b0289251e4ab894725c94ba69748a51066a2be2974c339066628fa497c92f067a28a254aca95066e24ba973c95b066e2bfa972c95715f54b76528833d12a94b5e96b8af7066e254a7fdc6351ff54b5e19d833312854ab6330863b255a43121d8c63d05b20ec2967c63f070e12949c652cd956e17d4a3f52b5873a2b2a956c3d50bb14a8e95185390a6224da951cad50a6a24d26dfc63d076336fc1678b810762431294ec4af096e48662428b80833b0e5c0ce49299252253419e8a4692530cd419b8928a40f481c4a6833b1601481e199833712b947760968d692846080c903518784ce461a676c47f0a9a33b27a1c66b1e861f5c14f86eb243209c28ead1dd0a764752945c533121d244e489853b13fd262e19b9168917f260c45f898a8c9b19343278adea37b38440aa8cb4a33b071c3fb4a39a37a28e2841d19d2106260a8e5d1cb120e0ce44805289a00a0dc40e084f4a4e700cc244933ea4d718f49a5526785be0b9c09490c4a4b701bc172525580de4314170523d838206f42765177a2ee14e429b8952a45f4a744fe519d8a7214dc4bc4d7985be0b842208d78a0670b3c8195199a33a14e48cc5215922a) (q (ReplayFast.packedGroup 6 0x21a46214cbf997e05340ab8de7044e37a265fccbf1b0e089c6c24cbf986e05441138d66934b269447ac9570bee27aa2f1cd8d07ce363a27ac15702a235bc1f38d7087ab0eac08d82d707620c842f043b18b16239a1d5c3ab21720ec41d583d50d46046c2f182e50c7a18dc31d82d10ae21a3c2d588430aca0c341b9901d09e9178e28686a31fae16ac31c86330b0e15c434788430aca20ec1b9907d09e90f561d883ab0d460c6c08d85db0f8e16ac4108fd705ca18dc935830d1f42187a1d8c3ab0b620eac1d883210bc215c4301884287630c6c08d83b105ca18dc93582d107560c842f083d50d460dcc80e93e127c650822e5ce270b950ec61d583b1280d172e2838a7e87630eac08d83210bc2198483e85e31ec250821d5c5cb0762042c81986a10d1e0c84085851f1c820c6c08d85db0f8e16ac1d58cbf0766109486280370c3e0b9408784ed18820dca3e3c6390c7618cc2c3911305ca44043f543b18d420c6c08d87c705ca18dc19085cb1c820ec428f926b11ea32fe89f8425061a187a3e3c6a111ea01743e38131183b00cc1de48f586421f1c28f831b0b9644fc2f081b50fc64e9430f47e388e6465a3e3d0fb0b970c843e38e410fc6147c0f186a10b95078e0f18d3e8b970c843f1851f1c2a0c843f1851f0f8e0b9418d837305a240741678e9d0c7618dc08d85e1183a01842e5861f0b8a23d22e5c5cb18bb03e486b4c1d85ca0b4480e8e41218618dc95683d511eb310484047e386421f1c17282d10fc61ac49e888efa03a03523f1c11b0f8e0b94168863d09621a341b986370c7a40748c593e08f8f1a8419087e30a3e04bc912811b09060b6472087c68fc70dcc18d87e320663a7419086b11fae41f408d88ef222616aa477cc910d4e38a466981511d091f8e09792250236120c16c8e4106421f1e43582b38bc21a3c25682b284234f4c1ac411b8422046c0438fcf0112020400e80fb0096400c1b9416b9c6a05ac62e46e78e0e0edc7f990cb025a307489784b08ccf32c479083eb1e390c7e68986e71a59084618f86670bbe084408d831f0cce1c1c8b146678a36208428e431f8422046c333831e8e0f15142a383b68ccf1a8419086810bbe18dc98082e1091b04b41db431fa27e084408d85450a8e011c1db42118d421a3c08d85450a82145c108811b048f177c0234211848e046c2a2854112361a841088fff05c218dc34081b5242e3932108c2470422046c350812502520dd446a86111e79091e108811b0a8a0c8416b85e1048e1c1c11b85bf0b92171431f91151be21232123c31b0236151c2a092f1028e084416e854512360352108c7e327a6046c2a2854112361a8410881b51e460dd2108d3d3023615142a0891b254e1f8c2f08e4127a6046c2a281250d6e0b6410881b5046e172488a88ce84230654123811f0bc215142a0891b0a8e14bc30d8b6927f632443538ec323b5046e08d831f064208449bd91ab1b5512de97887c684231a8418f8e410642046c10882dd0cce23bc27b87b10a7a23d425b848500be325687d83ba8ccf07ec2d482030ccd23be18f821105ba1a8418d811b11de1a3c2a184a718b3500c22b48ef8d4223bc3474c5780fa08b2477c31f04220b7408d83210a7a147418d84b30d57121c22b42118d56046c912831f1c8208441da83ad11de00da108c211063e1c1e190831b03691aae108831f1c820c8418d811b036a0ace1ca86aa8423046c18f83210566084408d86a11c2a1c1a477c6a1003e00d48618761895a1a3a383c6a10d1e0c7c08d8211063648940a284ad01a91bde3018dda8b971a843078e9d0bb10ace27b87b10a7a315a108c11b063e084400f803521861a8415984a90d1d0f4e87b89c48567084415983958b1216aa159c211003e046c18f803521860b3c19082b3094644fa159c5e10b1e1a8487d80350c7e172411b865b2841084618f8e410642046c477821109ee45843d84211863e0c8408d8e410d56178447792250d42084412382b322de1472159c4b3095e04bc16c8d8b274208da108c31f0642046c72086ab0bc216b4477831b244a05141ad8c590a3a12cc2578731025e0b645c080b92742170c2c68377046e0e5431f85590c36125c2e580df19224ee472d81cf04221bfc38387010dee1d8439182b307a638c2159cdbd056632c21e9cec31ac20f9c1e98c5c98b345b408d46ab8b5618ec2c386aa92af27ac4d289f7121214ec19e8c688423497410882771e4923be31e84850d572e041724675998a0f8c66346679ef646ca18fd383063d173e1fa83eb1ab90dbe35588ee863f046c18f93d305be0b9c31e86370c761a84347836f095212b43f18ea10bc2180c84e431f82361a84347831f00be12b425393d905c247e431b82d1059e431434090ef075a37da18fc11b10421a843479217063e147464a812f024e0b6c25188d50b9e47e465186750bb6199a33ac5e110da2da22e7c8210a3a325409787b10b9e176c7a38fbb2362451a2e7c71118b112762e785e0863f046c3508821242e17742ef831f12ae235484383dd093a1a0411b8fb91efa32fa24ed0fb0d1e19d424e84a905c218ec7408295282a38be9ee840a8dcb4fec37293c48adf15bc8c7431fa7b20c7c25491728d271a4c5d4436fa866491c1b74cdd99ba325a62bc6a321aa15f21c0cc571c5e0e0262cce5d0bc10e061c08c589e8f) (ReplayFast.packedGroup 6 0xdc42d882b90b8645fc04282e10406046c06e91f9083e04c40198f9b01b2155c20591af24210ae604282bd023603748fc841f05720b6c6f144238bee4aca15ccfad200a0b440a04211857a037405e811b010a47e420f86a306e235e416d917f200a378a05ec11b010a037415e86a306e216c415c82df0422411c31e86370c764a24a0480bd0bdd107e351850d0a7a42da203c50d112a0e0c5ca42c18a1a14f485440dd810a046c160869d0cba401c06e93d9078e0b3436291a31f5a414c99d831481bb0b0406e808511aa046c32e85df0d3a401c6bc863b0c7a17748fc82950f2e101c3da8eaa85830374042811b05824f4c9ec83c70b9e07fc3508d2521f61784332841f084519d687a88688b9f046c16083c727b24f4c06e80850cca0b3433a856b1f5a173c8d146758906049c0ee8ca325a608122b5c2cd1af10b0604286a105820dd228ad0950db2253a217c99d18022ce44c58af085831aec06e808523f20b043cb856b05ce0b8481f85150c3610ba2b5c2c1057a037435d856b258219d402d861b0f2e307c217467585821aec8fc808505be18ec28a85ab0bc10b0615e91f90d421aec2b5808502360f5c7f090050cea0b8416083708ceb021415e91f9023619842b586750236198415e82b905be18f4a0a8b688d77021435086bb06e91f1e2d485e08f6b0af435092891fc11aee042856b02361a8428f8371247a45fa33ac2db1af20b6c7cd8ca30c7e043c2e7c51f222515ae90d80dc883f0b348d18fad24d90376042811b0d42107c32e90070bba037416692f51f5a122c3b94557857a1a847f083db2511107e042811b06e60af406e93d327b20f1c1668665083e147c7d68d792226468a211c2cd0a3e2e4220fc665059a120c91a81dd21910f56330858d0bb10b060e0851f27c1037606e83d4817b1ed41c580bd1f92502206ec3730d42021406e80d9083d03761b9808505820af48fc82b901ba401421180851bc514569c386ba88470dcc04282bd05720b048fc80dd200a0864254913e883f45fc1b843ab993e324a1b9c6a1010a0dd2159c5cf1abd02ce05982b307e60fd478b42b3995e0fbc65540b39e3232c2042c0b3010a151c89f41e985b21aa2042c0b30642011c15980b3010a1c1c8874085856602cc720811b010a150430e837324610216159831b0642046c059836b0a3e1ac40f482dd057202149d6819683d30acc19082b9057a07a4172863d0c6e505430892b483d30b6408d80b306d60c8428f82b31c820c6c15e82b9025204942f0861b0c221adc4358381036a08dc83285cd03d24992159c0b305660c8402342b381660acc383913e856702cc159832102360dac899851e86d7120c84442b386421a8415985e106d6171430f436b86420c6c98d42b385660c846fb42b386420c6c08d844d0f6a1784330840b09e600cc99f410789563f5a03cc10700f102ce05982b327520daa1d2c09f27350dce2ab85551fc10dae059831b0566404c16e82d706d60c8408d85e1057a184489f8441074a43ec2d8851f0d620dcc31c90a309c603521d2c2bd0882184430d85e10cc2404c98e83a522aa0dcc31c83ab21450dce330863f0b7e4cfa159c32101660acc17282cf275d0ace1b980b306d63904190831b02360b6415985152172443c28f85db0c22108c3e3841f0bd11456059811b064239041b5837305b20acc7eb8ea08847176c3e385aa85674c94159437381660c842f082bd06e60b94167851486e702cc19082bd0bc2046c1b5831b05b2108c1b990fb206614568668b6889eb396c11292928847418c2b588e70d890dce059832105b244fc308861b0bc2046c3308e4106360dcc1d2c3a50b1617621d2c5bf29010dce16c866106e60e9431c85d90757152426f8574874b19847e687ea86e70b649128245825e449a080c3831f9102e65078121122d02ce12280b90642046c72083ab05ae080c0fd85150d421a3c18d8c5f05ba456c85c86b10b520dfc0ff859506e613d4421829b188219d408080b3085e1e5c88b910509d90406620840d0202108c6f287e3007e23bc4f983a51de123be6f081571d211f8e6588ca119be339c63d8ce104ee46a233ac237107600cc47744f58d420dcc62f837f085223bc0199111247a05cc21a896b086a4ff49dc4245864202e42d886a121f6147c2f083ab05ae046c1b98245108613d42e28c4109164074276424586421a8405c85b10d1e1f8c2f040c3818619d41f383f11ea1030e7a68cc307d63d2a05cc11b1c820eac16b8245040607ec0ff80b90a2a0c6c06186a306e60b7419085a90b4e405419f86a30c0a25040808e811086037488285fb1f6a48a40dc85750f2e13dc0a689a5197e38e480689709283183c7ee92b490d3162c1c0472587e638e2122c3ab02360b5c19082448bc7141c50745c383f614562c1838089eb170c42144d5984238e41f38d1b0006178c0be8d7c8187030c1eac549227d0e0628a8941006d09162f086612842162c3508605150107de3cb9251228d030e08d848307560b5c1ea85850c7e07fc10180b903f60c6c1d88c5f091e0b7419085a90d4218148aa948109aa1374914840b00660ddc0ba94270d420dcc7ee85eb1a2a183c0a689a5197e29ac06181f7070231ac636824518350e0661b927d1b4a40bc66a8c471856105460c8724829b0e04434814d09ea178a434c6fd0296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244c44a839700ee478490a442f8dc6192482e902b0fae0f1c93885f3134d041e013810705220bee84f85fb1d4235d449f41078dca3a842c288a506a2013c6c383b106460b9492c8c37020e0a4484f8d491e5a32d476682951e520fb443242918dc651fc79d8b950bee22da027c0270522013c9bc835109f214541918c13085e0bea4c6d0cd274d0f1e4d885f713fd0a567a48eac809f009c1488e1505a20b3c31d8637052a0f1c9b7804f07a73eec37b42958dc60a443248e150c6e20841e98d8d0fc62c6481542919c2a009c1688145059e18ec31b863d06463a846c382951bda014c28d82908c47514c58d442f8a6610bc4ce8993127a26344bd8643068e41e2217d277085e190c3f387290c462b846768ae68c470b1c1a3916917e20bd2217c42f15e230046848623068e059c7b2493fa78a451c11f80db24950f4e37b824989e65082027c351286a051409886c50646013c10e824926f23ab47668cb51c2208941e94249843a0c8c1a886e3127e3ab47668d49196a08944d493b50492433477e493fa59a24fa251c68f0946211a70ac027266137c63078236905b02546488d33105937b62d28ebe8d4b278c3524b19a45e4a6c58c8de983de249208ac1311f5a04543b94de78b0a3afc7504c498baa02643da49aba3fa3e5c75049a9935224044d58c49136517462e893809bcb27b448489ef189227da35dc1850d7537863cb92510bd932b648b8a03013e26ca64ec4a1193a088c6564ddb8b16427235dc5b3132d0b0e48686bb058627726dec057230d36ae3d3872b26a11cce19987329b4b48941e1933e920b0ccc19d89049793088c17945339792264c299897a979314ec29a8bc89b2f07bc2ab48eb864623aa6c8c21d18be50c26c7c14905be07e48f94d8d943a2ba45ba8c051b222cca6c3d1fd17a63a825aecb5d0a6a14e45034d85a35a35d411f4d7f82ce38626bec4411e792c669558b192535344e6898961066e2c125f8c13917e1233e46785aa9ae318ec86283b30b5535be4cf853b17a9228e36c88a29acf38bc1e34d6181b205ca6afc49917d934fe31c8591077612d268dcd1b2832000a696c23b0f69345628f86b101a9344e19d8333129d117e16c92ce807b00f422f4cfd875a2e0266fcd991b2d233e1c388ce85db04bc1768b8099ab10042f54cbf8686254a5d1c127025e00dc1c38ba28c4b18942ab45b78b0216da658cb23165e39144a64cab97f614c45f24927838e249a651c1c7133124fe49f8c6885f72ce458f85f305f5293e3a58fd292431a145278920993f17cc3454c939fee4a1458085f315ed31c6a329478949f17cc2fa8a4f147a424c51649218cd61f5c6bd92710be6293c98489208d3b1a744cc4c6d89ee13b448e4a6b8a7a15f2527c5f30bea293a350c6a114d62972635c64328811a9663d8e691d2e398c7468e851b4a0f9c3524a6b8d4229aa444c69d12c11bf65a58ac90fee25c2264c6fd09920fc44444c4f86661e9c34587430e76459258cd2411631311e29b92689887310c0ae815318a9310e63881551bd90bee4a78b0505f62c7a620c4ab183130de3cb90a10bd130ae60f947e927f3cec29a90b5068a0d1c49f48b7916e2e5260fc31f1cb6093c8834afb9d0a3a441f88c7a866b0cd457d42b3856630a2579d0390bd92a067be8af28aab1e5c2aa896d806a2a024b2c965215625b260cd3bf26c12e8e09791a086eb30645d1837498333d2c66183ed1e9d2f8614292ae97a70ed498f4ba387e60f946624943838e250a5cacb95068e0d1457b4b9595320d0c5554b91a1be2e447a683e91e952e461f283ef1ea115ae637856b1cd90cd619a833916092e2606d902895f7292c1998a5c88a31644228811a953b18943fa4a818b220f1a53ec6550d2a33f43fd445388a60d1c54e8afa94df16042cf4a6b867624aa4a0c9410be617d453749559f262e242fb8a688f6b513c13546d98db21ed45f5494194fa17dc5dd48efa6ce2f8429a898691cf4cb44aa4843a6be0d0c1a28a9a8fc717d42f98a728f6b0e641ce8bd28db30e6c1ce8bbe852b3a8418082948d774be496e46a3a37a3cb2350c33d0672258234ec1c716f1173e34d86808b873d5c66483eb1ea515ae1f38e6e86e3431422883708aaf190c868455587b649443cb80db2079107e6278c6e878f49342f4437599920f9c7a943718c76046c86242b9994a2ff208dc4090bdd02f68278085810e0b92013ce65017a091c042802711aa4f4c1e382b90d4202f401393d9024a046c33282cd078e4f4c042837123b21c44651837389a20c521b8c11b004e199435080bd27b2049416683c727a6021410287111946178418a84e3257618441ba42b9805a0812013c08511aa009a15ad26703f207f492a4027817a091c1b982b923f2421c05e8085004e0b8403781df025221b478f40278572021405e91f905b6421c8628057004e1a8415a40278d423f840138370869b0cd48678e7e858335fc70842bd97c60e645e542b9a3f202f4042811b05be499c31e86370c760b3c86682b9071617ba15cc6a10f6a0ad6823837081bb0e6c1ce8bb8817b03743518085017a0dd2108c50d112a0e1c5ca40bd817a0374351808502360dc41a682c10cca0b341e393d927a64bd48d18fad00560c548e78583174615ac2aa82b4817b0374351808506ea03743518211017a080c08d808523f2) (ReplayFast.packedGroup 6 0x9c4a386e3025e48943448c49056237cc96288b71eed24be28180270fc6208497349218fc6009c0c08503059a0b940979225246a312437147e38a06009c6678c328a132d342828b3c89330e8424c4503804e140c497850918d24a7c3118fdf038e25da284c92f124214240c082cd0a06009c3f18149244a312491a8b53163630e45e0492f90421422490c50312ed14262818509124231a429a8539176d2486284850312e630bc63445098a06060401389210a122d344858b168a1319242fa8685059a24bc49982e5023e192428481c71e8524ce4858a3c925f39145a84921859a25cc17288f312e9242e0e38fde8a07140c5388b828a0720845c1852f229245f215ec58b21d90606013818125ae060401382bd06760ccc2818c331042252a15ec02703020af4496864f0cda1f54394890b066e0b1c73091fb285a257c60682f30bf6162c103873d12b213cc2a690a3128d242e01381810a0630cc4108afe8a0730547ea42bd920e0cdc4e34181925e254c15e85030c9e19b43eb87e10e6a1d2c1a289bb06c2060482b89488a07009c499905d0fc22e5452742bd92a624bc485802720ba31a43eb87e10e6a1d2c281834506c241743f0874b0fae1cd40fb82bd22ca250a281c93312422e5454c835f053e09ac11985031599254e0138953004e24bc555890b03ee417463487d70e6a2bdc64991fb285a08cc2fd943d16ad24be5c1853b136224bc327866d0fae1f8439a874b137714bc027868f22ca1a7c4a5404f8cd2013a4d8c02712a62e0a4d4c2331eb9242e4d489b11376193c01389db0cda1f843a587d70e6a242c634916b0302415c4e549b1935226ec327802713b619b40fb83c70fc21d2c3eb873522ca272a4d4cb830a764a2a4d3c39b172d16d608f85b493270b3497f492980664612169c58f05a514960ff85248237164408d49258cc63cca0c4c33703111e4e29a879289231914248491381e240ba481c64919611896312902a90cb0f0c276442f84f6426215ec68710ca10ba06ec0dd05790f1e48983c691eb44ac6c9905891d704f43b948b78bf64f023b3c3c91ab9199e8fe8ea1231a0eca2b7c5850bde11649e2450382ce22d2250c0db2011126e2508c9d1919105e31c8e0a87670ed41d6920c82571514095819e85a70b4c679432da46a147217dcb2d0cfa2c82161c0fb04e10ae60b3832c8567114c8a683c91549095e29d841683ef19a402381078cd207dc166810723be18ec2d58bd3004e23aa0fbc1f70216041c1728027023e176c33485851d4216c46fa8397211e4cc4819937f010e0a2c15c8671041a15643eb878709364d94128cec11dea3a54673822513c507de08382e51d423f5c750805d23be042c6968cfc820f041c3348046820f176c75081f7020e0b34334858504a224749bf8e9f0d3e11441598e8125b636146b342518cd2496412881f7020e4f4c9b785851bce1b14332828f131a146c64842519d42161461b839705f60ecc12b810727a61b8c324858503ee3f3c159825116ba35ea159c4f7210a4dfa128c68527a619a433887d70f0e0944753847909262774a4182c284a3146c6f282511351095e20d860f228d094675e825104ae199c15993b120ed0bee08393d30dc607dc8cc8c69124a0bea0fbcea1020e07dc166856e83ef041c1668585246a0eb40fb93d30dc6042c82e87e10e9623d43b38e250a0631a47008b430a162af2281c5f70a060a9483789928ecf41743f0874b0dc61d9c9598953134e22da3b3d05d0fc21d2c3ee87670cd249641cb890313620d0c837909f053e17ec9e2892923a21a7c28e8c90920728b42fb8a5314b6240c5264a2d96ae2d3c4818b3c9363264c5208a49120628ea4c9c5f7128641c247ac107059a161491a810b0cd2264c712921311e9264e08382cd0b0a042c4d892cf095649649e989930d3e183430c8617221a278c74883051d1a398c63d8e69292e3a5a4d8c10727a619a49b749938dc6264c49292b31362276c29d890693630d0c99049a7997e25224c9d09f0bf624a68a384510c3e4eac9254925a14e17dc4e5834313b5240e1e48dde88a3183c7ce9146820f009c334804f1d420e5c2c286e3021641743eb87d50fc21cd43c38f810e96041c2288903124a14145548a97168628aa492d05d0fc21d2c48187d70f0e19f45588a3116862a7a481caad145e2d0c54d44518cd247f4027810b0dc61614750839720ba1f5c39a87870faa3e0408384511ae2240c4928505229a427c2fd85eb04664a147498b0c924b1b8c2c2890320ba1f843a587d70f0e1cd433e8925213e17ec2f58233250a290c96a8afc924b19f41a3834515f9240e82e87e10e961f5c39a8843213e17ec2f58233250a2be48e68a3e820f19244da91c50bf617ac1198925250a0cb40838902924b27344e489cf0523141433e410782ce26fa027c04f020e0a42490c5f30bea28b2489c5f30bea269a148c027052121962f985f5147a28b4942942d04662da453a442f8c9224a48ea902b0a2a082451a85f715a108261a38208852310bc432829123a922de96a892485230a441a883231bd23ab2432c8650dc631a2432d2cd0c921b8c490905d0fc21d2c28a8865041341743ea87290fae1cd484f8c0d08961924a1682c7250a0bcc119820916d248fc2fb8bd090cb3fdc96a8a348a2b2c742fb8a46885f10bc3429199245e)) (q (ReplayFast.packedGroup 6 0x26c43378437123615647be8e951d82278c0f78994886f40cc10e8aaf010e009c2d88437286a25542228909137246744ec4445804e111430d90252756158c2ba466f8c62021c34c80271e1250d44aa866f142a15647be87f7134e4fec63e86ce8fef27d448489b913b2278c32187f6934f021c222861b204a0a348a68c431eb1111622289a7183d285629e90d514d509a69fd8c7d04d1284e043808101120b94062935293ff1a6c7c449df803a307245fc8bf13c9272e321864514150b0e04082c30111271e06390fc87930d441e449bb846e19dc24043c986ea3cec552884308a60f2409085071bb126c601385df06450346222807d02a631340688c50934f05740a98c4d18a2093c60b4979a2be07fc47f497787d232ba459c0d516b6343c4be81c7116525ce4b581c71689173e32f85ce92bf353461283e71a952576032806b1971254e22584491e7d130e9da84c3064e391a4a4ced1088e3b624a3c06904f920467ff805b03f620443b74943a28641d41364933a6ae24ca3b3c9f7144a285465692130ecd24e64b8892f14d924ce4fb8a03141e28544d9847b21f124be1528adc92434eac30d938a921707fc88648b79c6e417c59c4281859a197c1408fff024e22dc88648fd8c66105a13ec1d104fa23f20bdcd1b18420f8c0bd8e4302f6347c6c043f793ce27741fb89de91d7346c21a83e518411bee37d8ce2902318e42c38665217e23ac01b46fb8df60fac1f88f628c47077431145038cca204216ac2d50a05226e32f889a8bcb17942f3926e88ab1154686490383b20a3a061c691018510ce0ec843291e701f45cc4245824e09122fcc6630bf1226e34d8cb285030b3444d8fff050207e488648c7941214c450b48c58ca2194c50948bf93ba0e744ec489b859a227c44d82e3088222de977901123860c4c06b8142913f0b348868fff0252049438892ee91371b14140c2812466220658492ee85030c4c188828100d921fe0018d99049e36ba184c4d10611204616a92828fc743741dd84b2817f015c05f47b58b223db2326c595177a0e844d34623a38e1ed2309c643204117e691b810f25dd14569688b5e87a70f4ca104509a88a0e8a281c48b1f1504ae056812a87230e4439e4433a702473c30f442b87225082198c665059a0b7c0fc8fff277e3eb41988409a0220c5205dcc850b8202ea18bd1c3062d0ea61ce839b1699006669f868f0c1a40b42f4889f0031046e2a1811b07521024132843286ff08241bf8547004e19a42158f950c3a184c6118805056910ae104837f004e19a4904840901360ad21bfc37f0412151c86a437f804e19a410485470b2a0c8c7ca91e906fe02bc3068d7c856b0c8c15a40af8a8e02bc715437fa6620b9c094837085730dfc71f42b790220862148c5f51b2d08260e485b1052216b42c58b690466009c10482b725cd082682e87e10e961f547c087d70e6a1924013820926d60ae41a28d9f261a3de41b081a9089603bc13d86010f86220443f86d2857341743eb873518e22b8c49c82b9154108260138ab304122bfa15bc33b0666252a148c5950cd21782104d05d0fae1cd48fd8d3d250907260138595039206040f682090c922e5482e87d70faa1cd47c082911f1a18b4382823325ae0ca4311862485231a1c2ca8209004e2e540e48977159e10ac5a942118a5e44fa104c1c9004e0824334832306a24b9c63883331c1239aa104c18103da17cc53886248393060401381c90d3e1a3c297820925ae31a2104c82120ba1f5c3c38b9504121f843a587d51f021f5c3c3868710421a7c33483b704222c1c2f085712842196c1c5835121820dd40da4211967a14245a6839d056d08265668abb1596426c14841c9804e1a7c34788210a5e17cc0c081ed0c4a192433687d70f56168c1d08c32830307dc0c0804f1796009c0fb8181009e2d544bc905d0fc21d2c0e481c716624d2a0e4c04f03ee06040e4802716aa25e419d8c6904122eec108864c8413013c0fb81810c9225e47228bc68393009c0fb8181009e2d544ff8979118e231456891d5067631a41a2833b20ba3e9484f8c0d0fc2070c0e4844b0e964c3496a82a30bf21b4a027c04f004e07dc0c09206809f07dc0c091d518d208242fb804f0a06009c0c081f70d0a2dd416686870c9214541729327132a047c61a8f431299140e02782090302009c0fb85030c9b0b34172811f030241743eb87870d0a07dc32688211205193641088be8a0720842814515830207dc544404f84121454013818103ee013c55b864d0cda30343eb87e10e6a1d2c3f191651656153459747e395be15345724515804e07dc0c08ff712ba1a1c3f18b00841308240c081f711361454410929a913707dc0c090830a2b009c0fb8181116d082644d8181004e07dc479848304120b347538211132a14540a492251891145634381f71f4a0d0c28a4211859a19941084209830223cc0fb88210d0e24845998209143923ce44d818103ee23cc481c6871216240a479c6690302009c0fb898326de23cc4c84921830207dc57448b7a40e31a244dc02703ee060445b8b7503ee2794241889b240236ec09385d51d4e2ad48f08b7b285a2c0245bc02703ee060428147e393ca08249ea45038c922d844ae8e4516dd0606013850325ae140c0c082cd05ca1f8c4978921004e251c7bf87d70faa1e547c083330676) (ReplayFast.packedGroup 6 0x3f2c276417f9d6a05646cd417b9b36052c6fe40f181e20c7427a817a81e3021c16e85dd063a278c11493ef021e1c0c32e910303424fe425183c922c6177c2978995045236744f186110c3603c403e897281e3333464c8c63198e112c03493fd050a023c0788913038e05fc84c8c5316ed0f2627e815d079232641118ca882f705ec2b0c15902ba30ea27ecf131dc6089c66444f581123f3c04380c5003a050424ec49d0296054c6e3449d9ada0564711448d89b60512240c3392519115e18e914e8863025404d84308033006421584570b16198c37c44578cc6162c652860309060f4c2c5902d0256406200cc0270b2a19a41bf858b194a0c8c09685451a8a4dcc0fe8018847f179449f40af98062b9c1058a1a809708fc023886d00ae08fc057804710da016c2f090870b165084013840b2756012c30240af8a8e115c43690d5015d115e11f804685130f6c2e487e509be1b2211fc48108ae009c34c81db051208fc303861e8903115c8cf869903b608fc06d8f9508ed115e06391ac888b18b44d4870487ef191492442138906084c2a18b9d1ba62ebc47c8a21010e01f40138fed024e2de46518c6f093a0c8a121cff32806432c12143c982a605640ae8dfd1b3640ec644434f8e962cc44e442ef8872103c3ed42d787c61c9a128cad1068a2d5206ac0d51a1e094468e8159189509466878c2d186108a66218dc8828f08a464840d389ea31ea068ccc507d2331a054c0270646177401383230cfe034401380d3244e0b7490180cb019a006c7e7802d043a033c04c80a91ed620b4222891a81a703440658027019a0d3c015814500363f3c04a80970646034c33f80d51886343c71c880710160d0440740d3804e0c8c33f80d1004e0c8c00d8fcf01a6032c12885df028d094634c853d0aee425c2be4147804e0c8c068801b1f9e034c78480cf018211dc17788aa81a700ac0a2801b026219fc45940d1804e0c8c34c80d32232009c191867f01a2009c19180d3260226c41db82dd05ae413c12889bb104a4bc448d814701a9094601389b106a24534068832301a64c041db82d7209e317c33b8481104a246c4f98f4f19923b8c7a982271e2636f430d86111aae3d5c7ad841517e905d67428e8d07ce31ea069c027064619fc06882dd05ae413c01383231362034c0ba8f092806432c33b90f082eb277c35240d381a20b7416b904f004e0c8c0698f090966495c81a848707ba05d412889bb23de23ac1a88f3b06e909468a683510ac1034e06882dd05ae413c013832301a6246c12889bb283a0f22128d14d06a239f40bdccc902ae371a069c0d105ba413c01389b10b620fdc8a6835102f636740a380c522f2034c68c897c82f745341a8825081a73d3c47d896481a30344013832301a6021c92c866e81a7009c191867f01a226c422b937701a6316435590dc81a7034422b937701a6009c4d8848d21ba121c0bd448da80605ee0a2817a88af03440138323024e04bc16c869909190bbe16c812f13763c24400417b86a2158c280845281a3034c0138323136203449808a13076e05ec48d851705de5074978814721aa186c06a8147032a09c41a88c2b06e90bbe013832313760b4416c845682f71114068c0d3004e034427e808901fa0bbc04092591f9e00740628171018e0d3c191867f02f63cec5c844fd81a213f428b802705ca0b44352c145116513f601383230cfe034406989b1004e16c41db83f787920f1e8c4941d0ae9034606989b1004e0c8c16c808718324efc36283dd043a13f4068891b0a2e26ec6f8892121aa362c64886a481a3009c191867f004e0c8c06989b1183213f42d886c5043a4efc04393ef05b226ec33b892108c243542978fb30c7e15fc38b80d123961a9c1e383f7068a45044e0471781a2472c35383c7139623147c891411432153450840d181a2324227ec08705b21c5c28b89bb09fa10de21484368e2f0b644ff867f09fb48ac4dd44378c3609c2069c43701a60b94161802705a205141a8914d064619fc128c56326c5034e069802706461a6421b868f13624fbc043825126021c1c3a881951236145c2ac8f7d04d2234c27e425181a640cc10e808727de009c19189b10cfe1c5c48d85591efa094238bd033043a3064043802713fe13f48a68351188613d466444a39d6e332c1128ee481a7009c19186990d1e128c92c84ad094e45341a880d28947009c19184a30cdf19fc9bb44a3804e0c8c34c812f05b24894246c677094510de4d88027064610dc24693010cfe1b9a246c48d086e26c401383230cde277c0a2867f004e4964459466f891a10dc0138351229a4964191867f01a5158e7d4815b029e3152069c0d30ac31564540448d886e26c401383230ac24c042464561886e0b644d880270646310460c84ad1e12432c33b8ba2886f009c191867f1362009c19184372602284c6b4856305ca0b44630814509fa209448d85608ac710dc6b48a13004e0c8c98089b127de18c427e85631236158401393fb18fa34148a68efe8ac3009c6489025275615847be88d289fb27b44dc89ef0d4e04e427e8e288ac710dc222c027104a0c8a21bc027136210dc9bb8aaf06a2453485682e505a231840a2844512361c5c4f98e231d6a3b8c7a78e7d267a088c4ca85991f31111617282d1028a1114044904d20b1111601388b2886f009c191863127de))) (q (q (ReplayFast.packedGroup 6 0xe9602f803b0b5209348438241014a36cc2068da109561d9a155c08d192e01943b587210d961b047638c8705563a62130ce5f03523b642b4855a8143397c05081a9034a3b6426b8e028143092c768844901fe3b1c13d85fb01fa325c03280f91a6e023472f80df018a0304365876b0d821c84050815728d206441558da109a2137409e8e9903ba0b6c87840a181fa325c07c8d370076397c07f80df0182321c2d4805f049a00cc84383d5048217840508db31b4211cc28781791fad09361dd88e1081a0d4c6d0424b81fa212c12584db28d1092e07e8c971cbe08460ae8ed6841b325c76a8cdd07e2157476741919cbe325ca3481570e063682081c211041a145408188c70bba177c0c88cab26522d0c3d68c7e8207231c081905d0fc21d2c1088515041a2d0c0c8420d804e2f1446c8103234e083434485150322075e82e83430fae1f8439a874b23060d7c14f81651ff2488a0c8cba51641041e7cb810683071514096910882e72cec51281830322267c0b98a9303de075a0c8c24d04c21d047c087430e3205e41258d6f17aa060c512802716fe0d0c19981ef054a17dc04f8c0b27ae0974310823303221a52130ca25004e2dfc5a1824c8497092c126c1731525092e0c181ed144a009c5bf8333168607bc3a18c0b0e6a042c5f68d270496170c45a4183944a009c5bf8343066618a44cf817315262d0c15287430e821c6439a8f81088a302413085f51816060c12c8233278a17ec601927902ce386a0c1c1731526009c5bf8629133e28941528b430e861d047c0873506861c642228c0904c217d4605868506660e945ea8787013a09347d588b506520e5c1d781830c5e357a130c02716fe0ccc38c83a517aa1eac4b4826117da02747d58397075e168460546298c5205ce0b98c088c5328940138b7f06862a4c5a187430e821eac39a8f81088a011c60585f50b39075e0238c0a82e705cc013937c82e71d4459d802702e61f6c34f824116fe267c7c490d31806075c0b3829f22a208cc45a8735232905ce34f817322de2fb20b9cbb50fee267c31485b11806200460581ff0c22183c37f936d018a01340b98ea1167642840b38e511ca60fac63148018fee267c29c848f0c86009c5bf87f7133e0cec31485fb0b622f5446f85f3153a45023fbc541217618a634f86290c3e40c423786ff8bc2011c9b684e9225625e2314c6ff1676009c5bf829f180609040ebd06f0e823e043a187950e6a0d0c1998167116a2f6c317862903ae49e47c3923e8fb7009c5bf833b0dff1d444cf431b863623522e1c1671805034601382cd06a24de42e186ff01a11d9e2d483b686f70dec20984432622028a393c0d90ea211da08ec6390c760472391c87f19bd1c5e38b872318f20fa463d472387d60fb474847179d1631d41fa8e8c8dff0fd41f68f508df33bb477743d1a1e60f4479c85b31d9d1aae64887668cdf009c1a845c98caa0bcc9ac8fee86cb05540ae82f11fd20d92251c1ff03ed127624e84a3004e17241a884f50cde0a022e4c5c9094613d433782810bc117263378027168227bc2518b9f157e082c1a28d911d9913d63378027168227bc2518b9f09ea242c6c88abf04160d141a88ecc89eb298c27a8027168227bc2518b9f25aa1d142ef87d90b9113d601384f48cdf009c5a084a325c627bc054831d174219b43f0874b0cde07dc0ff8a63054a42bc02389668cdf128c054831d0bc1179618e80a88b9347045d0457d868e33ea27acb4106862c2a251c5dd093b2e8482e87e10e962c2c0138b411662071c5cd875112cd111e75e8c8f07ea0fa464642ad9f463be2127cb4b03e70d0c58a41cfa2b231a20bfcf271d9a3ca465a8f01007e09dc1f38227055905ee6b0840a829707fc8d6412393d20d0c4eb40038102179425182e90cde03bc92c904d010e413c0bf80891f9e031400e80030296048c6988d551aa23444181907f24c234e46ac8d5300d209dc11181cf0352111c1f188352035048e00180810bca128c3378087209e05fc7e78021003a022406480c5209a496407782e9030a048c0bd8303028612e40f98eb31d5e1aac75841f3849e20dc3618701039e3b8476f90271db9073e13b8223119505ee2f2866f010e413c04084a302fe022406280c91f9e007401080030296048c826925901de17240bd8e1f1c4220dc20a82d68247048c93083db09ea05ec2d681ce800702042f284a30cde021c827817f1f9e008400e808901920314826925901de0a7c0018d9b1b823714127841522360b5c6e1812307b616b42be926109e905fe174849d02fe0c0c0f982770446232c37f87010d821c8c1558d5702b2000a155c0ef049e42cc0e382aa8d5710546da82d7a0d60b5a352c3871a1519be17b866f1e2605640438db08cdf4964826808105ee021c0448fcf1e2235047868db1018a007420a814b06a63834361814324c2410425c8ddd1e1d128e2f284a30c0f009c19145e581023524337904d24b23cac7938087050602247e7904f018a03ec00e93b50bc9128e25186070cdf3cb40ac80871b71181e04384a324b23c9c04480fd1e56020482780fb276a03146a482830bca00747e745e58286498425c90271e51172670e814b1b8115f60018db1039e366a0f9cee302b2368a0e7c1cf03e6088ca2344a38cfe128a2b1d04f142513d66d1814b1c09128e18e84f48793) (ReplayFast.packedGroup 6 0x8d41e5824119ba3f1490e4001818a001c0008d3701ea00261668190800300f476c8e5f01423b5421e80e501be023400484630efa1dec3c086c10dea01240e680a30002010c01d80151d32325c0288ec70542029a024c0491b42397c06283a48093028476a803d1db2397c21e80e501be01040c280491d9e012c98980a28097028476a80c9081a10449258ed2809310549898db4807b4b640248e5f007a3b4426984e507a23b5a01ec03d1d9e03d469b804501423b5420a84b91bba1d64360804a809300f476780a11daa325c07b8ed128d2135c76b849f009234da07bc4d309ca3cda01ece5f007a496464b404981ea325c72f803d81ee0842003c0071cbd002600480a11daa10340bb4007800e325c01e8210800f031407a8d371cbe001c0bc818502fa0aac6d0400781ea34dc0508ed5000e3b3c20a80e501be36d4363878308d5001e0038ed1001203241c18288800f03d469b803d1dae00240508ed500923b3c12680a11daa10ec72f80f51a6e00f476b80e5018a4b943bf877d20821b041a98da10096001c1e584b9097e092a025c0f51a6e083472f40499cbe03d469b80e501423b5406f8415008a4b943bf877d20821d4c360925f074601240518e03091e36840bc88da807b002401e8ed101f634dc0258ecf01423b5421d841501ca037c96c84b908c63e9c6ee404ba4b203ec01e8ed10012012c72f417788223b4c20a94131d9d012e69b8c9701423b5421d80e501be012c3bf81771d9e118c126c40d0822504c769420d81be03141a9836d014505de21d841508c903ee00480f5015503de26b81511c0502ae72f8261192d00f600480c909a64eec8c4400f89b2133c89b40099db20024768800f1a6e397c046806b01423b540728913007a028476a843d01ca02ac64b80fb1d8e09d4762824d0efe1df4820876d0bce3b4c1be84112792110c2638e4902ee380a055c0a11daa10f407280df0192012c3bf8463081a104420a8ed324963b3a025c07501ca028476a80c5018241040ae946902ae064476b8da1021e01b425c866509a2422c1bb8d0b221900f676d803d1d8e03ec64b8e5f00d603940508ed500961f4c3bf85ff01ca031482090511bfe12e47018157075d012e72f808d01423b540728912807b023403580a11daa039413d89131cbd003e0048ed11db2003c7698e5f01ee3b1c07a8c9700d6028476a8ed9087a039406f804b1d9e00f420680ab08c60be43be82790eda3b34940840280970bbc3be876d1bf100f676980931cbe03dc763806b01423b54072803d1d8a09d4489403d81ee03d40508ed5041a00f4132804b243d00f664b8c87007a3a62106c6bd0f060832007c0a11daa10f407280df001e11a2106c0e501423b5421e820c801f397c07a806b01423b5421e80e501be1dfc3bd904106b200543f9800f28d239241e584b9276d0d6607b840e80133b6400483591da60f5464b80fb081f3b1c13d82751db6179c76243d59cbe0f540ab8da087ab397c03a80c5081d0d660508ed5087a03141ac877d0eda1b041ea8ec701ee03ec69b8e5f192e10441a98da1081f0574a348ed709b601b21eac27b07a9100ea058e4887ab3b6c0508ed5061a37e4767435981ca028476a80df08c6104469b80f7294a3b1a004c0a11daa3b6421e80091a6e03d41268c9700ca397c0508ed5087a037c3bd87f302ba51a47248da71dad093607280a11daa083606f84688013028476a8ed9087a039406f808d0012380c03381b30419002672f808d01423b5476c843d049a12e41ac874d002a00247dd8ed30822100a1acc0e501423b5406f877b08c610447dd8ed2849b3b640d4808d01423b5421e80e501be0934106c76b0ef60834231424d81ca028445088a709b615d2072c0a11daa03240728ed707ea0fbc1f48c971d9e3b4407d80f507060c347638d371cbe0f6476d827b07aa3b641ac81a90fca093427180671c050f560508ed501ca3b5c1f48ed107de3b3c72f90e107a3054c701436d874a36821acc0a11daa039476b83ef1d9e0fd464b805307d23b441c180c1217e03ec2ba835906da31c4766424d81423b5421e808d01be4264106c40d082213cc76940e587a2028476a80c9049a0c342e28ecf041a1e5c07d80f51da6353c7638d3701ca1afc3a68df8849b0f440648edb07aa3b642078ecf225a136c701806703660934a344359818a031c06090bf06b109360508ed5087e037c07d80f51d8e34dc72f827b011a1ab4126440f81423b5421f80df07e2325c07d80f51d8e34dc20a846701c90f560508ed5087e0f4406f80c9018a34a4a1b84d31d9e3b4c1ec83f10126103c0198c9701f603d49308e5f1d8e34dc70180e504f6019c0d286ac87a3028476a8cdd1da20f8c92c8ece849b014c072840d08223b4c1c2824d077212ac6d040e581ca413c74c424d849a20dc2d48e98874b05e40be82ab91923922125c06d1c050286050860f1db5028607e8c971cbe092c76b80a11db20986a34815709ae44946d040a184963b5c05080ff1d8e17ec07e8c9700ca03e469b8e5f018a112c0d48dcd2082098490e80fd01920314a3484db21d5098664b8e5f28d2055c6d0806d0972136c1e88ed0849703f472f815d192d028607e8c971cbe08441258ed1089203fc763827b01fa325c03280f91a6e023472f80df0142098436586c1074a0aaa1d7c06d1b41)) (q (ReplayFast.packedGroup 6 0x474c59e411d8a7617dc3e54107a58a299207dcb8d14da25c45a5809f054a303c49c40f7804e07dc4fb8b8d14da25c45a5809f054a07cc6a040f580e6177c00685db01ea11d437f40f583fe1a7c006861f0bf61d4405c84f50bbe07dc4b88b15171a14ec34940738bbe02e407a8073229103d634f868f001a1a7c2ed80b90b0a18141ef853d01ea4f148a3861f2746159c07b82930b0a052c2d540f78d3e4e8c2ef891d014d03d629e8541001a1a7c2ed80b90b0a18141ef8df108b223d41dc936d12d900369d980b923fa1a7c3a885df0bb61844a2680271f7603d400f801d0042041c4d58173001a01744c6868f02f6457c8fa924b059a411c9bc8f551a32418207ac611278a4ecc2c2869f235e16ac1c2916f077103469d58604817302e40ff85db0b0a240c8fe876f0ea246fc0fd82030bbe009c2aa85a9131a03d41a88fcf064600040e980d1229a03a207ac351237e3f3c86d800101a203a48a68aa5197601f430780a081d34c0c65a40d186a226d40bf8cb51e4e3ca46a48f0107ce09544ab40b98ea2177c2c281f70b56009c074835126f21b94068850d24b20c8c7eb8295017236e2068c0e90b0a16ac22880d081d3161401385ab0bbe0b343329235259e15bc6ba8a5f047d03462c285db0b5630dc01385df03ee05cc3a8882101ea15bc6ba823f2246034407440f5804e177c99840e997522d2c58a8971159235fc4fb40e58cc219742f040df8416000205ac47d033902ae3e285b309961d7a053c375047234ec1f38f710d223dca051cc9524c501fe88681fd03f2242c16685dd050201fc611833117fa164492a407fa21a07f41318611239e140c76540498092010c166831d05be07b403f40a1a6aa3302021cad701420abc0218049064201466c88000808b413c1614043809217745f280a317c6014453d804503da010a051c5df009101fe03f80a18bba012203fc07f0d32012203fc07f004e010c5af8a0900922e4c827807d01420c7400040a1809240445908343063a32d203fc0430092081c18e80490cbe1a048278be514122e4c28b807d0bbe01fc9aa8cc10c1e32ec02f82cd21d101fe26d84cf082e3a9a021cad718be0abc0288a7b03fe07f45048be3000201245c98fcf00fa19fc0218ca0809301fc5f18be700ca009c1bf8bb90be62b5c5af8103009236da03fcbe700a2128c53d406597ce01fc5af805114f6019459080491fbe040c634805114f617cc5dc81d7038e260203fc051063629ea032c4a317c50146028802716bd014602880650bea2f8c5f38339008e41744c087e10e964c1c1b3406597ce0ce40818c6880a3282419c81030bbe17745f18be500971604148404594122d7c2d68651008a2f9c8e087e10e962c8408183331fbe41bc81581c7053e17cc4c0827101622ee2024c33316410116426869917ca2d7c56b8643020601146278b20808b2b5c5af85f30d1e2ee42a38bdd130235fc590404389ee28243588b930bba1a645f28ffd0b022b5c1058657045a1c2c38487ab0e7e167c1f28d64807f14fc2a08180807b00ac0188b848077032c0dd811d006d005686b87510169004e29e83b68023113c3f240098d324762003cddd008a105428440019cbe001c64b80010111001e03a815702ba51a46d08ed7021e001c00484db091a050c2fc80d907bd0026003807502ba3b5c0558ed902ae3684a348ed11292004c00880091f5a123c2558ecf243a00fc0de8ecd1c92023c0d4810f01d2019416f81ed002a40fc80291af1a6e090413f817d212100561bc803f011e06a407480651d8e09e40d7875b0e9e41041d183a707960f342f984b9098213140a2861305d20c941a54009837a035c06589491db206a408780e900ca05e416f812d002a00ec26884dd0d4a002201dc1450a32197c188401582f23b34724808f0a8245140cd90691d8e0d74379400980ea487476789491da2043c25c84d109ba002469b8055108d0046009807502ba3b5c0558949000e3b640d481571b4251a408780e900ca06440a18665097213449ba80151a6e025402a82bf012a3b4416f81dd1b96431c13390f11d8a3b1c767921d00223f6200ac10f02864dd426886651c923b64074803b02fa005404e8e4905be04a49f2803d033600bc04d85471da60dec2d383bf1d9d00f60ee8d0b21e20e4c767837b1da5005603a8fad0956225490e896a802701d40ae8ed70156252400381571b4251a407481b700fe34dc00981790af5004e9db84d11b3a043c03a803b0972199404b8ed105be077402d912921e2431c767921d048215b48794007859a001a008d04121e5001e0038d3700ea057476b80ab1db206a40ab8da128d2043c0748191211a36749f7848d01963b3472484b91da225240be801100fa337490e8f9d1da6148c01389bf139e0d044f040119c923b640048ecf00ba43141bb838507963b4c3ac85230eda1012004ce491d9a00ec0468ed900ca0dec8798ed3208252cc3ad8ec5050e179c76d40078c7618dc03a815d1dae02ac76c81a902ae3684a34810f01d201940008055001206f40db8e49059a4fbc2468007016a0b6c8d1914b09563cc490e81b4800f252476884b9011e3b3402a809502f2065400381e7006e0ddc00883cb20821d6c13c82871d8e185476d40118002337490e84270e4d001e768808f1d8a09fc6ea94b30da2004c00890410e2a) (q (ReplayFast.packedGroup 6 0xc8208cc483267e046427840f581ea0ef208cc11905750c8617c93848577122c019801d0576455218dc48322aa13c47fa84ee85f716a48d242f9803a00849c4814085df346c3928434858702247e780c928e50aee31f85a50fc50ae62c590650bce176215ad0d5046d0abe9dc8ee907e60fb477342ab97ee22dc60042a38cc6376a150c5e10c064ad2142ce2d19ae054474440ab850a02aa14ec1ff05bd0a4e8278087229d0a461e18d64851f0ccc72b428989061faa0aace8518e605546f7428782ce1cca13fcc7b1cd2089c731427995f631e41f98e8284eb0c7428780a884d30c7428880a881db249c52b40e181c203b40738c1a81c331e40708d2a84cf0b3410084cd09ae1dca132d259010e45520c1d2030305098632e82d9070e1aa478492b6830f0ce42fa8719030e0aea12dc5f30f5614dc1d085b51a0109360fc827084970ccc6d5407f863a01fa11fc507009108d634d8513042233bc8b0853d0d02179422f85a50711084631a84830bca1a02106c505223d080618e828083e70b7c0f3c8110b061dba003c3e3000d00f600e803c83bb317c13441d78b161ed20e7c537093107366528cd4839314c47db400b8c16002a0ddc2071d7106de2828e0e835f026441641a7868a30320c8c6992231018e0318191104a27ca0c8c9f3032227b429e80630a26009c48489d9038e1a6c19d85770a963d147fe89b88323009c48489d9024227c40c889b90f9e27220c8c0632682242401389d9038e018c288849d23da0d3c3c7417f8bbe018e0bf89eb13ee018c0f681f702fa17cc01389d90c8241743ec89c906664e7c4f84063832205f44fb8649004e27640bf89eb20ba018c3eb87d50e6a3e044e4819d868611120c8c9f7094605fc02389a482ff16c44f9417d962222b4458802713ea2d1c1a1833302fa2ecc324866d268e30347d287e1089606a43a5906f05520a8c36887a30d7217820bec5dd004e2d1c1a1817d02fe0d445628699066627d45d893511c7a1cac359872d053e1cd43ff87451ef246d48b282330bf6317c136861f053a03e421491ef0e4e2bca0bec027168e27d45348b430e861d1439a872d02fa2b140bfc31d0bba0a046ca8baa82fb0b1c7bc934f04662da45d841778cbe0b3418e8ffd25d6213444f812902db1c441b990c6823b4d24576411782ce3f9445a40b58f0e1e5405a40f1867a047206fcd9101bd010e4e88177166e03c49c88117166a192c33587e10e96010c01381f703fe2bfc52280471c1241c208bc5db008503c60bb8b37161e2744078816d166a192c33587dd0e1e010c01384a303ee2bfc52281ed054a045a0b6c16d02ee2cdc021888303ee0b3410181fb1ef6463a0b6c17d166a27440bb802702d905f60bb8b3713a203c4550864f0cd61f743878043004e128c0fb8aff148a07b47ba40f181e22cdc0bbc5df008503c62858b0e80872c3c59989d100fa05fc0be8aa101e201241ce85070d32010c58d85f319061c2c3b183fd0bba118459a820b02ee49d411740f18bba03c20bfcb0f13a201f40138aff16662cdc28586710fae1f7c0bf86dd03220e5c1cd8b1b0572047c0968e0902c506460138aff166e2c3c4e8850b0ce21f5c3d5807d110621c452281911636010c16681491f9e067491a8b2d0ab22ca428e854d19cd06762bf85d5271e167a0c8c5f321c647c459a8019129505fe2858787166601241ce82fa82fb009c57f89d1161e0c740bf93e51c1201f40be8c6e82ff0c7458789d1166601241ce807d02f632dc0bed04f010e115a0bdc31d0cbe0b349c390e881e32cd42ef8b3300862c6c55089d1161e40043d4873f0cb205f4594404393a22a840bf894b04122cdc2ee8b350cae082c0bd87430f6e16dc2fd8b0f004e2bfc02181ef148a40b410e8c7106a200048b5867f01e105ee0bf8209166e17740bd417fa6020dfc59b416d95fe2a8459b864f02da2ccc2518a4502de33943a2416d966e162c6388aff1542193c441837f039219b484f816d0fc217ec3a592d5148a17ac2f493fb0bb20e2c15a417d9542274432e84830a1e177459a86570416177c5998b0f02fa010c3db81ed1b4a35920becb3302f72c3c59a87ab20022c6c1bf8b370f56400458d87871e1201241ce850705f5010e5508b350b0205ec3d590010b3e2c6c1ce837f00863c2459b417b84161c2c62b404f881a013a0bbcc6722ea4aa20a5c121038e483a07dcfbd01f5041e013936e81f725c4283898681ef025445c84d5105502e67968f2907da32d2039c65124f101662c385aa801b1a7c7c48073040603dc03985df003e003434f85db0172161430283df03ee16ac147805300b20ed4023891d0a361aaa07bc00d00e608042c285ab01eb016413840739f9e177c006869f0bb602e42c2860507be01cc27a80f50ea2009c45290ad134a03dc30793c523a203ec0fb81ed20ba1f5c3f087190f0e1d2c083891f23da45bc5304107804e19041198107167a474c4b141078bee069c12d82a512a103ee0b98b8d14da25c45a5809f054a350c6a385b31a6903de00685df00e603d43a880270d3e269405c84f50ca642b4452861f0bf603ec0fb80f7171a29b44b88b4b067e14ec04f85f7054a303c3fa40fb83da1a7c006861f0bf6177c05c807309ea1d4407a8027215a229407d905d0faa3e04083814b226a073a0a5d05d0fc21d2c3ec8641023a) (ReplayFast.packedGroup 6 0x4ee0a78535011e023419d813b011e024c89880ff0d361a3c4ff853d117505e607f869b004e45bc44740fd81fa207c0bc80ff0d3603f440c808f012644c48b7881482f31e7439d81788347024c04685f307420fdc0cac77704ad061e3218c9e82f303f4013808f0122202445a880c829f03fc013888d13fe225a07fc8f711da1a7c013889d01fa20a419d808f011a14d407f813b8f3a04d6378812b838e062a07fc0fd105214d40478093226214a429588d70a9611fc2cb88e281fb03f4443812b0e721e6c47680ff01fa023c04991311042235a095c027113a04060478091116903fe47b80fd804e209434c9119011e024c048889711ca010c0248f1b1169039e45a887c816f00ac0198d8f088102961468433062101de14086991ffa197c29382cd221a02dc47e807726023eb203bc65f0d323ff488680b70afe3ffc08f852709ee029403b40b7859a0c941848408814b44347ff805b0d323ff432f82930a4e05ec6ca8027059a18e447e90c7021e04fc26d8fad22c632ec0ca89c712860c5a04dc1a30352393a03bd1bb172e0f3c5c540198b2a19a401380e7013608241bf8007240602dc0d680a50be60e5c03b92c9008619b43eb87e10f561cd43a585a303da00645bb916515d5006604d80190411039e05285f3009a082404d8a67073601dc00c8a8a814b01341bf8a730b2a19a405281b4816f121c242834b025600da052c02701360dfc2ca8669000e4b2433687dd0f762f0456780a50cb227f2052c20901360dfc00c8bcc81370dfc08180a500924c3c05b8acf11862e1c8fb8505041a1f5c3ea87e10d0e1eac3c387290e96124c315862f0136069c9a18f8f261a167c7ed85ad08962e3a05bc37f00924c3c08185950be6083409a40a5804e19a49ad810306fe2d4c54a94290091026e1bf8acf068a013446088c3004e19a45e691c1181a427c3f0844b0bfe1d2c04d868706be3e9407781a9208a082c1918050813731a4029c3330085013601380530bea19a4026905d0fae1eac2a2812d26de07b42d1839720f501e61918d44809b17d432482410dc640aca2a804d122241743f0874b1686515a029c027020617d4334805306564d6a029c1030ce21f5c7f5805306722bd43eb81030bea48b402440538c92040c2fa902a809b17d402681ef067a478c634404d82f2009c19e85f50c4a41743eb87e10e964d14a2a818720e1010690c93bf1f65001e01d8323000e20840cc803b04f1001e003804d033200ec60880532572225403c817d2216010410485f30df901e695c88950136348c0cc803b048201e4226847701fa0d3c2b5824d07162e0203cc4b900f239ca029c04d1a46001c0cc803b0972090473880531ce61044020807980f239bc1f490271cea310473640799ce6039c04680791cda107c88d83ef0d7e39d43f884db09a60bdc99c8deb1cee399c7358067016d01e61c192b680a739c40268d23000e066401d80531cde101c86b80ff267203f41388e6b18de016c6818e6d0826094410490d5171a2d6425483f31e0d014e738804d1a46001c0cc803b28c20f0c86a84ad1cda15ac209804182fa08245c64007897200ec0cc920102020c8c13c8d89009a348c03c8e6f00a639c409d837d0082090424780071cda053c73980e708220294361904121164e0c27f414f86464bc48058358800f348c20980071ce64bc44e3835702e239ac68b8251041225ea09dc323020b00c4015801d006647ca029c03b0332480408082790646013403c8e6f1a4612e424780530066500c32d8e6d000e39ca029c03b0332480408082790646013403c8e6f1a46120c25c848f00a612d473680071ce6125c07e856b0369014e86583011f3a014c27f81b480f3480401d84b90482136c26984f300f2435c07e8de280f339c46f58e770366362408280671a46010403c8e7301ce1fbc2088273014a1b0c36b813b069221cc1414101a40201340cc803b09064554a01814f037e05c41b384ed06ba04021b3d15528060664241803b009a48040a781bf02810d765c483830776017c0c093791a3226620dfc0d925e2492c0808d9d04f20c8c03ccd171b1239cc73b8d231c7601e4738410189da0404277414fa402066401d835d037e0c8c13c8d891cea053c6f5435da402120c2af845b06ba2fbc2f0435d80764554a019102809b0664026803b06ba13a427d80c506ce1c0c1b6889504f2107c0da436d895608621b3c03b06450d7601d83232402066401d804d06ba09e40da841f18ba15aa1aec04d280644ac06283598282378a0ccc12d06b215140cc4359825a009c01d8545260a0c8c6ce819f0102378a13cc69d04122652060c0c115f60fbc13c4225888e1be41118225192225dc24d40c1818231ca1a5c0350b2608ec1a5435388621874611430f9b52186c187434f883e15ac4e384b6869717aca2885ee81832bec1fa82788077199424182cd02923a9c1d885930b22030490093d9069e0d2c09e82d5007620741a9831920aa450c2f64353a3a217442f640c189063a9c2c88593059a0ec40a4812717023f0406080cb019a47946928c8524720b745ec9156869f120c7538591059a0ec433293d9069e04f472a83db1bc203648e8914306310d3e24182cd02921994423809918461844765434ba58e211a1a0c6b50d390c969ba915686434fec63e826a8577046418d94032196))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c1ec83b10da902ce01680c901b21152030c5b10a39013e878803980ba21349b74021807200cc1c78021059a00bc01a8bfd071a46441ef80d90286032404491150cbe178400685ab0a3a1ec415b40398072009c08884a1059a003e00783d8807301940a480611076044417f82fd063a0b34174810d018a03640d081b9038202241ed83d90fca03042ba8faf075616b4241848b0d6205ac06a82dd007202cc648827701d605440cb87e880731ac40138c85067e466c2d5803920660c3c0a880dd19a500e6034803700de00e402a89e30d3a0d040dd804f213e112c6148be118c904360a4811105fe23c4166818b021a4724277410d8316052418e8111004e06349b7904f0219065e670843f19d1063626f80610aea052418e84830d620b74043863900c2044417e8027190a16ac2f090752286324416980c100de278a0c5c111004e0cbc1ec411191e20b3408883d907ba03642e685bf21fd044647882cd0316136c267831902220f6c06d81e0831701840a4831d004e062c0bc80cf07ae17844948047001a03047cb81f70d39062e04480c902f303f41ed4061a1b2444403080fc82230b3426d94810ba650fa07ec2cd1f86138c2e6943e80c3186c0bc8027190a052488890d9059a062c03080fd037204440c681950062408a0c6c02712850446227817901fa33640138c8500c20524888831d05a600dc088936e81fb05240bc818b004e321488890d901fa063416e806f05a6450c7b485470a824bc20c6c2d5200503f607e8027190a05240309111209a436447882cd021a09142df91a280c3018486a40fd859a03f2086c2ff01a901860a48179089e062c86c9111031a018485e8b6880c30b340cb801f05fe0bf40138c85067e413418e810d00c209c408f82451fba068c29f851f0d62324469989e3135a268c4d081891201068e13892f1030215c40a386cf1365043682682dd021a4bc42b880d4821b0c74086853f1a29065e0948196831b0074811418ba1b20634166818b204506561c08583040906360138c8522224364166818d032a01544344195863a009c86c818d190a0b5401b805726dd063600f84290029062e245801082f305e488890d9059a009c869943f09c600420bcc5cd2221052647882cd0292053c16685e107ba0f6c06781f2829f23c416686990bba3ff41ee84db099e1dca0a4cfc30b7e17346b58b03246e06f427181428277317c19041358d36144c10891608257071c5b6411b82923dea080c0a10f2e451a07fc67f0c0e17842d2800d26e20ecc28f40fd889e003c77540e797d6141c0be40938c8a439a048c3390095023e4798a0e811b0c8c000406580ca1f5c0a7408b8ea20062032c0650dd603fc07e808b011e023408084a301ce04d40fc81fd1ef604ac0f6873501221eac07e808b0126046c1bf81f5057a0e5c53783c081271e5407f835b01fa19a40478093000e21ec6d6887c826b03fc1ad80fd0cd24dbc07f808f011a04ae08f812d10120cec09d818c8203040439a80910e3203fc04680e710a64884418409181fe023c04881a282031c6407f80fd011a02440fb81ed01ce214c9ae883081cf1cd4080406581fa04ac073806509462342080c10101fd019607e866901ce04d445d837f0b620192073c093011e1e54898873501fe0244073412b8f2a023c0498179025607b40c5913110ba024c0478795226207b438c80ff011a024419c8259054a20fa0c5c71901fe0234048885906720964152883882f31c6407f808d02f2062c42c92211071062e0bc87950e3203fc0478093011a44c40c59221107d062e049808f0f2a44c442e41798f2a023c04988d1226223a209ac0fd01fe190409a818b0a6e06540bc81f710c20ce4a3341798126023c3ca91310e3207b40bc885c834722d444241958126023c3ca818b226203f425188e883171c6407e88d103ee07b40bc84a310b105e607f808d01220ce412f41358eea04d439a80ff011e024445a8878829f417407e40ff804e03fa09ac093011a17cc8b340ff912e1a7c07f9399101904ae0fb80fc81ff03fc2d8889681ff03f44468897001a22642f993d510e903f601380fd026a225a07ec14f025603f419d808f011a071c07f885122d61d0c375818b0a6a217207fc0fd0256053c0e3833b01fe023c046831d10be226c2e78d9510b213dc42d8539024211ec24a8fe70315053e07e81c702f203f419d808f011a053c0c58535107d053e377874902f2053c417916b01f905e607e833b011e023404882a5032a05e412e868503161bbc3a49070832b071c07e41798e3a1d1c838414f829e07b442680fe829f03fc32f80fd06760234048831d059a177c2ee83c1029e17d42c087b30b39053e046809110920a9412c871b0e3a1c343a3822b27b60d7a09dc8090a6a21f2095c0ff004e023c04980fd026a225c47285350276012409586ed0dd21cb47f18dad0a5214ac69088dd0a96189c317865d0a1e00ec277886f0266454a095c13501fa239429a8027112e0cec047808d025504ee4728027112e0cec0478093011a053a09ac00d01fa04d4474802711220cec07f869b0d1e27fc29e88bd0346233209ac0ff0d3603f40478093011a04ec0bc833b026a1a3c29e88d1029f11f40a74135867614d4047808d026a061a0bcc027011e024c046889902f217cc89883a1032a1e620a7c1c70f25) (ReplayFast.packedGroup 6 0x2ca026c005003e08dc2378038807b001400f8237007211bc0118005063a00e400f8237007a013481a8107001a4354353854123de01f466d8c75184e30fc0c280fa809b013411b403d800a007c11b803900460c7401e804d85ba11bc00690d5104200fc451403d87ca0f9c002801f046e00e4011831d020e11bc0118005003e08dc01c846d1be20ab46748ce70d220dd417f82b68073008c18e8005003e00e4030904f05ba08dc042809d0166026c71f8103007a01240268df121aa10748a3404d804e1a7433887d70f0e26541ce934c807b02140138023063a00e4002806105ba0274059869d003e413c11b82cd007a028c2f0804d262a186c0fc81fd184600da051c039003e00f40118027000a0c7403082dd013a413c11b91290196033c642860f0abe029a04ec7b122aa1ac204dc039003e00140118061209e08dc6f88027138e186c04291ef05ba02cc4f1809b0bb6470c1578f151852336c67486bb1889026e01c8005003e008c030904f063a009c04280b30d3a08dc6f8861b25e247bc16685e1009a3f1c0fe8c2304da21a48a193bd014d021601c8023063a001445786b1003e018482782371be20adc7cf82ff014d018601c8023063a001400f802700c21ac404d856326de08dc042809d0a8e0ad204ec61b008e43544518d8b1d86334c138900e810b00e4002801f0046026c2b1831d004e4dbc08f8237059a0da4042803d00c21ac408181f70bc2186c86a809d1b16151c23c82710145026e011831d00c21ac401c8005003e009c059805f008a026c11b40b3800a007c0ba8e851d1a41341f18e90810b00e4002801f059a02cc04282368167007c0028023063a00e403086b1209a026c0238559003e0014011831d00720184358904d0136009c9b78125059a0da42f086631be2186c04e86390bb20bf405340a38ce21f5c3c3849512824ba4959409d8cc60b3431f91910b8206ba04dc02702ea1a7402f84370301018601c8023063a001400f80271ad24ddc043823700c21ec40ba869d25620602030c665090613c47cf84ea8073008c18e8005003e0b34013851d0a3e0dac01d923500720b9404384a900be4354264405f8d3a07dc05940398a3a147c2d383b10bc1008e002801f052615ac8868fff00b6001400f829303a632ec011895f012a15c401c80bf025a145c0f3805e807344341498005003e32ec0e98fff0046257c01c82cd053a02c403040399b1615c407c9179025a12f2011c0050526007c65d81d30ae201947ff8023025a027401c80e3221a016c002801f0526074c65d895d0a2e147c33285df00be09048b185dd0326186c30791c304ce01dc9e18f4112a6026c050827b00fa411202fc665059a05b2011c09d0072001400f829303a613dc65d910d004e017c4f18061121603b48dc93c304a60a9412a85df11121474959802303cd018602f8fff000a007c14981d319760b3486a84a923d6145c28f8d790bba0cc202fc005003e0a4c0e98571197500e68868fff000a007c14981d3197600e42b880cd00b6009c4e3805f0a3a1a7428f81e70076013202fc2cd0cbe3c242ee811480733ffc002801f0526074c65d80390326001400f829321aa32ea01cc19b0ae2151c4e34021801a1782002c0390bb600e43318005003e0b34013802100be453c02e810f0d52129431f80bb2321017e00f803900420b34331838700be0b3400f80390042028c30b806081470b3400f80050072008489d8303063a018492c80270d3e18649b7908f021a08944f140618ec20b9202fd36105c9008605b831d05ba017c33182cd070e0bec12180a30042150c2d8860d1f8e08140309120816f017c33182cd070e0bec49280b71f8e008401b40618076147201cc01f004e018401c85a90bbe003402381f70d3a0432051c05f0145018640180398bc20c7434c817b200e0a02002c01f059a009c92c8005063a00e403085e103ee169400680470d3a043468a832d01a9043692c908f0e2e435425684251fad03ae1c38b810d510186030803901d60b3489d86630bb61aa2075c02701d6176c60c40eb80ba198c1668127094a03ac18c8c85232103ae33182cd280902ce34e804d81da01344ca406180721dc2027ce33043500e6002831d0072198c3e34039800a0c743e3805f059a16a487485a9003e00e402f8711040a4c742c785432176176201cc0050b52008416e82cd03f200e4a0190f080730b3408d831d0076018486e402180be00b47f982050a860d4a002c2cd004e008433192370626321416f82170cc60b3400282fb059a464c05b4021859a0084189865f0f8e5162010d259059a00842f087c7001a0b8c847821880430b3432f83152022213200fc04f003e00841c188f1059a009c0598039190a43c47b38036807300841c18027059a23c400f804f007203ac0bc403981660e0c47882cd004e4e5402f803881670e0c47882cd004e02cc89680db094253b418c40b3870623c41668027016603ae06d84a107ae518a059c38326e2007401582cd07b6160c4ef803b032a4892027c021070623c4166804f272603ac2718ea6809f008402785bf266d013e010801f027a39641c188f1059a009c067804f1f81007e010838311e20b3400f802d006202cc2c782bf03be0f743cb83db222243a4865913b019200ec2a1842c81d744b406c81428167007c1c182cd0166)) (q (ReplayFast.packedGroup 6 0x18dc32e85e505bd00ae032842e80530194985401780ca005a011c065054d00860329244803f0194369401b80ca1b2a007c0652089002e002801b063a018c013801f0016413c007849d0046178401081ff03f6011c4c68a910a3a25cc13f4023801e007c015400f8016007c00d831d059a199400785e10542162c301809903b62ff42ec81fd1fba03f2007c2cd040607ec2d391fd17f9002e00f801b063a0b3401182e50052199401d800b0bc23a842c280471d7d002e01d86650036011416682e503d64794002831d00c6009c98a858b0cea01bc753805d00aa09bca108603057217647d5800b09c6003c358897301a500a600f801b063a0014014802b8c060a8a011c01b063a001401180298bc200840fb8bae8047008c33183d28047008c2c58ea7059a4c54332801f000a018c01386f707ae138c00780fd21a6466c044814680471994002801b063a009c2f08021008e07dc75086670b0a147c358805f1d7e25c467f8b98803f001400d831d059a0c0c0118029003e35dc15090e5256a07dc75091fd0cce171c536925901fe44e430886ce803f0b3400d831d004600a401d82e5003e171c9c085e1008e1b1200fc01b008a0b3418e802300520b948f2803b06060014013902d256a0a2c11985cd0b8221a439e8ea700ba01541b483ff08f209c414c861b0c321a3c00f803f16962c544b881171751007e120800500360c74013801f0d6225cc2a48155063e3a4474680e1081a0b5c88d4029a14a076495a80991aee47440fe88688047006c18e8023214a00a46bb92b48053006c01182dd209e07648528303063a07fc0fe85e10b82493c1c890190a360352011c005093a006c182831d059a008c8f282e5005217842e385c1042e0e4431f806f008100a61728ea10b0a4b3c089810b119d008e0318027115235dc15081f7278a2d2c536824f0bf6194c152927880370b3416f801b00b63ffa00dc029214a008c00d85e123a2169c2f5401b805242940ec801b005a0b3433185c10c7e3dec21592428037026400d802b005d00b601482cd005a0b7c7ff8129024a42940ec8039013200be017943d009d00e601482cd005a0b7c0ec8fff024a04a40118bfd225217042f0402d8cca00a40118fff005a242c01d910d0bc207f42e091a2805b3ffc0148005059a00b401c910d00b607640ca9010807300140168fff00520b348ab813d05be016c8948710805b018c01380970132321443b888b10ae3dac152802c80530b341708029004e0b3401c866506223214281802325ea3aec122812f057e1782014c027059a00e43328311190a0c5409f85030052008c16f8fff025244a42f090c70d6e138c82590a280730b340118039004248dc3318311037a009c250914306aa0a6c7fd918f054100e67ff803900460b342fc8cf48073001424e8023004e2a4428e89731ce900a601182cd004e0b84485910d00b617840fc8663246e0c440878c85037a00dc2c693150051008e0118039007601fa01cc2cd0cbe0b844408699221a00e406b93328073197c1668027007241b418940398cbe1a04011910d059a0b8402d830b021e01b46ca803b064a134409885c103c23e5406380db08ee10ca011c65f059a008c34c85dd05be009c30d9025059a0292011c0050bbe008c0be865f00c60b3401380390942434c044804d03de018434c85dd00ee05dc2aa803d202235dc14b9239229e1b3480b8d2e80c300142ef817d00c601340f780270072434c044865f059a3a946538061062a1c4402d927e80c3177c002817d00c601340f78ea5210e1104013803921a61284011865f059a0c2c0de91050002450c14d8ef71e160744030808521621b22042cf0b05d23c147e380ab21e20de4781406187b601dc2d98f04809b009c01c90d3094200142ef80230cbe018c16682e9149a28ec03081ed210e013483787450e1a08ac1038315037a44148a1827305363bdc785823103a21c4c38082150f9216b41ed8f0480c30014318914e809b00142ef85dd00ee0224011865f00c60b348439011029e00f618a8001037a089c20080a08073177c32f82cd1d920c42016ce4b1dee0c9c7804023804e025c016809900360254642887710ae3dac10284c2803f147401d851e800b00e401e85710046018416e804d007a00e418e8005003e0b3400685b10d3e178441087510d1e146c81981811ae647ac2b28e550db200dc37d8055010a09c4308858b0cc60b349ba85d9050a0bf4061408580c2008c18e8039001a178416687511ae61a7c2d880270b165084068840a80c3007c002804d004600f401c8571010a0c7416688210a3601842de93750299018600f8039007a008c030869f0d1e159418e88210a36395404282cd262a1d442d8800d009a00142b8861f1f8e40fc04781fd006e3a8c07b84d51046205c6678812811f009c9d5840b1bed02160118039063a0082030c023063a041a026c023063a009c991403d80460c7401393230046001418e8039003e08dc01e804d00c2334c0428c3d02b231ca042c2dd19161d44006861b1042060427d85e301ce09c40f785ca80c3013401e8005003e08dc01c8023063a018416e87510c3620840c084fb011e09c403e8507195a356a030c023063a009c9b78039000a40d4026803d003e08dc011831d08da4354156854123de018407d8c6d0af60bba030c0051ba2) (q (ReplayFast.packedGroup 6 0x15403e807f1e8a0d842a587430e8a1e1c36d876500c625fc1ce850719060fe40b08975078604cc09c89ff1312040c32e81ab0925018e03f834506c21d2c7a2854b006600b403184f70a0e08fc04a81870ae62eda04ac5730129018e03f834506c21d1436d8f450a9600b4019805500fa058c0b0812102722f5c031852f02061a6c99a4063805a00cc02a807d00fe0d141b087450db6058c090802f14f201147474055804e002c0168091121e28644f08a0716ba26fc0e3839d0a0e0484979916a806700cc013800b005a024434c85dd00aa09d405486770422099404b898f0256018c8aa80c105b2316c14440638cee002c054827500c64c5c86e811906360b947f9838305f2431204bc00b01522254031920080ab177434c8033004e002c0168091200e4e0c04b81350a260f1c1b7846f0c36432c98e8351043a015464389b4812f009c016898f025631bc03e8a168067009c005802d006632148eb94bb1082224c40d886300fa071c6218e8e806700cc3cf809703f200cc16e82db209e0264346867317450266005900727de0862019c091012e02640fe81f91ef6413c01984b109661a3404d86770485026e3bc82e08067002c13a850f23e600cc0a28de2813307f40fc8f7b013236fc86e827505c1026604d82ec812f025c04c409b8cf243ea04cc2e701321e7c16f82cf0f221a3494e4099895a458a04bd225001609d405486770cf6084499f90fb09e6025c17293770c760c342f44097825e0b644358623222a494a048c041012102566178bb70a7625fa048c0610bbe2a1c50d802d0016009c5738b7302de0a943a2870d0bb602bc03e822e80c3002c030408d94322cbc5428b4316dd0186104806115ca009c01040618dca009c005800d0bb6285c57181f703da128c03f808d00c20a9454140618cd201845b8408f8b7616e43488cf0811b41743f0874b20e64c347c14085a65e17a203fc2b100fe0cdc013895880ff009c57e407782422faa010c2e9041200849038b01058e0ba432789e5156e50b45bd8b690466407c336406f96d6083c580402180ee0d1417482090c9e19b484f8c0d0fae1f543f087290e9601bc39a802113362da41198f791299008613d844b068a45ac0d480ef0c021f0c3d1801f004201a417840778cd216b42f0406fa40e0d7a032c0ef0352003a031c2610bc9017e199945a80bb00b4005938300fa4de41a88cb480ab3cb405c8cb507ea0fcc7958fa11e4d00b602e85dd00aa017434d80650d1e14f46ca849d00c6002c013802d169225bc563805f172d019602e80550bca1974288917113fe019403780770b1609244c9863e80ef018c0058027005a2d245cb8b1312de2b1c09087ce80df009c005835100de01742f280550a2227fc31e80bd045201742f284890c72015428884e10aea196c8ae406f804e01da036c1ef125d019602e802d0bba2e9a031c055104a017202fc1c723da48ec8b5405580be00b45d6402f8c8617d4240402d80c600b4017805d004e27fc5a2402f80ba177c0be802d00ca009c005807715522bd467d802f0e562cf4013805d0bbe05f432186990be61e9c12d8fd522322cfa028c5f30fe900b61ad806300de01942d6805d001601b40be858100ee1a641a8802d03da01441058a970666155c2f98abb1f122b0a028c00b18be014402282dd21b632646d1815b1dc500b61ad800b00ba01bc1a886990d1e01dc03185ad23ca00b4105802f00a20b9402285e50cba015414f946b19320d9433f8ee280ab09c413580551b1608ec2f892c30c3d00b61ad800b06a2018c2c0806f00ca017454b802d06663ab42ab867f0be63ad40228abb19123e540ad815d12620624560407780164532037c05d0bbe018c032817d00de02440058a2b04161944321807712aa092c51d407780ba1a640058a2b068a0d6c7ca891f215a071c3ae82c7147501be013806d02fa293403280631152012a036c5df00b90196297916300b9017e2ee805d80ba002c013805f155205fc2ed86e516920186105808c80bf017c0bf84a30016003482e87e10e9601841a28ac280c34b54533405f801606d40068bae80bb002c0da405ba4c603d2027c00d14410136519820b151501060ff800b0bbe009c19185db064200340fb85df0bb60474000403d809200f40208b64807b2774026800d16c21a7c01e8b63167e01f402785110cba01140058aad0416017463b81ed00be016c01a838313fe08741d48c9a80bf002c939899305ca4d8415782370d1e362c0ee405d8be627fc5a6405ba22226dc2ba404f93ba003401e8b63040202a406f8aac809b00345288b61007a2d8c4ee8c7f0f521ca40058aad0afa2be201ec5dd16ca00f4020c00d16c200fe34f800b2732082201ec5dd007a176c5b0403d96ca002c00c403b875a016201cd04f24b216aa017c20b0b5a18dc31e93cb00020b1432b802705a217948a682f30e5e19fc3dd8291267d00b60f781ed0b5a16543218a2b004e2aa4016802f0c7a0b1431d93cb273a2a5c19991630a5e00e411983290e761cd43ff868b030e1d0c8da8599157641bc2fd8543100a0a7c11180f51db900e6328826b053e4a1c93c402f804e2aa40f78a2b03da16b49ce8a9706661a648b1832103da07bc51582e5010e20cc29781ed05ca16540138aa910ce190c7cc85f30b322aec0f58f950a7e03ac4b98e78805b) (ReplayFast.packedGroup 6 0x39a0afc00508fa17cc2a086430a5e01c4623878902b3073c073815900bd056e2988ea8819f036406480cf08a9055605a809f016d053e19182190956378a0a6c5df009d05261ff9421022d00b61fd802c828f0f14016414387d200b209fc3e7005904f61f5802c82730fb4016413587e200b203dc07b005904c61f9802c80fb01f4016412b873e00b2094c507005904361f2802c81f30fd401640f38a0200b2023d205008d00ae079802a802b03e400a4101866638f2038c64300e100ae21f802a81e337ec29540a980f203c40698027001602a402e40f1820203c4086850d210904963228aef151e2dec5e88339068a358a091c39b0059047e0208018823b187c22e803881df00b4303836f094e32ea026c2c70caa0d0c19987a70fce3e44a1d828f0e5641242a8854f01de0bcc13e8f788033006402640218032008202ec01900b9013e00c804e8237006408e411980321a7208bc01902e5045600c8122822700646564111803224ca087c0190425043600c853282170064689410780321a82080c01911dd03fe00c833481fb006427c40fb80324de207bc019272d03d600c92be81e3006495e40ed8032209a075c0191609039e00c8b7881c700645df40e180322b4a06fc01914ed037600c8bc281b700645ac40d580322f3a069c019122d034600c8998819b006449540cb80322ae2061c0191441030600c884e817f006453f40bd80322a3205dc01914b902e600c8aec816f006458f40b58032292a059c019154d02be00c8b26815b006451b40ab80322582053c019129d029600c89d68147006450140a1803226ca04ec01913d1025600c89c4811b006449e408b8032283a042c019130d020e20d915c80f314d400240779f020672037c39900590136026802716f90136603804d0ea22672026c00506b6071c6038b391c6e013403b8188809b001429a835b167238dc1558fd10311011e37388ae807f0a540194039846e00b2009c69b1f62004c9ff401980160062010c3230d3a39da00cc01903ee080c2c284a3004e19a401680210dca16a48ee85db001a155401c860f0c36020c1918001278615ac4f1917b044e040201cc027005a0c8c01c8cba804301e403780210032128c2ed800d0dca417400087e10e96011c01f816f0099011e3348019008e128c01389190bb600843728001001a040c03c8c69007e01342fb8ace80f3008400c86490cda1f5c3c3800d00f20122037c021004e00b4324803d0a0a19ac3eb878700de01e600c91fd094607dc1018371005a141482d800480df009c0168019094600f428280210cd2011c2ed800d22ee1b94037800100f23bec4ed4079a0ba1f64320895b01e2295a037caab14522464211403f8032128c0138669005a011c006922f2396142c95989fd0bee26ba010c6690c0d0066010803f0031015694c90c680430154013806f00f22adc0108545240604b40c19181033e500c05684210baa021203cc06f004e01e4010c0211276071c0454079804e19a403c805480df009c3348055156a008403c802700aa2ad4010819900dd022e010864912762ad419d8ab7227901fe077800e80ab0154016850b004e19a403f8ab506660cec045893a80ff01543348027005a142c1918021011a4e0c4f2807d00fd0236199808b864600b49c1807f00fa274a03fce1319790156013802d0a16015455a8ab7261224ec3a88ae880ab009c016850b0ce21f843a5802100aa01fc1a28751254a287203fc027005a142c3348323007a29640db89e527062d5403e85470d1e46dc65e4055804e0084016850b0ce21f5c3c3800500aa14c433e80b50ea2037202ac751009100ce4da8bf2800b01542ef8055004e00145b7800b156200b4019803d073a141c03f83b716da2bf41a883471e9e1444045407f80aa1a6403f403380aa0644019408b800a009c0168055006617944f0938310aa01f4950803c800b025402a85df000a00cc04682410ea2022a046c00517fe28640058ae506b62a1497e82a51c7a2cba031c19b1b9e09b2002c02d011a00140318ae2811b00cc0468751142d02360198751011a0ba4019809d0b5a04ec1058055068a0d6c1a886992232000433f802d047e3b8a04ec03300aa20942ee8bfa812b177402a408d811a14bc8b18054811b015434c83450caa190c0198095067217d4017808d1f224a3c3e587f5142e20f40e581c50a9609ec3c4844b0a8215e42bb802913f600b428992df140d02560198751150502363218e1681172a0c0208bf880ab01540458095048200cc023808c812b00cc04e8751011602545fc409d811600cc0238a8481170154005808b0065023682e87e10e96009c04640998ea2010a04bc06b0b71025625180548123002c05440558016286c013805480ff3e5401940638ea200ca030c39d005900ce030800b004e00cc50d80558c0e0172022c6430be6061c7cc91411f7e1acc3168bc8806700cc013800b005a024402a804513222b945b78bdf038e01f4283812102c64bec8b5404580660154013800b005a024403e806312b2239c01e8ab1073a141c09093e7241e1e2c3c7812b0f5e1b7c995815f14aa04e44ff8b67076e14440228cd280c700b4019805500fa002c031893725462b540e3839d0a0e33e2031c033005a018c0e3898f12fe1a6c283913500fe166c2f985b112e9018e1a2802d0066)))) (q (q (ReplayFast.packedGroup 6 0x2c01389b5056601f465c4023801a007400580271b2a008c42189b5056601f465c9337196e01842ef8ab680470034013801d00160d446ca802327de364401f402385c60b440a282c0803b4e0c00680810016009c1a88091209e158c0438fcf01120bdc003865d003a031c062817105ca18f41389415004634641838923000604a433f8e7c8047210c79d947f02421c8a010c01927de482c2584019801a006434680370d0218d425980070cbe4fbc04382188033003400385e5001a12b4346809a8023177c006c023000e006400691df0a4a2f4c048829c801b006400680210046002c013800706461ec400840218082008a00cc047009a010c054804d0042006402585f301a9012e026804b0042006406a812300a5011e011804d0042001c28e804680a70ccc321868b0fce450439d8076805f17cc017404d8d3e45bc011404b8046009c41080e68043008c003804d000a03d42ac804b004e002c010404d8d3e43ec011404b8046001c901812d1b7e024417040419a8a00de00380908023009c01180070a3a0042017c12318d5008e01380230082006481b802f015e03ac02580a90216029c03080370fda1e343e887770f4e1fe43a180af00b24a3c8b58d9f1e6a010c14f854b0bf61a7c002861f0af207242308419016d012e04c802f8016008c0208005005e042c81b8037048202a43d387430096032c675808c809702a44c580ab01da0132017c023000a010481b80190ea2039c081803700a603ec1998f990fce1fb414f90490f1a018c058804908fa03540ac8c468047008c2d88049020600bc07f80370c8a1e9c3a180bd01862d0c021402f805e006400680e6808b14c4002402f807a00dc017875101cd00be07580bb013a03fc05480ab005e012c08b402fa8420ffc002816702b5008e011802f0152041c0228019206e015402d80db017602ac1d0804b029206c202dc045206e00bc08380a9004600dc3d3874300b603345a180a680b700dc01781070152011481b87a70e86008c00c805b19d602d202dc68b0e3e1e9c3a18b4302aa488202ac0e3017e00f40368084808b0034024802f004600dc02280db017602ac04f800d015602a408386450fda1bbc08c8121031d011600681070c8a02f405487a70e860464838402f848e014c0118019005e40dc00c803700aa0ba407d865501fe008c02e87a70d161cac3a1873b00b64b5406f83a10089016e17480fb01fe03ac67d92851f0a045a02ac055048e40da02ac0ff00ba0152017c0bf007a03dc02d802e80bb014c02dd1490205015602a8059801602ca02ac0370f4e1d0c02a800b015901560298023168645240734023806e027404580a10146191419c80930a6e1cec0118053014a0154005809480ab0ce43d387f91e6a0d3494285fb02ca08cc0b486471d95008e0458645006e02740508339014614dc3d387f90182044c06980a5022a017ca1c80c30386003400c83a1092206c421c80230f42002c08880950972381c4c58552806f00dc02a80fd001a01642fb80bc80b300dc02a80fd001a035202ac005006e016402a80b680b300dc02d847d00b219541a382c70d061a1c02e8e070d2a15342fd80b904664a1439b872d0f820bcc2bf82070b5e17a408b84f30bb6428c00c85f301b902e61a386550d2a17ec703854d0a960b1c2f585ed0e0a4f1431c863309e614843e080190e5601c417a8cf701b9017632a87f90e6a1d5c942823316d2045c2c0811e80b700dc02a80e280b300dc02a800b01c101562f9811e806f00dc02e80550bc23e542a38603100a435430c805b1b5101562d88049004e016400580fb0b6200dc00c86850d0e018405c823d26b6034432a80e50f3a001423e816701e2015205cc0e701721a1c072878f0cfa0012072c2c70d661cec7ed92851f0a046a02ec5b1006e00642fa80bc80b316c40214055822e00dc00c8581018602e416386830d0e082c67d85c9009f1cac2908004806f0034013800b0082176c08b814d01ce02f405c82a50202010a008c1191ce9001e0138011104201540cc804f006e002c19180070232150c02e904f21aa31bc02c813d026a39bc73684db029d01560278011006e120c07285e100aa50845b486030b16150c2798d7721450176008810e809f0044005802701f60d441919373270632d403e80d3013a071c735403b9cd632d45f981570e0636e201bc037007616a48fe81e28077004401b800b090612d4303803b009e0174077904f1d4101768268de2809f002c00880372402176c8aa84830c0e13649e5811b000100ee01b8483096a45548ad92010022002c26d803b018a4bc404480ee8077181c0828140806f00dc0278011001600ec0438027029d00ee01d839523fa2e0202cc323023239ca027c00b0022181c16f804f0016475c8ff404f91fe002c8eb804f090612bc88e9374809f002c256804f006e16ac02c858923ae2e0201bc011006d013e2549113095a16ac25482dd2706086201bc2dd004e017402740118bba143c005865d02c20a2424180110706057c2ae40118a1e009c005865d02c20a240438127025e3fc42418f6f0e621a3480382dd05b244543f28011006e4eac08e41618bba143c6e991550bbe197400582ba82bf03643819294806f4794311803682b719140ad405380a615042a2854701aa010c024824702be0062029c54100a6) (ReplayFast.packedGroup 6 0x4846e34017800e00f417485ad0416006c045807d0252334c00b8ca08037001c00a803c803301f409480591991005e6c1821c801f003c00b83390066001c00d85f500322734094806123ce001200cc2c700361604008800f002e00cc00389cb068a0074174866f0672194400c813305ea013c357401b868a0074174866f0066001c049800f002e004412085ad14161554094801927f201648334019868a0164114401782de082c15287450e1a01f4117400f868a003c00b82e9009a004400c83330cde007405693191bae28fc03e870700c2330a00bc00f06660d1417485ad012204ec337801d002e24149cc8042802f082c03e8c98801f0044007401580fa00fa007c5fb0bfe17f400b8651001e082c02c82e90b5a00cc00e8007002a291c591812900fa04ec65040158066082c02c83450b5a04041638cfb053e1724395872d0a961cd43a29285046600542aa8e9b0bd50056174866f003a00cc003809100b21a3c136861f22ca3bcc02b8429002a0102007c059068a0ba4019866f003a001c00889d314162114163812901660bcc66482f500f604dc0a88947001e0d8a00bc059068a17f42ff86510c86160404b80170036019c09980b9016602dc00f854b0e861f34175808f10ca00ca00dc58101220d14328801b01660bd4163802906c21d0c3c38033000e27343478061025214bc2494029868a00a43ff874b06be071403f4029868a367c0d4807f06be1d0c3c380370066001c4e68061025219f40e58028803f0d143df87bb0e961ff41af836100ca367a00dc0690035005e2c083450ca2082c00b8067003701aca254017812e082c1a2801705e200cc321858101760b1c16582c904160d142fe85ff0ca212e400d85b90f7e1ef43dd87b90e961da43fe835f06c2367c15481a9003e05440a987a50aa601c4015802c803704cc02c83c309da152c0028f4524f6367c0d282a90ff21fec0e3815100361e54386822d0dc207c408486090a59005e3218581012e02ec16582c904160d142fe85ff0ca21cac39786b30e5a1eac3dd87ff0e8a35946cf835f06c20aa40d48147002e07c4095859e817719443e6872b269d025e2c0809300b20d142fe85ff0ca211e4317809704164d3c2e4872f0a961eec6b283c309d600ca04bc62f068a194405d82f50e5e02cc3dd8069012d02ee23c809300b2019c09980b90a9613bc01940b786c202dc1af40b99e8a49ec05bc1a500fd02ce359872d0ffe1d1434b836100ca0d7a000c1e90001025605980008127024c0004039801619ba018c039006203e40a18cc48073331c7a881391ead00c6664813d1ea50036005800d0046032401a83db018a00c40008033012a050400383c9016e3ec496d8038816f00cc0038035006211c496d89aa801b032401a802307b60314018800d016e00ca006c475001a00e205bc1410791028e010898480ab0154051807d19a1028e005866f01163d5c0988cc68117026c03080a2804f00f4030806f0115004e0138124801b004c00640b5846a0032059c269001902c6013917a815f009c45f40ad804e28e2055c027125902a601391c4814f009c4da40a5804e3cea051c027156d02860138aa4813f009c4f1409d804e4eaa04dc02710850266980800c812b19ec00640938cee0032048c699001902360138b76807b009c01e408b804e2d52044c027120d021e0138b7a810b009c5144081804e2ad203cc02713cd01de16e800080bb003402d86990bbe2b642f9805c80db00844c140638042243202ecf951595016e010893480b3003433f800080ab009c00e800b0cde26d46638f5702ba39ea029c129009101368b1800c8033003400082750031011e0138351008d012e013866f02520edc023c9b51e9d00fe0948cc880770064003933725ed00860108037897200ce0488000804301e401080330022002c0068ad90bba2fa4105802715b2195401e83450676071c3ae82c7164500ce010802f801a177c5054021804e00f419d8049004228140048032804301240028027001a00f4010831d0bba00bc56d8b25038e0a1a017c027007a0cec01780370b6235fc58b4037801a008418e869b1f122b2a019c00d13f217740178a0c8013003428890848003002c00685dd0cde00dc00e8cb5001200ec010821f000200cc7938135008d00ce01b866f003a32d40258f290066001c01d821f004e3e8479580f91e5a136c7af803e809700ec10f80010cde00dc00e8cb50012008409e80479e56186c0748a1e801300ec01b85ad043e000400e866f196a0024019804d1e5d00ce99b941d008e3c9a004c00d006e19bc2d6803b043e00040258f2f003a32d42ef800909b600cc79581351e4e0e0c47082828067003401b803b0b5a087c000866f00963cbc00484db003a009c30d80e90065012e01b801d196a16b402690a11e4e04d4025404d806e007465a8f29027a012e3078f2a807719bc06b8037003a00ea023c1351e5500de013800b18e200860068037004e002c0108d950d36007422989b501e601f465e85131086004455b8061196e3e243b34037804e00da020c041008e33140988f52808f043409f8cc880833d3c66181391e9500de0058351001600346ca803705c2139c1414037801a36549f7801d17e5008600685dd0041008e2ee800c80430034005802706a200746ca80230a2600841e386a3003a)) (q (ReplayFast.packedGroup 5 0x2a200fc00b00621944000869500261fe400f8025009a1eac09192a88037001c00e800b002200b400d80a7009e01f4094803580b2334a00dc011005a00e400e800b003600ec0308cc300b201047a780f900a6186c8888f0d006a089c10e8edc8077004c0168039003a002c568807d00de330a00dc011001600dc02c8048800f002c05080070036270c4ea8a01002219140018655066614dc0288a22800f002c0508039003a00ec008807d000e00b401f8cc28077002c0508039003a0044016803b00fa330a01dc06f00750016002806c80a7001402a404f800a022a013c005004d0136002805c8097001402d402f800a00ba024c0050095011e002806280870014057403f800a193201ec005183100ee0028bbc806f00143534031800a026a016c005076d00ae002803c805300144fc4025800a2b2a010c0050145005e0028016803f001456c401b800a283200cc0051379004e000820b068a3cd453e87fb0c5a1d52006c5810bad001e0028be88007008c00680010006006c0008023006619bc00e80070142287c00c80488007000c5118087151e4b842a580131809005600e80188027288c04a85730126004c05a8be8800700140018a23010e2fa41a28c05012a19bc00e80148007000c00dc00501220254337801d01423e243a8864d01460054025400380860234002813b0cde000a002c0070065000e1998a1f068a190c0818005251e313c02f829f00ee000c2b0805909f9001602480910be62f347ca800500a602c49768996801b0004011866f1386028402c8033003a001c00a8ada80030044000800b001a006c03a807d0066001c337809300b226f44e080a700c200c4020804b0106277c31c933e803716b42fd800b0f2e024402c83e1003617a42f6861f0c7218ec2c881d7003e1f9413180d90e060b92006c5fb0b5a0004005800d0022016401d82c30cde008404d805b19921d44029402180b20b0c010800f0cde01840948cd31fea08e2006c00b00b20004006801d004300cc33780a7000e332409489bc801b0074008800b00b20004006800f810200cc33780071546005456c400d801a07b4005809300b200040f7800f006619bc0038a2f002a289c042400f8b5a17ec816821d0066001c4c9927323ca496c172805b26c20184012400d801a002c2d68c5f0126016400e80330cde001c939801124c600940458040801b002c00e80590b5a003c110821d043e079400680d70399007e048809307c2445430f809d07b5006e1ef8d07019d005e0108944801f32042d98c8c8003003c02c8011012200cc003803d01260074174866f002e029c05781290096011c7ca80010112) (q (ReplayFast.packedGroup 3 0x4a401180050022003c044807900864f9c32880010f090016008801d0016029c027812900fa00d40168099014a00f409080591889000e0118007000a000c04c80208007002c00380050142004404c800f1386275448a80030caa12ea002c0050066002c00680a70ca2000405480990ffe24143a583610012027a007c03900290036008801d0016004c0068059001d00360058061001a01f4094804502960264052400d8b02004c000865100161a5404c87f90ff602ac3d587b900e63a1c2cf4005801600c4008809900960014023801700020032003c00b000e006c008801f005e006401b80290b02195c00081d52086) (ReplayFast.packedGroup 0 0x3007200ac00280110252000404c802d004e01647a740018056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32658 : (runProg 6 (evenMask 217) (s32658,get4 s32658 0) p32658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h48 h63 h64 h76 h80 h84 h90 h93 h94 h100 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3903 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R Z5143 u84 84),Z909,Z909⟩,⟨Z1893,(R Z5826 u109 109),Z1893,Z1893⟩,⟨(R (R Z2848 u53 53) u56 56),Z7216,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4395 u48 48) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5278 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z6793,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3120 u122 122),(R Z7461 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4904 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1374,(R Z5515 u93 93),Z1374,Z1374⟩,⟨(R u12 Z2251 12),Z6895,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3501,(R Z7688 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z656,(R Z5014 u48 48),Z656,Z656⟩,⟨(R u1 Z1675 1),(R Z5653 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7063,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4096 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5176 u48 48) u84 84),Z969,Z969⟩,⟨Z1957,Z6719,Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z7260,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z268,(R Z4477 u100 100),Z268,Z268⟩,⟨Z1184,(R (R Z5424 u48 48) u93 93),Z1184,Z1184⟩,⟨Z2166,Z6814,Z2166,Z2166⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7503,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4926,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u90 Z1433 90),(R (R Z5544 u48 48) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2308,Z6928,Z2308,Z2308⟩,⟨Z3545,Z7723,Z3545,Z3545⟩⟩,⟨⟨Z705,(R (R Z5059 u84 84) u93 93),Z705,Z705⟩,⟨Z1729,(R Z5678 u100 100),Z1729,Z1729⟩,⟨Z2585,(R Z7097 u28 28),Z2585,Z2585⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4160 u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5226 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6742,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7300 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4525 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R (R Z5446 u100 100) u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2200,(R Z6847 u28 28),Z2200,Z2200⟩,⟨Z3373,Z7561,Z3373,Z3373⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4967 u93 93) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1554,(R Z5589 u100 100),Z1554,Z1554⟩,⟨(R u126 Z2390 126),Z6983,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3614,(R Z7753 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z751 71),(R Z5096 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u100 100),(R Z5718 u48 48),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2643 116),Z7137,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3817⟩⟩,⟨⟨⟨Z87,Z4231,Z87,Z87⟩,⟨Z1102,(R Z5248 u100 100),Z1102,Z1102⟩,⟨Z2030,(R Z6764 u80 80),Z2030,Z2030⟩,⟨(R u121 Z3058 121),(R Z7415 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5479,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2228,Z6874,Z2228,Z2228⟩,⟨Z3443,Z7600,Z3443,Z3443⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4989,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5611,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),Z7031,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3651,Z7799,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5119 u84 84) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5766 u109 109),Z1817,Z1817⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7163,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4067 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z919,(R (R Z5150 u48 48) u84 84),Z919,Z919⟩,⟨(R u117 Z1903 117),(R Z5845 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2858 120),Z7224,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4422 u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R Z5292 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6797,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3193 62),(R Z7467 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4909 u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5522 u93 93) u100 100),Z1379,Z1379⟩,⟨(R u12 Z2258 12),Z6900,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3508,(R Z7694 u28 28),Z3508,Z3508⟩⟩,⟨⟨Z675,(R Z5021 u109 109),Z675,Z675⟩,⟨(R u65 Z1695 65),(R Z5657 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5209,Z982,Z982⟩,⟨Z1965,Z6727,Z1965,Z1965⟩,⟨(R u57 Z2941 57),Z7268,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R (R Z4486 u48 48) u100 100),Z287,Z287⟩,⟨Z1199,(R Z5431 u100 100),Z1199,Z1199⟩,⟨Z2175,Z6830,Z2175,Z2175⟩,⟨Z3322,Z7515,Z3322,Z3322⟩⟩,⟨⟨(R u90 Z483 90),Z4931,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1469 u61 61),(R (R Z5552 u48 48) u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2319 u61 61),(R Z6939 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z5063 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R (R Z5685 u100 100) u109 109),Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z7102,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5230 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6747,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4535,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),(R Z5452 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,Z6852,Z2209,Z2209⟩,⟨Z3382,Z7581,Z3382,Z3382⟩⟩,⟨⟨Z545,(R (R Z4971 u93 93) u109 109),Z545,Z545⟩,⟨(R u63 Z1571 63),(R Z5593 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2396 u109 109),(R Z6992 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3618,(R Z7765 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z772,(R (R (R Z5103 u84 84) u93 93) u100 100),Z772,Z772⟩,⟨Z1773,(R Z5730 u109 109),Z1773,Z1773⟩,⟨(R u116 Z2647 116),Z7142,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4330,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5252 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6780 u80 80),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3071,(R Z7440 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4627 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5488 u48 48),Z1341,Z1341⟩,⟨Z2235,Z6880,Z2235,Z2235⟩,⟨Z3451,Z7607,Z3451,Z3451⟩⟩,⟨⟨Z615,(R (R Z4994 u100 100) u109 109),Z615,Z615⟩,⟨Z1637,(R Z5618 u48 48),Z1637,Z1637⟩,⟨Z2485,Z7042,Z2485,Z2485⟩,⟨Z3658,Z7812,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z856 65),(R Z5125 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5774,Z1823,Z1823⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7191 u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4074 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5159 u84 84),Z940,Z940⟩,⟨Z1928,(R (R Z6309 u28 28) u80 80),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7248 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6802,Z2151,Z2151⟩,⟨(R u63 Z3231 63),(R Z7479 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4914 u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5526 u93 93) u100 100),Z1389,Z1389⟩,⟨Z2274,Z6908,Z2274,Z2274⟩,⟨Z3519,Z7700,Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z5030 u109 109),Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R Z5664 u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7077 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4135 u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5214 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1974 u118 118),(R Z6733 u80 80),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7274,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z293,(R Z4491 u100 100),Z293,Z293⟩,⟨(R Z1207 u56 56),(R Z5435 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2185 u122 122),Z6835,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3337,Z7532,Z3337,Z3337⟩⟩,⟨⟨(R Z488 u76 76),(R Z4954 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1473 u61 61),(R (R Z5564 u93 93) u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2354 62),Z6950,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,(R Z7741 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R Z5067 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5693 u100 100),Z1756,Z1756⟩,⟨Z2629,Z7119,Z2629,Z2629⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,Z5237,Z1089,Z1089⟩,⟨(R u71 Z2012 71),Z6753,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7363,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5458,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2219,Z6858,Z2219,Z2219⟩,⟨Z3388,(R Z7590 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z551 12),(R Z4979 u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5600 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2417 63),Z7001,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3633,Z7777,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1790,Z5738,Z1790,Z1790⟩,⟨Z2652,Z7148,Z2652,Z2652⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4346,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5260 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2071,(R Z6784 u80 80),Z2071,Z2071⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7447 u28 28) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4654 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z5497,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2239,Z6887,Z2239,Z2239⟩,⟨Z3458,Z7619,Z3458,Z3458⟩⟩,⟨⟨(R Z646 u93 93),(R Z5000 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5627 u109 109),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2497,Z7046,Z2497,Z2497⟩,⟨Z3668,Z7827,Z3668,Z3668⟩⟩,⟨⟨Z880,(R (R (R Z5130 u84 84) u100 100) u109 109),Z880,Z880⟩,⟨Z1831,(R Z5794 u109 109),Z1831,Z1831⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7195 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4091 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5166 u84 84) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,Z6715,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7253 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5420 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2161,Z6809,Z2161,Z2161⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4922,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5534 u93 93) u109 109),Z1393,Z1393⟩,⟨(R Z2291 u76 76),Z6923,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3528,Z7708,Z3528,Z3528⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5040 u48 48),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1723,(R Z5670 u100 100),Z1723,Z1723⟩,⟨Z2579,Z7084,Z2579,Z2579⟩,Z3738⟩⟩,⟨⟨⟨Z35,(R Z4151 u84 84),Z35,Z35⟩,⟨(R Z1049 u53 53),(R Z5222 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1981 7),(R Z6738 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z7287,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z298,(R Z4508 u100 100),Z298,Z298⟩,⟨(R u120 Z1217 120),Z5441,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2189,(R Z6841 u28 28),Z2189,Z2189⟩,⟨Z3352,Z7542,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z503 12),(R Z4959 u48 48),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1515 62),(R Z5575 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2367 62),Z6962,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3595,(R Z7747 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5090 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u100 100),(R Z5710 u48 48),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2637 u52 52),(R Z7128 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1097,Z5241,Z1097,Z1097⟩,⟨(R u71 Z2019 71),Z6757,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),(R Z7400 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4590 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),Z5467,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2223,Z6864,Z2223,Z2223⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z559 12),(R Z4983 u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5606,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7006,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3644,Z7791,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5115 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u100 100),(R Z5754 u48 48),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,Z3860⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4383 u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),(R Z5269 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨(R u116 Z3114 116),(R Z7453 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4668 u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5511 u93 93),Z1369,Z1369⟩,⟨Z2244,(R Z6891 u28 28),Z2244,Z2244⟩,⟨Z3491,Z7634,Z3491,Z3491⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5636 u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u80 80),(R Z7058 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3677⟩,⟨⟨(R u90 Z895 90),(R Z5138 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1842 u52 52),(R (R Z5817 u48 48) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2795 u53 53) u56 56),Z7203,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3939,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R Z5146 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1894 u53 53),(R Z5830 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7217 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4396 u48 48) u93 93),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5285 u48 48) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z6794,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z3188 62),(R Z7463 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z387,(R Z4906 u84 84),Z387,Z387⟩,⟨Z1375,(R Z5516 u93 93),Z1375,Z1375⟩,⟨(R u12 Z2252 12),Z6896,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3503,(R Z7689 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z657,Z5015,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5654 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7064,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,(R Z5178 u84 84),Z971,Z971⟩,⟨Z1959,Z6720,Z1959,Z1959⟩,⟨(R u57 Z2936 57),Z7261,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z269,(R Z4478 u100 100),Z269,Z269⟩,⟨Z1187,(R Z5425 u93 93),Z1187,Z1187⟩,⟨Z2169,Z6815,Z2169,Z2169⟩,⟨(R u126 Z3306 126),Z7508,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z465 u26 26),Z4927,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5545 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2310,(R (R Z6936 u28 28) u80 80),Z2310,Z2310⟩,⟨Z3547,Z7727,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R (R (R Z5680 u48 48) u100 100) u109 109),Z1734,Z1734⟩,⟨(R Z2586 u52 52),Z7098,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4162 u48 48) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5227 u93 93) u109 109),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6743,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7302 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4527 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R (R Z5447 u48 48) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,Z6848,Z2204,Z2204⟩,⟨Z3375,Z7563,Z3375,Z3375⟩⟩,⟨⟨(R Z541 u76 76),(R Z4968 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1557 63),(R (R Z5590 u100 100) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 Z2391 126),Z6985,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3615,(R Z7754 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z761,(R Z5097 u84 84),Z761,Z761⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u116 Z2644 116),Z7138,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4316 u93 93),Z88,Z88⟩,⟨Z1103,(R Z5249 u100 100),Z1103,Z1103⟩,⟨(R Z2052 u48 48),Z6770,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3059 121),(R Z7419 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4615,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5481 u48 48) u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2230,Z6875,Z2230,Z2230⟩,⟨Z3446,Z7601,Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4991 u100 100),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1630 u64 64),Z5612,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7033,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3653,Z7800,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5120 u48 48) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5768 u48 48),Z1819,Z1819⟩,⟨(R u117 Z2757 117),Z7166,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4068 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨(R Z1919 u109 109),Z5855,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2863 117),Z7227,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z194,(R Z4424 u100 100),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5293 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7469 u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4910 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1384,(R (R Z5523 u93 93) u100 100),Z1384,Z1384⟩,⟨(R u12 Z2262 12),Z6903,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3509,(R Z7696 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z676,Z5023,Z676,Z676⟩,⟨(R u65 Z1698 65),(R Z5658 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7073 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5210 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,Z6728,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z7269,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,(R (R Z4488 u48 48) u100 100),Z288,Z288⟩,⟨Z1203,Z5432,Z1203,Z1203⟩,⟨Z2177,Z6831,Z2177,Z2177⟩,⟨Z3326,Z7518,Z3326,Z3326⟩⟩,⟨⟨Z484,Z4935,Z484,Z484⟩,⟨(R Z1470 u61 61),(R Z5553 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2320 u61 61),(R Z6941 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3574,(R Z7736 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R Z5064 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R (R Z5687 u48 48) u100 100),Z1744,Z1744⟩,⟨(R (R Z2611 u118 118) u122 122),Z7103,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R Z5233 u93 93),Z1083,Z1083⟩,⟨(R u7 Z1997 7),(R Z6749 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R Z7343 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4554,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),Z5454,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,Z6853,Z2212,Z2212⟩,⟨Z3384,Z7584,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4972 u48 48) u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1574,(R Z5596 u100 100),Z1574,Z1574⟩,⟨Z2401,(R Z6993 u28 28),Z2401,Z2401⟩,⟨Z3619,Z7769,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5104 u84 84) u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1787,(R Z5732 u48 48),Z1787,Z1787⟩,⟨(R u116 Z2648 116),Z7145,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4334,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5253 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6781 u80 80),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7444 u28 28) u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4631 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z5489 u48 48),Z1355,Z1355⟩,⟨Z2236,Z6884,Z2236,Z2236⟩,⟨Z3452,Z7608,Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R Z4995 u48 48) u100 100),Z620,Z620⟩,⟨Z1650,Z5619,Z1650,Z1650⟩,⟨Z2486,(R Z7043 u28 28),Z2486,Z2486⟩,⟨Z3661,Z7814,Z3661,Z3661⟩⟩,⟨⟨Z859,(R (R Z5127 u84 84) u100 100),Z859,Z859⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7192 u28 28) u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4080,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R Z5160 u84 84),Z942,Z942⟩,⟨Z1931,(R Z6533 u28 28),Z1931,Z1931⟩,⟨(R u120 Z2912 120),(R Z7249 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6806,Z2157,Z2157⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7480 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4915 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5527 u93 93) u100 100),Z1390,Z1390⟩,⟨Z2280,Z6913,Z2280,Z2280⟩,⟨Z3521,Z7701,Z3521,Z3521⟩⟩,⟨⟨Z685,(R Z5034 u109 109),Z685,Z685⟩,⟨(R u65 Z1704 65),(R (R Z5665 u48 48) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7078 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4142 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5215 u48 48),Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z6734,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R Z4494 u100 100),Z294,Z294⟩,⟨(R Z1208 u56 56),(R Z5436 u48 48),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2186 u122 122),Z6838,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3339,Z7534,Z3339,Z3339⟩⟩,⟨⟨Z493,Z4955,Z493,Z493⟩,⟨(R u62 Z1504 62),(R (R Z5566 u48 48) u93 93),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),Z6955,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,(R Z7742 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R Z5071 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5696 u100 100),Z1757,Z1757⟩,⟨Z2632,Z7121,Z2632,Z2632⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4199 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1090,Z5238,Z1090,Z1090⟩,⟨(R u71 Z2013 71),(R Z6754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7365,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5462,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z6859,Z2220,Z2220⟩,⟨Z3390,(R Z7591 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z553 12),Z4980,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5601 u48 48),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2423 u48 48),Z7002,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3635,Z7778,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5109 u84 84) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1791,Z5741,Z1791,Z1791⟩,⟨Z2655,Z7151,Z2655,Z2655⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4350,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5261 u48 48),Z1129,Z1129⟩,⟨(R u120 Z2072 120),(R Z6785 u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u116 Z3102 116),(R (R Z7448 u28 28) u80 80),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4655 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5501,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2240,Z6888,Z2240,Z2240⟩,⟨Z3469,Z7623,Z3469,Z3469⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5002,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5630 u109 109),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2501,Z7048,Z2501,Z2501⟩,⟨Z3670,Z7829,Z3670,Z3670⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5131 u48 48) u84 84) u100 100),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1833,(R Z5796 u48 48),Z1833,Z1833⟩,⟨(R u62 Z2789 62),(R Z7197 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5170 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z6716 u80 80),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7254 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4448,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5421 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2162,Z6810,Z2162,Z2162⟩,⟨(R u126 Z3302 126),Z7494,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4923 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1421 90),(R (R Z5535 u48 48) u93 93),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6924,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3530,Z7713,Z3530,Z3530⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5042,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1724,(R (R Z5673 u48 48) u100 100),Z1724,Z1724⟩,⟨(R Z2581 u52 52),Z7086,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4154 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1056 117),(R (R Z5223 u93 93) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),Z6739,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4515,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z5443 u100 100),Z1222,Z1222⟩,⟨Z2194,(R Z6843 u28 28),Z2194,Z2194⟩,⟨Z3353,Z7547,Z3353,Z3353⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨(R u62 Z1516 62),(R Z5579 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2368 62),(R Z6972 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3596,(R Z7749 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z5091 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u100 100),Z5711,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2638 u52 52),(R Z7130 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,Z5242,Z1098,Z1098⟩,⟨(R u71 Z2021 71),Z6759,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z7407 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1322 90),Z5468,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2224,Z6865,Z2224,Z2224⟩,⟨Z3434,(R Z7596 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z561 12),(R Z4984 u48 48),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1606,Z5608,Z1606,Z1606⟩,⟨(R Z2449 u109 109),Z7012,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3645,Z7793,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R Z5116 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z5759,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7157,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4387 u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),(R Z5270 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z6789 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3115 116),(R Z7456 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4674,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,(R Z5512 u93 93),Z1370,Z1370⟩,⟨Z2245,Z6892,Z2245,Z2245⟩,⟨Z3493,Z7639,Z3493,Z3493⟩⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨(R u1 Z1666 1),Z5638,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u80 80),Z7059,(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3689⟩,⟨⟨(R u90 Z899 90),(R (R Z5140 u84 84) u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1843 u52 52),(R (R Z5818 u48 48) u109 109),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2825,Z7204,Z2825,Z2825⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3947 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R Z5148 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1897 u53 53),(R Z5838 u48 48),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7218,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4399 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1148 7),(R Z5286 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z7464 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4907 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5519 u93 93),Z1376,Z1376⟩,⟨Z2256,Z6897,Z2256,Z2256⟩,⟨Z3505,(R Z7690 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R Z5655 u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7069 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5185 u84 84),Z973,Z973⟩,⟨Z1961,(R Z6721 u28 28),Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z270,(R (R Z4482 u100 100) u109 109),Z270,Z270⟩,⟨Z1193,(R Z5426 u93 93),Z1193,Z1193⟩,⟨Z2171,Z6818,Z2171,Z2171⟩,⟨Z3318,(R Z7512 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z472 90),(R Z4929 u109 109),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1459,(R Z5546 u93 93),Z1459,Z1459⟩,⟨(R Z2316 u61 61),(R Z6937 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3548,Z7729,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5061 u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,(R (R Z5681 u100 100) u109 109),Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z7099,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4165 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R (R Z5228 u48 48) u93 93),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6744,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7303 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4529,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5448 u100 100),Z1235,Z1235⟩,⟨Z2206,Z6849,Z2206,Z2206⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z543 u76 76),(R Z4969 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1560 63),(R (R Z5591 u48 48) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2393 126),Z6988,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3616,(R Z7759 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z764 12),(R Z5100 u84 84),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1768,(R (R Z5725 u48 48) u109 109),Z1768,Z1768⟩,⟨(R u116 Z2645 116),Z7140,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5250 u100 100) u109 109),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z6775,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),(R Z7420 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4623 u48 48) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5482 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2233,Z6877,Z2233,Z2233⟩,⟨Z3447,Z7602,Z3447,Z3447⟩⟩,⟨⟨Z599,(R Z4992 u100 100),Z599,Z599⟩,⟨(R (R Z1631 u28 28) u64 64),Z5615,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2481,(R Z7038 u80 80),Z2481,Z2481⟩,⟨Z3654,Z7808,Z3654,Z3654⟩⟩,⟨⟨(R u65 Z853 65),(R Z5121 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z5769 u48 48),Z1820,Z1820⟩,⟨(R u117 Z2758 117),Z7167,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,(R Z5152 u84 84),Z932,Z932⟩,⟨Z1924,Z5957,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7239,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4427,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5296 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u109 109),Z6799,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 Z3202 126),(R Z7470 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4911 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1386,Z1386⟩,⟨Z2269,Z6905,Z2269,Z2269⟩,⟨Z3510,Z7697,Z3510,Z3510⟩⟩,⟨⟨Z677,Z5027,Z677,Z677⟩,⟨(R u65 Z1700 65),(R Z5661 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z7074 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4124 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5211,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1971 u118 118),Z6731,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),Z7271,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,(R Z4489 u100 100),Z290,Z290⟩,⟨(R Z1205 u56 56),Z5433,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2180,Z6832,Z2180,Z2180⟩,⟨Z3328,(R Z7522 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z485 90),(R Z4952 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1471 u61 61),(R (R (R Z5559 u48 48) u93 93) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2321 u61 61),(R Z6942 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3575,(R Z7737 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5065 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R Z5688 u48 48) u100 100),Z1746,Z1746⟩,⟨Z2613,Z7106,Z2613,Z2613⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1086,(R Z5235 u100 100),Z1086,Z1086⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R Z7357 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4559 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5456 u109 109),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2216,Z6855,Z2216,Z2216⟩,⟨Z3385,(R Z7588 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z548 12),(R Z4973 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1585,Z5598,Z1585,Z1585⟩,⟨(R u63 Z2413 63),(R Z6994 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3620,Z7771,Z3620,Z3620⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5105 u84 84) u93 93),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1788,(R Z5733 u48 48),Z1788,Z1788⟩,⟨(R u116 Z2649 116),Z7146,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5256 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u120 Z2064 120),(R Z6782 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7445 u28 28) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4643 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z5492 u48 48),Z1358,Z1358⟩,⟨Z2237,Z6885,Z2237,Z2237⟩,⟨Z3454,Z7613,Z3454,Z3454⟩⟩,⟨⟨Z621,(R Z4996 u100 100),Z621,Z621⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5625 u48 48) u109 109),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2488,Z7044,Z2488,Z2488⟩,⟨Z3663,Z7823,Z3663,Z3663⟩⟩,⟨⟨Z864,(R (R Z5128 u84 84) u100 100),Z864,Z864⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7193 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4083,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5163 u84 84),Z943,Z943⟩,⟨Z1937,Z6713,Z1937,Z1937⟩,⟨(R u120 Z2913 120),(R Z7250 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4442 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5418 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6807,Z2159,Z2159⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7483 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4916 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5530 u93 93) u100 100),Z1391,Z1391⟩,⟨(R Z2289 u100 100),Z6920,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3524,Z7705,Z3524,Z3524⟩⟩,⟨⟨Z696,(R Z5036 u48 48),Z696,Z696⟩,⟨Z1706,(R Z5666 u100 100),Z1706,Z1706⟩,⟨Z2560,(R Z7079 u80 80),Z2560,Z2560⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4143 u84 84) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5216,Z1044,Z1044⟩,⟨(R Z1976 u118 118),Z6735,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),Z7283,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R Z4495 u100 100),Z295,Z295⟩,⟨Z1210,Z5437,Z1210,Z1210⟩,⟨(R Z2187 u122 122),(R Z6839 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3341,Z7535,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z496 12),Z4956,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u62 Z1509 62),(R (R Z5567 u48 48) u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2358 62),Z6960,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,(R Z7743 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5088 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5700 u100 100),Z1758,Z1758⟩,⟨Z2633,Z7123,Z2633,Z2633⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,(R Z5239 u109 109),Z1092,Z1092⟩,⟨(R u71 Z2016 71),Z6755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7366,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4571,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5465 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2221,Z6860,Z2221,Z2221⟩,⟨Z3417,(R Z7592 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u12 Z555 12),Z4981,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5602,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2432,Z7004,Z2432,Z2432⟩,⟨Z3641,Z7779,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5110 u84 84) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1805,Z5745,Z1805,Z1805⟩,⟨Z2656,Z7152,Z2656,Z2656⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4371 u93 93),Z141,Z141⟩,⟨(R u7 Z1132 7),Z5263,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2076 120),(R Z6786 u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u116 Z3105 116),(R (R Z7449 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4666 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R (R Z5509 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5004 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5632 u48 48),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2502 u80 80),Z7049,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3672⟩,⟨⟨Z887,(R (R Z5132 u84 84) u100 100),Z887,Z887⟩,⟨Z1836,(R Z5800 u48 48),Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R Z7198 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4094 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z5172 u48 48) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,Z6717,Z1952,Z1952⟩,⟨(R u120 Z2924 120),Z7257,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z247,Z4463,Z247,Z247⟩,⟨Z1177,(R Z5422 u93 93),Z1177,Z1177⟩,⟨Z2163,Z6811,Z2163,Z2163⟩,⟨(R u126 Z3303 126),Z7497,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,Z4924,Z436,Z436⟩,⟨(R u90 Z1424 90),(R Z5536 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6925,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨(R Z703 u94 94),Z5045,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,(R Z5674 u100 100),Z1726,Z1726⟩,⟨(R Z2582 u52 52),Z7088,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4157 u84 84) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),(R Z5224 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),Z6740,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7298 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4523 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R Z5444 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,⟨Z3359,Z7548,Z3359,Z3359⟩⟩,⟨⟨Z535,Z4964,Z535,Z535⟩,⟨(R u62 Z1520 62),(R Z5587 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z6973,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z748 71),(R Z5092 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u100 100),Z5712,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2640 116),(R Z7132 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4223 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z5245,Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z6760,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),(R Z7412 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4595 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1328 90),(R Z5474 u48 48),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2225,Z6866,Z2225,Z2225⟩,⟨Z3437,Z7597,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z564 12),Z4985,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1614,(R Z5609 u109 109),Z1614,Z1614⟩,⟨(R (R Z2450 u109 109) u127 127),Z7018,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3647,Z7795,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R Z5117 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u100 100),(R (R Z5761 u48 48) u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7158,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4391 u93 93) u109 109),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),Z5271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6790 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3116,(R Z7457 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z367 71),Z4686,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1372,(R (R Z5513 u93 93) u109 109),Z1372,Z1372⟩,⟨(R u12 Z2246 12),Z6893,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3498,(R Z7643 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨(R u1 Z1672 1),Z5641,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u80 80),Z7060,(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3690⟩,⟨⟨(R u90 Z907 90),(R (R Z5141 u48 48) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1844 u52 52),(R (R Z5821 u48 48) u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z2842 63),Z7206,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R (R Z5149 u84 84) u109 109),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5841 u48 48),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7223,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4415 u93 93),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1149 7),(R Z5290 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z6796 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3192 62),(R Z7465 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R (R Z5521 u93 93) u100 100),Z1377,Z1377⟩,⟨(R u12 Z2257 12),Z6898,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3506,(R Z7693 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z667,Z5019,Z667,Z667⟩,⟨(R u65 Z1694 65),(R (R Z5656 u48 48) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R Z7071 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z5208 u93 93),Z976,Z976⟩,⟨Z1963,Z6724,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z271,(R (R Z4485 u48 48) u100 100),Z271,Z271⟩,⟨Z1196,(R Z5429 u93 93),Z1196,Z1196⟩,⟨Z2173,(R Z6829 u28 28),Z2173,Z2173⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),(R Z4930 u48 48),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1461,(R Z5549 u93 93),Z1461,Z1461⟩,⟨(R Z2318 u61 61),(R Z6938 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3550,(R Z7733 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z713 7),(R Z5062 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1736,(R (R Z5682 u100 100) u109 109),Z1736,Z1736⟩,⟨(R u116 Z2590 116),Z7100,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4166 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1080,(R Z5229 u93 93),Z1080,Z1080⟩,⟨(R u7 Z1995 7),Z6745,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z7310 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4531,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5449 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6851,Z2207,Z2207⟩,⟨Z3380,(R Z7578 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z544 u76 76),(R Z4970 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u63 Z1566 63),(R Z5592 u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),Z6991,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3617,(R Z7763 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5102 u84 84) u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1771,(R Z5726 u109 109),Z1771,Z1771⟩,⟨(R u116 Z2646 116),Z7141,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4324 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5251 u48 48) u100 100),Z1114,Z1114⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6779 u80 80),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R Z3069 u127 127),(R (R Z7434 u28 28) u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4624 u48 48) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5486 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2234,Z6878,Z2234,Z2234⟩,⟨Z3449,Z7605,Z3449,Z3449⟩⟩,⟨⟨Z609,(R Z4993 u100 100),Z609,Z609⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5617 u109 109),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2482,Z7040,Z2482,Z2482⟩,⟨Z3656,Z7809,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z854 65),(R Z5122 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5772 u48 48),Z1822,Z1822⟩,⟨(R u117 Z2761 117),(R Z7189 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4072,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5155 u84 84),Z938,Z938⟩,⟨Z1925,Z6057,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7244,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4431,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5298,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6801,Z2136,Z2136⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7471 u80 80),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4913 u84 84) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R (R Z5525 u48 48) u93 93) u100 100),Z1388,Z1388⟩,⟨Z2271,Z6906,Z2271,Z2271⟩,⟨Z3512,Z7698,Z3512,Z3512⟩⟩,⟨⟨Z678,(R (R Z5029 u48 48) u109 109),Z678,Z678⟩,⟨(R u65 Z1701 65),(R Z5663 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z7075 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4131 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5212,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1973 u118 118),Z6732,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z7273,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z291,(R Z4490 u100 100),Z291,Z291⟩,⟨(R Z1206 u56 56),Z5434,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2183 u122 122),Z6834,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3333,Z7531,Z3333,Z3333⟩⟩,⟨⟨(R u90 Z486 90),Z4953,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1472 u61 61),(R (R Z5560 u93 93) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2348,(R Z6949 u28 28),Z2348,Z2348⟩,⟨Z3577,(R Z7740 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5066 u48 48) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5691 u48 48) u100 100),Z1755,Z1755⟩,⟨Z2626,Z7107,Z2626,Z2626⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4181 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5236,Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6751,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),(R Z7359 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4562 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5457 u48 48),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,⟨Z3386,(R Z7589 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z550 12),(R Z4977 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1600 u93 93),Z5599,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2415 63),(R Z6995 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3632,Z7772,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R Z5736 u48 48),Z1789,Z1789⟩,⟨Z2651,Z7147,Z2651,Z2651⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4343 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5258,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u120 Z2070 120),(R (R Z6783 u28 28) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7446 u28 28) u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4650 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,Z5494,Z1361,Z1361⟩,⟨Z2238,(R Z6886 u80 80),Z2238,Z2238⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨Z625,(R Z4997 u100 100),Z625,Z625⟩,⟨(R Z1654 u94 94),(R Z5626 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2491,Z7045,Z2491,Z2491⟩,⟨Z3665,Z7824,Z3665,Z3665⟩⟩,⟨⟨Z877,(R (R Z5129 u84 84) u100 100),Z877,Z877⟩,⟨Z1829,(R (R Z5789 u48 48) u109 109),Z1829,Z1829⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7194 u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R (R Z5165 u48 48) u84 84) u109 109),Z958,Z958⟩,⟨Z1949,Z6714,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7252 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4443 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2160,(R Z6808 u28 28),Z2160,Z2160⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7485 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4919 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5532 u93 93),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6922 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3525,Z7707,Z3525,Z3525⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5037 u48 48),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R Z5667 u100 100),Z1712,Z1712⟩,⟨Z2566,Z7083,Z2566,Z2566⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4150 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),Z5220,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1977,Z6737,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7284,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,(R Z4506 u100 100),Z296,Z296⟩,⟨(R u120 Z1212 120),Z5438,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u122 122),(R Z6840 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3351,Z7536,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z499 12),(R Z4958 u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 Z1510 62),(R (R Z5570 u48 48) u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2365 62),(R Z6961 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7744 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z5089 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u100 100),(R Z5709 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u52 52),Z7124,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4208 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z5240 u48 48),Z1095,Z1095⟩,⟨(R u71 Z2018 71),Z6756,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z7398 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R Z5466 u48 48),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2222,Z6862,Z2222,Z2222⟩,⟨Z3425,(R Z7593 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z557 12),Z4982,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1604 u127 127),Z5603,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z7005,Z2434,Z2434⟩,⟨Z3642,Z7787,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5113 u84 84) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1808,(R Z5753 u109 109),Z1808,Z1808⟩,⟨Z2657,Z7153,Z2657,Z2657⟩,Z3859⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4376 u93 93) u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),Z5266,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),(R Z6787 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u116 Z3106 116),(R (R Z7450 u28 28) u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4667 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1366 u28 28),(R Z5510 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,⟨Z3489,(R Z7633 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5005 u48 48),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1659,(R Z5633 u48 48),Z1659,Z1659⟩,⟨(R Z2503 u80 80),Z7050,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3675⟩,⟨⟨(R Z888 u26 26),(R (R Z5136 u84 84) u100 100),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1839 u52 52),Z5805,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 Z2792 62),(R Z7199 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4095 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z5173 u48 48) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,Z6718,Z1955,Z1955⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7258,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z267,(R Z4474 u100 100),Z267,Z267⟩,⟨Z1182,(R (R Z5423 u93 93) u109 109),Z1182,Z1182⟩,⟨Z2164,Z6813,Z2164,Z2164⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z440,(R Z4925 u100 100),Z440,Z440⟩,⟨Z1427,(R Z5540 u93 93),Z1427,Z1427⟩,⟨(R (R Z2294 u76 76) u100 100),Z6927,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3534,Z7719,Z3534,Z3534⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5049,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1728,(R Z5675 u100 100),Z1728,Z1728⟩,⟨(R Z2584 u52 52),Z7090,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4159 u84 84) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z5225 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z6741,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7299 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R Z5445 u100 100),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,⟨Z3372,Z7557,Z3372,Z3372⟩⟩,⟨⟨Z538,(R Z4966 u93 93),Z538,Z538⟩,⟨Z1553,(R Z5588 u100 100),Z1553,Z1553⟩,⟨(R u126 Z2388 126),Z6978,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5094 u84 84) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5715,Z1763,Z1763⟩,⟨(R u116 Z2642 116),(R Z7133 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4227 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R Z5247 u100 100),Z1101,Z1101⟩,⟨(R u71 Z2023 71),Z6761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R Z7413 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5475,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2226,Z6870,Z2226,Z2226⟩,⟨Z3439,Z7598,Z3439,Z3439⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4986,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5610 u48 48),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7027,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3649,Z7798,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z847 65),(R Z5118 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u100 100),(R Z5762 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7159,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨Z164,(R (R Z4393 u48 48) u93 93),Z164,Z164⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z6792 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3117 116),(R Z7458 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4703,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R (R Z5514 u48 48) u93 93),Z1373,Z1373⟩,⟨Z2250,Z6894,Z2250,Z2250⟩,⟨Z3500,Z7656,Z3500,Z3500⟩⟩,⟨⟨Z655,(R Z5013 u109 109),Z655,Z655⟩,⟨(R u1 Z1674 1),Z5645,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7061,Z2507,Z2507⟩,Z3691⟩,⟨⟨(R u90 Z908 90),(R Z5142 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1871,(R Z5823 u109 109),Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z7211,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32658 ok32658)
