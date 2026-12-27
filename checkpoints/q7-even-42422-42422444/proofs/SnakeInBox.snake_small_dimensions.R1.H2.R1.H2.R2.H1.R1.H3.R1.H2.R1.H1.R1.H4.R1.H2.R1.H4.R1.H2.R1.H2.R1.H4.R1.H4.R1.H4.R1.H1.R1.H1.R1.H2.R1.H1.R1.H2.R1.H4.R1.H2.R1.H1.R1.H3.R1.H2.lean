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
private def s22082 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94566053412904) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 999903583229689918) (lf 1728595) (lf 1728595)) (lf 3424567)) (node (node (lf 1155211) (lf 954857685714108460) (lf 1155211) (lf 1155211)) (node (lf 11289668611578869858322) (lf 909828289194442764) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1810525) (lf 3359091)) (node (node (lf 1220629) (lf 116555078336570) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702576) (lf 7010510428015306260502) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1957999) (lf 15032860679)) (node (node (lf 2214846491) (lf 123159530127444) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 118759604551712) (lf 1663051) (lf 1663051)) (lf 2105537) (lf 7084324429206577840156))) (node (node (node (lf 1335431) (lf 123158993141800) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 7453340364479616499720) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 8191264204709729747014) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 918834384642457654) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 7969669061156398088212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6376087631) (lf 3391869)) (node (node (lf 118209782210711) (lf 7822338327135587500096) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 7453376400973216923670) (lf 15235326147) (lf 15235326147)) (lf 140753461969072) (lf 105562445217856)) (node (node (lf 999903581552459926) (lf 15033204826) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928551661581) (lf 7010555471708161441828) (lf 59928551661581) (lf 59928551661581)) (lf 3326217) (lf 864776894657544220))) (node (node (node (lf 4630618117) (lf 819749694074175532) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 828743704692031500) (lf 7449600047) (lf 7449600047)) (lf 119311441748119) (lf 3211601)) (node (node (lf 1695903) (lf 918834387595395126) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 909828289731313684) (lf 12886417590) (lf 12886417590)) (lf 1153045214564909264) (lf 85770967138332)) (node (node (lf 1261056276323024916) (lf 105559827890240) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14295801989) (lf 828755800259641370) (lf 14295801989) (lf 14295801989)) (lf 135255098540210) (lf 117657073139798)) (node (node (lf 11476967587) (lf 5534689829625983565832) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 972878685722574886) (lf 5436465227) (lf 5436465227)) (lf 3277083) (lf 864776898415689756))) (node (node (node (lf 188423) (lf 7527136367765052981292) (lf 188423) (lf 188423)) (node (lf 26941055115281) (lf 6272586616372495335436) (lf 26941055115281) (lf 26941055115281)) (lf 1777753) (lf 3490139)) (node (node (lf 14026940557) (lf 954868679756480570) (lf 14026940557) (lf 14026940557)) (node (lf 4362592315) (lf 101165136347158) (lf 4362592315) (lf 4362592315)) (lf 65427854647335) (lf 9060532264)) (node (node (lf 1286173) (lf 963882477289128012) (lf 1286173) (lf 1286173)) (node (lf 13356277897) (lf 909817289648668704) (lf 13356277897) (lf 13356277897)) (lf 1693419988264583256) (lf 15033491576)) (node (node (lf 56628540153895) (lf 7969669054559328321544) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972615) (lf 7453376411968333201450) (lf 14966972615) (lf 14966972615)) (lf 3195179) (lf 963856090218020892)))) (node (node (node (node (lf 286731) (lf 105557411708968) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 7674593206973476683784) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 936859785516154954) (lf 14430150867) (lf 14430150867)) (lf 3440955)) (node (node (lf 1155085) (lf 963864886311043116) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 7453367388276404027404) (lf 12282388643) (lf 12282388643)) (lf 6241820749) (lf 3506547)) (node (node (lf 10537312403) (lf 117654589980730) (lf 10537312403) (lf 10537312403)) (node (lf 106115691389105) (lf 7969741119849947774998) (lf 106115691389105) (lf 106115691389105)) (lf 1958095) (lf 9060515898)) (node (node (lf 2080595991) (lf 123159530225748) (lf 2080595991) (lf 2080595991)) (node (lf 13893214411) (lf 909834881834975264) (lf 13893214411) (lf 13893214411)) (lf 3195139) (lf 1008900885000323100))) (node (node (node (lf 1597579) (lf 116554273030184) (lf 1597579) (lf 1597579)) (node (lf 95119165653132) (lf 7674737322161552801800) (lf 95119165653132) (lf 95119165653132)) (node (lf 990910679573217428) (lf 8781650089261079969866) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211591)) (node (node (lf 1187979) (lf 100063611666486) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 792714901499150356) (lf 101717107859607) (lf 101717107859607)) (lf 123710025162911) (lf 3506557)) (node (node (lf 963870386419851398) (lf 918839885153534016) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8338874188302428700867) (lf 7969903249436533407766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 974931) (lf 954875280248963148)) (node (node (lf 4362346525) (lf 8053882970) (lf 4362346525) (lf 4362346525)) (node (lf 121510062301387) (lf 909828290805055524) (lf 121510062301387) (lf 121510062301387)) (lf 3293453) (lf 85767947239452))) (node (node (node (lf 9463472261) (lf 1008906383632285740) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 7453151215494289850380) (lf 16040468655) (lf 16040468655)) (lf 135804250415255) (lf 3375445)) (node (node (lf 1140957193) (lf 954863184614424630) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455804051482) (lf 7453376399873705295892) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6778806339) (lf 954848891969896476)) (node (node (lf 1269787) (lf 123158188195904) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 972878684917268506) (lf 56630687948871) (lf 56630687948871)) (lf 2023543) (lf 9328951386)) (node (node (lf 12013854883) (lf 7453151213295266594824) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 7674701309857208188966) (lf 5302214727) (lf 5302214727)) (lf 3490077) (lf 1008918477186629660))) (node (node (node (lf 1237127) (lf 864785693166534700) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 909804095509102604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8120901717) (lf 3375461)) (node (node (lf 936845489248239752) (lf 105559827677242) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 96111964126363120197550110) (lf 909809593067241494) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040878283) (lf 94561892663307)) (node (node (lf 15944730714125) (lf 112157031874636) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564253833) (lf 882796790993436704) (lf 14564253833) (lf 14564253833)) (lf 958573) (lf 774704900767809564)) (node (node (lf 88859811120685952419553286) (lf 738665108095631368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1513254010252525584) (lf 855785096081817648) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3326251) (lf 85769960767516)))) (node (node (node (node (lf 548899) (lf 8053538856) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 828759097586614280) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 7453367415764194721854) (lf 14430134419) (lf 14430134419)) (lf 3277119)) (node (node (lf 81000834017446539126980612) (lf 94566053789740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12013838485) (lf 8191264172823892541452) (lf 12013838485) (lf 12013838485)) (lf 15101305037) (lf 3424633)) (node (node (lf 14295474325) (lf 6845841466) (lf 14295474325) (lf 14295474325)) (node (lf 140750441873584) (lf 7453277321781414592534) (lf 140750441873584) (lf 140750441873584)) (lf 1958065) (lf 918839886160166976)) (node (node (lf 6375596055) (lf 116556286443604) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 999910174259494944) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 819740897981153308))) (node (node (node (lf 7158066364012550996100) (lf 117655797940264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 8781559980984648679432) (lf 3288719399) (lf 3288719399)) (lf 1761367) (lf 3342663)) (node (node (lf 1695889) (lf 1008911881861595190) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 909808493555613716) (lf 135802505322647) (lf 135802505322647)) (lf 1008928926440472734) (lf 3408255)) (node (node (lf 5972877333) (lf 954868680830386240) (lf 5972877333) (lf 5972877333)) (node (lf 55531042086981) (lf 855768595756744730) (lf 55531042086981) (lf 55531042086981)) (lf 679987) (lf 123158993141771)) (node (node (lf 1335331) (lf 15033368678) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 828759099599880230) (lf 114912724033677) (lf 114912724033677)) (lf 3244303) (lf 85769960505372))) (node (node (node (lf 10000375941) (lf 918828887084318764) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 8781316788803793485836) (lf 12819226791) (lf 12819226791)) (lf 135804653068439) (lf 3490133)) (node (node (lf 2214731785) (lf 100063611928630) (lf 2214731785) (lf 2214731785)) (node (lf 4362575931) (lf 8781559987581718446100) (lf 4362575931) (lf 4362575931)) (lf 1859747) (lf 85770967646236)) (node (node (lf 85231410240267290920763402) (lf 954875277229064268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504854511622) (lf 7674755346455666966554) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 8121147447) (lf 8053800971)) (node (node (lf 1351717) (lf 6051207670890045292552) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 7969903258232626429990) (lf 7449731143) (lf 7449731143)) (lf 3227941) (lf 954848888949997596))) (node (node (node (lf 1140924421) (lf 7896125292435443646508) (lf 1140924421) (lf 1140924421)) (node (lf 12953460909) (lf 828753600296828940) (lf 12953460909) (lf 12953460909)) (lf 15101272277) (lf 3506533)) (node (node (lf 10134659219) (lf 112156226453562) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550638) (lf 6493992586751244533782) (lf 105565935550638) (lf 105565935550638)) (lf 15973761226) (lf 94566053412875)) (node (node (lf 86322065875085) (lf 123158993502284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1777861) (lf 972868784883023904) (lf 1777861) (lf 1777861)) (lf 1711431637323710524) (lf 954848888546983964)) (node (node (lf 100066766635142) (lf 882780298318970888) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712335) (lf 7453367408067613327408) (lf 1712335) (lf 1712335)) (lf 3178801) (lf 85768752889884)))) (node (node (node (node (lf 1204357) (lf 105561169854504) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8781442887394336833544) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632900) (lf 8191264200311683235902) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3408193)) (node (node (lf 112711552835717) (lf 94564845912108) (lf 112711552835717) (lf 112711552835717)) (node (lf 11946721428) (lf 828744804740546580) (lf 11946721428) (lf 11946721428)) (lf 14832738461) (lf 3539321)) (node (node (lf 5838659603) (lf 15033368634) (lf 5838659603) (lf 5838659603)) (node (lf 5033746499) (lf 972878684648833046) (lf 5033746499) (lf 5033746499)) (lf 2105553) (lf 123158188318784)) (node (node (lf 14966579355) (lf 123159664590934) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162629) (lf 7969741127546529169444) (lf 59928820162629) (lf 59928820162629)) (lf 3383707) (lf 819740900128636956))) (node (node (node (lf 2483101701) (lf 15033204776) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 6051198665889813790732) (lf 4228243499) (lf 4228243499)) (lf 65427317907527) (lf 3342667)) (node (node (lf 1302663) (lf 918834385582129206) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 828753600833699860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9445746397716005191888) (lf 9060024331)) (node (node (lf 2214764553) (lf 1008923977160769600) (lf 2214764553) (lf 2214764553)) (node (lf 14295802051) (lf 1071941381091754010) (lf 14295802051) (lf 14295802051)) (lf 2023603) (lf 116555078336523)) (node (node (lf 3422871587) (lf 5460866824533992112136) (lf 3422871587) (lf 3422871587)) (node (lf 990906280989769868) (lf 882806693175001126) (lf 990906280989769868) (lf 990906280989769868)) (lf 3227927) (lf 864776896402423836))) (node (node (node (lf 13221666949) (lf 123156845510700) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365801) (lf 7231799293808627335180) (lf 26941189365801) (lf 26941189365801)) (lf 9076798002144061571222) (lf 3539287)) (node (node (lf 5436088337) (lf 100062404050998) (lf 5436088337) (lf 5436088337)) (node (lf 4362575901) (lf 7305604289999667413014) (lf 4362575901) (lf 4362575901)) (lf 13134604253569890156580) (lf 116557292929064)) (node (node (lf 711654513434574986) (lf 954875279242330188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 963883583311200390) (lf 747687700647411744) (lf 963883583311200390) (lf 963883583311200390)) (lf 7986798647) (lf 15033524324)) (node (node (lf 11611185285) (lf 7231799291609604079624) (lf 11611185285) (lf 11611185285)) (node (lf 16040730831) (lf 855785095679164458) (lf 16040730831) (lf 16040730831)) (lf 3260711) (lf 954848890963263516))) (node (node (node (lf 106507) (lf 918828888829296684) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7010555458514021908492) (lf 1466419) (lf 1466419)) (lf 12765570287955625001034) (lf 3285391)) (node (node (lf 10403111059) (lf 112158239719482) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 7969732112650693017622) (lf 1581121) (lf 1581121)) (lf 130857051963562) (lf 105557411708939)) (node (node (lf 120956816408716) (lf 963886874530332756) (lf 120956816408716) (lf 120956816408716)) (node (lf 14564335753) (lf 891809487940616224) (lf 14564335753) (lf 14564335753)) (lf 210014640652382) (lf 85768752398364)) (node (node (lf 26940786663433) (lf 972852292208558088) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843409) (lf 8191264192615101841456) (lf 1843409) (lf 1843409)) (lf 3309873) (lf 918828887084204072))))) (node (node (node (node (node (lf 155653) (lf 918834384642424872) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 7010510420318724866056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 909834889216999492) (lf 5839167571) (lf 5839167571)) (lf 3522871)) (node (node (lf 1269899) (lf 954857685848326188) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 936849886958714892) (lf 1499315) (lf 1499315)) (lf 6241869909) (lf 3391859)) (node (node (lf 5704425491) (lf 116556286296122) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702560) (lf 7305658333195195957270) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7449927759) (lf 15033491514)) (node (node (lf 2214846487) (lf 116554944168020) (lf 2214846487) (lf 2214846487)) (node (lf 99739700883462732043010058) (lf 122058139484192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248821441) (lf 7527046286976412385308))) (node (node (node (lf 1597575) (lf 112156897542184) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 7453367386077380771848) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 7969930299621600002122) (lf 121510330785941) (lf 121510330785941)) (lf 3178821)) (node (node (lf 7527046286980775231620) (lf 100061598400566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 7010456383720266088468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6376087583) (lf 3416479)) (node (node (lf 819742003734659206) (lf 918839883140268096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13624729795) (lf 7674737329858134196246) (lf 13624729795) (lf 13624729795)) (lf 974965) (lf 105562176798784)) (node (node (lf 2214846493) (lf 15033221210) (lf 2214846493) (lf 2214846493)) (node (lf 100344827939107644646129676) (lf 7453277329477995986980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3178765) (lf 918820090991296540))) (node (node (node (lf 2483200005) (lf 7084369473998944649260) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 7010429357724455305228) (lf 11879702699) (lf 11879702699)) (lf 122610110881991) (lf 3244369)) (node (node (lf 1695919) (lf 1008922876978036790) (lf 1695919) (lf 1695919)) (node (lf 34638576115739) (lf 7453340371076686266388) (lf 34638576115739) (lf 34638576115739)) (lf 1153045214430691536) (lf 864776899422322716)) (node (node (lf 1261056275651919880) (lf 105561170067520) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 954875284410613892) (lf 7453250302382673575962) (lf 954875284410613892) (lf 954875284410613892)) (lf 991349) (lf 117656804851798)) (node (node (lf 12013838499) (lf 666607513789169672) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 999900283486847014) (lf 5436465223) (lf 5436465223)) (lf 3293467) (lf 7822338307344378200092))) (node (node (node (lf 319495) (lf 7822284272944942678060) (lf 319495) (lf 319495)) (node (lf 35737416572945) (lf 7010456379322219577356) (lf 35737416572945) (lf 35737416572945)) (lf 66526426882133) (lf 3539291)) (node (node (lf 11879456905) (lf 963875879145439290) (lf 11879456905) (lf 11879456905)) (node (lf 4362592311) (lf 855766396733489174) (lf 4362592311) (lf 4362592311)) (lf 13208400242012121219142) (lf 9328967720)) (node (node (lf 18143888236565) (lf 963882478497087564) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564335815) (lf 936838887815544864) (lf 14564335815) (lf 14564335815)) (lf 206716307161204) (lf 15033368587)) (node (node (lf 56628003266595) (lf 8781325793804024987656) (lf 56628003266595) (lf 56628003266595)) (node (lf 16040714439) (lf 7674755355251759988778) (lf 16040714439) (lf 16040714439)) (lf 3244331) (lf 123155772031004)))) (node (node (node (node (lf 548875) (lf 112155286781992) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 7969741112153366380552) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 972888582535184458) (lf 14295916739) (lf 14295916739)) (lf 3506491)) (node (node (lf 42334217805837) (lf 123156845772844) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 7453376395475658784780) (lf 12282388627) (lf 12282388627)) (lf 6241820701) (lf 3252619)) (node (node (lf 14295408787) (lf 117655797940282) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 8191102048734865047574) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1958063) (lf 6711361547)) (node (node (lf 4228112411) (lf 123159530373204) (lf 4228112411) (lf 4228112411)) (node (lf 13758980291) (lf 909835981346619424) (lf 13758980291) (lf 13758980291)) (lf 3227907) (lf 774704904525938716))) (node (node (node (lf 1335443) (lf 123159530078248) (lf 1335443) (lf 1335443)) (node (lf 96768634421388) (lf 7674755336560062316552) (lf 96768634421388) (lf 96768634421388)) (lf 972894631594852500) (lf 3227975)) (node (node (lf 1187975) (lf 7527136373262611120182) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 101165002129428) (lf 135802102669479) (lf 135802102669479)) (lf 123160269340878) (lf 3539325)) (node (node (lf 7896026205551422750854) (lf 7896161332227578953792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 8191264178321450680342) (lf 1613893) (lf 1613893)) (lf 974899) (lf 963882479503720524)) (node (node (lf 35736342732817) (lf 8053899354) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912724082829) (lf 7453340379872779288612) (lf 114912724082829) (lf 114912724082829)) (lf 3326221) (lf 123155771768860))) (node (node (node (lf 10000343173) (lf 819749696892747820) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 7674512144379207122956) (lf 11745452199) (lf 11745452199)) (lf 122609976631495) (lf 3391829)) (node (node (lf 2214731789) (lf 963870382527004726) (lf 2214731789) (lf 2214731789)) (node (lf 11584834534455803985946) (lf 7674755343157132083220) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6778806307) (lf 123155772399644)) (node (node (lf 50031738724379) (lf 105559962189888) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512300269574) (lf 999900282681540634) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 991351) (lf 6845841419)) (node (node (lf 15235080355) (lf 7674512142180183867400) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 7453367402570055188518) (lf 6375989323) (lf 6375989323)) (lf 3178785) (lf 918820092602056732))) (node (node (node (lf 1368199) (lf 864785693300752428) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681310224) (lf 936825693675978764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 123709622509781) (lf 3391845)) (node (node (lf 1204243) (lf 105559961894970) (lf 1204243) (lf 1204243)) (node (lf 106115691372719) (lf 936831191234117654) (lf 106115691372719) (lf 106115691372719)) (lf 16040878251) (lf 94564040146951)) (node (node (lf 18143888187405) (lf 112158239834188) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630345) (lf 891803990382395424) (lf 1630345) (lf 1630345)) (lf 893021) (lf 85765799608348)) (node (node (lf 88859811120685952352403462) (lf 747672307484590088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 184723389923344) (lf 909828291610361904) (lf 184723389923344) (lf 184723389923344)) (lf 3391789) (lf 123155772112924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918839882200645672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 7305703361494888349704) (lf 26941055131661) (lf 26941055131661)) (node (lf 963886882651390098) (lf 7453376422963449479230) (lf 963886882651390098) (lf 963886882651390098)) (lf 3309887)) (node (node (lf 112710479126669) (lf 123156845854764) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416491669) (lf 675621310113693716) (lf 12416491669) (lf 12416491669)) (lf 15101304989) (lf 3449251)) (node (node (lf 14295408773) (lf 8053801018) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 7969786155846221561878) (lf 1597507) (lf 1597507)) (lf 17248936145) (lf 918839882200645643)) (node (node (lf 6375858207) (lf 117655797973078) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 1071967769371164704) (lf 44535388921869) (lf 44535388921869)) (lf 3449251) (lf 7084369465202851627036))) (node (node (node (lf 1089541) (lf 15033122856) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 5534689831825006821388) (lf 4228259887) (lf 4228259887)) (lf 52232775721031) (lf 3162443)) (node (node (lf 1302667) (lf 864791190724673590) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 936830091722489876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 122609909481630) (lf 3441023)) (node (node (lf 2214780937) (lf 954868680964603968) (lf 2214780937) (lf 2214780937)) (node (lf 11953868503918561476612) (lf 909811792090497050) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13651122103079349665842) (lf 112158239719435)) (node (node (lf 2617548835) (lf 8053899364) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 7453277330577507614758) (lf 121510062301325) (lf 121510062301325)) (lf 3260687) (lf 7527136358968959959068))) (node (node (node (lf 11074117765) (lf 954857684640153644) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 5682272791614206427148) (lf 16040452263) (lf 16040452263)) (lf 135804116066455) (lf 3359063)) (node (node (lf 3288473609) (lf 123157516943414) (lf 3288473609) (lf 3288473609)) (node (lf 4094124077) (lf 693636808134836246) (lf 4094124077) (lf 4094124077)) (lf 59930162520133) (lf 85769960259595)) (node (node (lf 85232590831888008332066826) (lf 1008922878454431820) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 7969903251635556663322) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974951) (lf 9329115226)) (node (node (lf 55528357437477) (lf 6124994647185017716744) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 8191264187117543702566) (lf 7449862223) (lf 7449862223)) (lf 3162407) (lf 1008922875233206300))) (node (node (node (lf 2751602697) (lf 918828888023990316) (lf 2751602697) (lf 2751602697)) (node (lf 11879686289) (lf 7453232280287582666764) (lf 11879686289) (lf 11879686289)) (lf 123159866687700) (lf 3359079)) (node (node (lf 10403094675) (lf 123158993141818) (lf 10403094675) (lf 10403094675)) (node (lf 105565935550622) (lf 7305649325995941199894) (lf 105565935550622) (lf 105565935550622)) (lf 15973761194) (lf 123157517230134)) (node (node (lf 121506572181645) (lf 112157031956556) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564237449) (lf 999890383049900064) (lf 14564237449) (lf 14564237449)) (lf 2105565) (lf 85767947091996)) (node (node (lf 100067236438150) (lf 891787497707929608) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101206733) (lf 7453376415266868084784) (lf 15101206733) (lf 15101206733)) (lf 3211569) (lf 85769960849436)))) (node (node (node (node (lf 1335429) (lf 954875276826345512) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 855785093397463048) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 7969903274725300846660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440961)) (node (node (lf 112711552966797) (lf 94566053871660) (lf 112711552966797) (lf 112711552966797)) (node (lf 12349374612) (lf 7305586274501646270484) (lf 12349374612) (lf 12349374612)) (lf 1008927826794610844) (lf 3187075)) (node (node (lf 5838921751) (lf 6845923386) (lf 5838921751) (lf 5838921751)) (node (lf 13356277955) (lf 7453340372176197894166) (lf 13356277955) (lf 13356277955)) (lf 2105521) (lf 123158187737099)) (node (node (lf 12819095703) (lf 117654590095446) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 7010528450110397169700) (lf 44535388872717) (lf 44535388872717)) (lf 3178761) (lf 1008906382558543900))) (node (node (node (lf 4630585349) (lf 15033368616) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 6124985642184786214924) (lf 7449468971) (lf 7449468971)) (lf 52232641372183) (lf 3457357)) (node (node (lf 1433735) (lf 1008918478931460150) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 7453232284685629177876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1013431976714764496) (lf 15033491467)) (node (node (lf 5972959253) (lf 963875880219361344) (lf 5972959253) (lf 5972959253)) (node (lf 117111747289283) (lf 7453223280784909303834) (lf 117111747289283) (lf 117111747289283)) (lf 1859795) (lf 116556286296075)) (node (node (lf 6644097059) (lf 7231754255613330292744) (lf 6644097059) (lf 6644097059)) (node (lf 990904631520952460) (lf 891813892429758502) (lf 990904631520952460) (lf 990904631520952460)) (lf 3277079) (lf 1008911880116764700))) (node (node (node (lf 13221798021) (lf 94564711350316) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 7305586270103599759372) (lf 35737416622125) (lf 35737416622125)) (lf 9076770979996205891734) (lf 3359067)) (node (node (lf 5436219409) (lf 100063612010550) (lf 5436219409) (lf 5436219409)) (node (lf 4094009373) (lf 7453178242589612261398) (lf 4094009373) (lf 4094009373)) (lf 107598678076771388835266596) (lf 117656804573224)) (node (node (lf 86871888846986) (lf 963882476483821644) (lf 86871888846986) (lf 86871888846986)) (node (lf 14027382981) (lf 792723697592205344) (lf 14027382981) (lf 14027382981)) (lf 7986667575) (lf 15033221127)) (node (node (lf 94569074278532) (lf 7305586267904576503816) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 909828291207708714) (lf 13893198023) (lf 13893198023)) (lf 3309863) (lf 1008923974744850460))) (node (node (node (lf 221195) (lf 918828890037256236) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 7453277316283856453644) (lf 3959873587) (lf 3959873587)) (lf 12765570287955625000986) (lf 3309935)) (node (node (lf 12013723795) (lf 116554273030202) (lf 12013723795) (lf 12013723795)) (node (lf 35738356260913) (lf 6272640665065582018582) (lf 35738356260913) (lf 35738356260913)) (lf 7315693645) (lf 116553870163979)) (node (node (lf 990878240020267148) (lf 1008923978502946900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1712265) (lf 909823886718533664) (lf 1712265) (lf 1712265)) (lf 210014640652350) (lf 85769960357916)) (node (node (lf 26940786647049) (lf 828752500516749320) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206673) (lf 882809992917844030) (lf 15101206673) (lf 15101206673)) (lf 3195187) (lf 954857684640038952))))) (node (node (node (node (node (lf 286725) (lf 123157516566568) (lf 286725) (lf 286725)) (node (lf 10994520702001000833034) (lf 7305658325498614562824) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6107603027) (lf 936856486981271620) (lf 6107603027) (lf 6107603027)) (lf 3359035)) (node (node (lf 1400971) (lf 954857687056285740) (lf 1400971) (lf 1400971)) (node (lf 1466531) (lf 999900281742016524) (lf 1466531) (lf 1466531)) (lf 6241869901) (lf 3424627)) (node (node (lf 5704491029) (lf 123159664312378) (lf 5704491029) (lf 5704491029)) (node (lf 1441187619047604256) (lf 7453232285785140805654) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7449927727) (lf 15032860683)) (node (node (lf 4228128799) (lf 116556286345300) (lf 4228128799) (lf 4228128799)) (node (lf 12175202411205714526218) (lf 909831583300042784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3162371) (lf 7822194192156302082076))) (node (node (node (lf 1204363) (lf 112157031759912) (lf 1204363) (lf 1204363)) (node (lf 96768634470564) (lf 7674728314962298044424) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311307415701) (lf 8191291228506517274698) (lf 119311307415701) (lf 119311307415701)) (lf 3227973)) (node (node (lf 647199) (lf 123157516599350) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 7453178241490100633620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6376054815) (lf 3441021)) (node (node (lf 963857191810515078) (lf 1008918479602548800) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161633475) (lf 8781541974282720559126) (lf 14161633475) (lf 14161633475)) (lf 958547) (lf 105562176946240)) (node (node (lf 35736342749213) (lf 15033368666) (lf 35736342749213) (lf 35736342749213)) (node (lf 100344827939109294114897932) (lf 7969786163542802956324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3195149) (lf 954848888547131420))) (node (node (node (lf 4630683653) (lf 7527091331768779194412) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 7231790286609372577804) (lf 11879702695) (lf 11879702695)) (lf 122610110881943) (lf 3293521)) (node (node (lf 7600842271574581133446) (lf 954863183272247350) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 7453367392674450538516) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 864776894657298443)) (node (node (lf 1261056276323024904) (lf 123158188032064) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1630279) (lf 7453277323980437848090) (lf 1630279) (lf 1630279)) (lf 958565) (lf 15033491546)) (node (node (lf 15235063971) (lf 6493920521460625080328) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 1071957877524906022) (lf 6376005711) (lf 6376005711)) (lf 3375389) (lf 7896125283639350624284))) (node (node (node (lf 581639) (lf 864785692495446060) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 7453178237092054122508) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5973401685) (lf 3318163)) (node (node (lf 14026940553) (lf 105559156588602) (lf 14026940553) (lf 14026940553)) (node (lf 4362592287) (lf 882787994900365334) (lf 4362592287) (lf 4362592287)) (lf 13208400242012121219110) (lf 8053391367)) (node (node (lf 18143888236557) (lf 123158993256524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712327) (lf 792724797103849504) (lf 1712327) (lf 1712327)) (lf 1693419988264583256) (lf 9060679782)) (node (node (lf 88858040197222780681601030) (lf 828747002958528520) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 7969903260431649685546) (lf 16040845519) (lf 16040845519)) (lf 3260715) (lf 85768618590236)))) (node (node (node (node (lf 286739) (lf 15032860712) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 8191102041038283653128) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 999910180299456586) (lf 14295916691) (lf 14295916691)) (lf 3522875)) (node (node (lf 80999653353768227677749252) (lf 94564711612460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416606373) (lf 7674755338759085572108) (lf 12416606373) (lf 12416606373)) (lf 6241755165) (lf 3375481)) (node (node (lf 10537312389) (lf 15033122874) (lf 10537312389) (lf 10537312389)) (node (lf 140750441922744) (lf 7453250300183650320406) (lf 140750441922744) (lf 140750441922744)) (lf 2105583) (lf 9060679738)) (node (node (lf 6375596059) (lf 116555078467668) (lf 6375596059) (lf 6375596059)) (node (lf 927853687049044106) (lf 936859778536783904) (lf 927853687049044106) (lf 927853687049044106)) (lf 3252619) (lf 774704904660156444))) (node (node (node (lf 1597587) (lf 116554944118824) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 7969903241739952013320) (lf 1433647) (lf 1433647)) (lf 990909030104334484) (lf 3260743)) (node (node (lf 1302673) (lf 7822284278442500816950) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 855765297221861396) (lf 135802102669463) (lf 135802102669463)) (lf 123160269340830) (lf 3359103)) (node (node (lf 2214780949) (lf 954868680159297600) (lf 2214780949) (lf 2214780949)) (node (lf 46734412128323) (lf 8781559988681230073878) (lf 46734412128323) (lf 46734412128323)) (lf 811091) (lf 123158993141767)) (node (node (lf 4362346513) (lf 15033221220) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849541) (lf 828755801064947750) (lf 121509793849541) (lf 121509793849541)) (lf 3162383) (lf 85768618328092))) (node (node (node (lf 11074084997) (lf 819749698234925100) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 7969660049559096819724) (lf 12819226795) (lf 12819226795)) (lf 118211661586583) (lf 3424597)) (node (node (lf 3288473613) (lf 963870383869182006) (lf 3288473613) (lf 3288473613)) (node (lf 11584825526706189451290) (lf 7969903248337021779988) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6913024067) (lf 85770967482396)) (node (node (lf 50031738740763) (lf 105561170149440) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106338197510) (lf 7453340374375221149722) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121147495) (lf 8053800967)) (node (node (lf 12013887651) (lf 7969660047360073564168) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 7453376409769309945894) (lf 7449731147) (lf 7449731147)) (lf 3277089) (lf 918820092736274460))) (node (node (node (lf 1630343) (lf 864785694508711980) (lf 1630343) (lf 1630343)) (node (lf 11879702701) (lf 7010501415318493364236) (lf 11879702701) (lf 11879702701)) (lf 14564384981) (lf 3424613)) (node (node (lf 1812111379) (lf 105561169854522) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372703) (lf 972859988789952534) (lf 106115691372703) (lf 106115691372703)) (lf 16040681643) (lf 123156846141484)) (node (node (lf 85837127663781805736280084) (lf 123158993338444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1712325) (lf 909818389160312864) (lf 1712325) (lf 1712325)) (lf 892989) (lf 864776894657396764)) (node (node (lf 819750800901554310) (lf 792708304429383688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 184723389906960) (lf 972878686393663536) (lf 184723389906960) (lf 184723389906960)) (lf 3457325) (lf 123155772129308)))) (node (node (node (node (lf 1106053) (lf 123158187737128) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 7453277314084833198088) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 7674755366246876266558) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 95118293049477) (lf 123156845871148) (lf 95118293049477) (lf 95118293049477)) (node (lf 12349489316) (lf 6124994653782087483412) (lf 12349489316) (lf 12349489316)) (lf 14832804045) (lf 3473785)) (node (node (lf 954848892909928580) (lf 15033204794) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 855785094336987158) (lf 4765294659) (lf 4765294659)) (lf 17248936113) (lf 954868683179196480)) (node (node (lf 10671579287) (lf 123159664427094) (lf 10671579287) (lf 10671579287)) (node (lf 59928551710789) (lf 828753601907441700) (lf 59928551710789) (lf 59928551710789)) (lf 3514795) (lf 7527091322972686172188))) (node (node (node (lf 872488965) (lf 6711623720) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 5682263784414951669772) (lf 7449485359) (lf 7449485359)) (lf 48934106488855) (lf 3195211)) (node (node (lf 1433739) (lf 864791192066850870) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 972858889278324756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025179345) (lf 3506559)) (node (node (lf 5972959255) (lf 954868682172563520) (lf 5972959255) (lf 5972959255)) (node (lf 11953940565910645915652) (lf 936833390257373210) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651) (lf 123159530496084)) (node (node (lf 2885984291) (lf 101164465954828) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769924) (lf 7969786164642314584102) (lf 990906280989769924) (lf 990906280989769924)) (lf 3293455) (lf 7822284264148849655836))) (node (node (node (lf 13221601413) (lf 963864884029112364) (lf 13221601413) (lf 13221601413)) (node (lf 16040583343) (lf 6051207673089068548108) (lf 16040583343) (lf 16040583343)) (lf 9076798002144061571270) (lf 3424599)) (node (node (lf 5435957257) (lf 123157516959798) (lf 5435957257) (lf 5435957257)) (node (lf 4094124061) (lf 828747003898052630) (lf 4094124061) (lf 4094124061)) (lf 13134604257418382426180) (lf 3892641803)) (node (node (lf 85232590957989897477251082) (lf 954875277900152908) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14430036163) (lf 8191264180520473935898) (lf 14430036163) (lf 14430036163)) (lf 974935) (lf 15033204743)) (node (node (lf 10773096719422698307588) (lf 6493929528659879837704) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448523) (lf 7010555475006696325162) (lf 14027448523) (lf 14027448523)) (lf 3211559) (lf 954848889621086236))) (node (node (node (lf 9740061023700435124228) (lf 1008918478260371500) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460881) (lf 7010528436916257636364) (lf 12953460881) (lf 12953460881)) (lf 52232909905947) (lf 3457383)) (node (node (lf 12013707411) (lf 112156897542202) (lf 12013707411) (lf 12013707411)) (node (lf 105565935485086) (lf 7453223278585886048278) (lf 105565935485086) (lf 105565935485086)) (lf 15973564586) (lf 100062269456395)) (node (node (lf 86321998758028) (lf 112158239916108) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613961) (lf 909820588183601184) (lf 1613961) (lf 1613961)) (lf 2097372) (lf 123155771621404)) (node (node (lf 26940786663461) (lf 909801896485847048) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712333) (lf 7674755358550294872112) (lf 1712333) (lf 1712333)) (lf 3244337) (lf 85769960865820)))) (node (node (node (node (lf 1597573) (lf 963882476215304232) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 909828288926007304) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 7674755370644922777670) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3506497)) (node (node (lf 6346382602072256233604) (lf 94566053888044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 7453160227091591118868) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 8053882938) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 7453367393773962166294) (lf 13624713411) (lf 13624713411)) (lf 1712305) (lf 105562176782400)) (node (node (lf 14966579351) (lf 117655798054998) (lf 14966579351) (lf 14966579351)) (node (lf 51132727140365) (lf 7453250307880231714852) (lf 51132727140365) (lf 51132727140365)) (lf 3211529) (lf 819740900799725596))) (node (node (node (lf 1409392645) (lf 8053882920) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 6272559594774731063308) (lf 4228243495) (lf 4228243495)) (lf 103367511432038939215151174) (lf 3490125)) (node (node (lf 1695879) (lf 918834386253217846) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 7453250299084138692628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1153045214564942040) (lf 85770966990876)) (node (node (lf 5972860937) (lf 963875881427320896) (lf 5972860937) (lf 5972860937)) (node (lf 14295867589) (lf 828753601236353050) (lf 14295867589) (lf 14295867589)) (lf 1859763) (lf 123159664713814)) (node (node (lf 3422904355) (lf 7453115184498247565320) (lf 3422904355) (lf 3422904355)) (node (lf 990906280989720716) (lf 909828290939273254) (lf 990906280989720716) (lf 990906280989720716)) (lf 3490073) (lf 864776897073512476))) (node (node (node (lf 1105927) (lf 94564845568044) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 7453160222693544607756) (lf 35737416622121) (lf 35737416622121)) (lf 9076798002144061472918) (lf 3391835)) (node (node (lf 9731940489) (lf 100063612026934) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 747680004065984534) (lf 1564735) (lf 1564735)) (lf 13134604257418382180388) (lf 15033491496)) (node (node (lf 85772310036618) (lf 1008923977966075980) (lf 85772310036618) (lf 85772310036618)) (node (lf 14564253893) (lf 882795691481792544) (lf 14564253893) (lf 14564253893)) (lf 16577650871) (lf 15033491558)) (node (node (lf 30239321546787) (lf 7453160220494521352200) (lf 30239321546787) (lf 30239321546787)) (node (lf 14966972619) (lf 7453340383171314171946) (lf 14966972619) (lf 14966972619)) (lf 3326247) (lf 963856088875843612))) (node (node (node (lf 352267) (lf 954857685043019820) (lf 352267) (lf 352267)) (node (lf 3959840803) (lf 855785093665898508) (lf 3959840803) (lf 3959840803)) (lf 12765561280206010400794) (lf 3342703)) (node (node (lf 14161207443) (lf 123159530078266) (lf 14161207443) (lf 14161207443)) (node (lf 35738356260897) (lf 6494001593950499291158) (lf 35738356260897) (lf 35738356260897)) (lf 7315693613) (lf 117653516009483)) (node (node (lf 120956816359564) (lf 963886875201421396) (lf 120956816359564) (lf 120956816359564)) (node (lf 1777801) (lf 104465953177632) (lf 1777801) (lf 1777801)) (lf 210014640521278) (lf 6715389547731715719196)) (node (node (lf 1333091880732508196) (lf 7453223270889304653832) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1712273) (lf 909831590682116158) (lf 1712273) (lf 1712273)) (lf 3359031) (lf 963864884028997672))))) (node (node (node (node (node (lf 548869) (lf 100063611633704) (lf 548869) (lf 548869)) (node (lf 10994520702000933650442) (lf 7453232278088559411208) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 909835988728627270) (lf 6107619411) (lf 6107619411)) (lf 3391803)) (node (node (lf 1663115) (lf 963864884968865836) (lf 1663115) (lf 1663115)) (node (lf 1466515) (lf 7453340366678639755276) (lf 1466515) (lf 1466515)) (lf 6241869853) (lf 3473779)) (node (node (lf 5704425477) (lf 117654455763002) (lf 5704425477) (lf 5704425477)) (node (lf 1441187618913386528) (lf 7674593214670058078230) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1648378493358686254) (lf 15033524282)) (node (node (lf 6375612447) (lf 123159530209364) (lf 6375612447) (lf 6375612447)) (node (lf 12175256455500754599946) (lf 999903577189629984) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3187075) (lf 774704903854850076))) (node (node (node (lf 1335435) (lf 112158239719464) (lf 1335435) (lf 1335435)) (node (lf 96768634470540) (lf 7453376393276635529224) (lf 96768634470540) (lf 96768634470540)) (node (lf 990910679573217476) (lf 8191327257303536304202) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162439)) (node (node (lf 81605370723245044590002182) (lf 100062269489206) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 747678904554356756) (lf 105015777091735) (lf 105015777091735)) (lf 123710025162959) (lf 3473789)) (node (node (lf 963870385950048390) (lf 918839883945574464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235375299) (lf 7674755344256643710998) (lf 15235375299) (lf 15235375299)) (lf 974947) (lf 105561169854475)) (node (node (lf 4362346527) (lf 6845923418) (lf 4362346527) (lf 4362346527)) (node (lf 114912724082885) (lf 855785095276511268) (lf 114912724082885) (lf 114912724082885)) (lf 3244301) (lf 963856087936090140))) (node (node (node (lf 4630814725) (lf 7822239236948668891180) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 7305577262904345001996) (lf 12819243183) (lf 12819243183)) (lf 119311441649815) (lf 3342673)) (node (node (lf 1187857) (lf 954863183406465078) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051498) (lf 7674728321559367811092) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6913040483) (lf 918820094950866972)) (node (node (lf 1261056276323008520) (lf 123158188048448) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 56630687883331) (lf 909828290133966874) (lf 56630687883331) (lf 56630687883331)) (lf 958549) (lf 6711623691)) (node (node (lf 11476983971) (lf 828743704423596040) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 7453340380972290916390) (lf 7449747535) (lf 7449747535)) (lf 3391773) (lf 918820091930968092))) (node (node (node (lf 1122439) (lf 1008911881190506540) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 855760899175350284) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8120901719) (lf 3514795)) (node (node (lf 14027202705) (lf 123158187737146) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 891795194289324054) (lf 4228341815) (lf 4228341815)) (lf 13208400238163494748198) (lf 9060679720)) (node (node (lf 51129505521691) (lf 112156897656908) (lf 51129505521691) (lf 51129505521691)) (node (lf 1777863) (lf 101166210138144) (lf 1777863) (lf 1777863)) (lf 206716307144792) (lf 8053899275)) (node (node (lf 88859811084653856798556166) (lf 7453178234893030866952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513254010252525584) (lf 8191264189316566958122) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3309867) (lf 85768752807964)))) (node (node (node (node (lf 548883) (lf 6711361576) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 7453250292487068925960) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 999917876880851032) (lf 14430134467) (lf 14430134467)) (lf 3211583)) (node (node (lf 81000833945388945089052676) (lf 94564845830188) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416606357) (lf 7969903243938975268876) (lf 12416606357) (lf 12416606357)) (lf 15101305045) (lf 3408249)) (node (node (lf 117108525670533) (lf 6711623738) (lf 117108525670533) (lf 117108525670533)) (node (lf 140750441922736) (lf 7305703369191469744150) (lf 140750441922736) (lf 140750441922736)) (lf 1958097) (lf 8053538827)) (node (node (lf 4228112407) (lf 116556286427220) (lf 4228112407) (lf 4228112407)) (node (lf 1679437) (lf 972888576092618784) (lf 1679437) (lf 1679437)) (lf 3318163) (lf 774704905868115996))) (node (node (node (lf 1597603) (lf 116556286296104) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 8191264170624869285896) (lf 3288719403) (lf 3288719403)) (lf 990910679573102740) (lf 3293511)) (node (node (lf 1433745) (lf 864791190053584950) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 882786895388737556) (lf 105015642742935) (lf 105015642742935)) (lf 123160269275294) (lf 3383707)) (node (node (lf 1543675913) (lf 1008922877649125440) (lf 1543675913) (lf 1543675913)) (node (lf 55531042021443) (lf 8191327228716233981974) (lf 55531042021443) (lf 55531042021443)) (lf 811059) (lf 123158993625164)) (node (node (lf 10625612834976808796176) (lf 15033368676) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 121509793849485) (lf 7453250308979743342630) (lf 121509793849485) (lf 121509793849485)) (lf 3211535) (lf 85768752545820))) (node (node (node (lf 13221568645) (lf 864785690750566444) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 8191020978444014092300) (lf 16040452267) (lf 16040452267)) (lf 122609976533143) (lf 3473749)) (node (node (lf 5435957261) (lf 100062269751350) (lf 5435957261) (lf 5435957261)) (node (lf 11584834533905444192282) (lf 8191264177221939052564) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1859779) (lf 85770967498780)) (node (node (lf 50031738707987) (lf 105561170165824) (lf 50031738707987) (lf 50031738707987)) (node (lf 12027736550504384708614) (lf 7453376403172240179226) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121147479) (lf 9060679770)) (node (node (lf 15235113123) (lf 675614713043927048) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 7674755353052736733222) (lf 6375989319) (lf 6375989319)) (lf 3195173) (lf 918820093944234012))) (node (node (node (lf 1122313) (lf 7822338316140471222316) (lf 1122313) (lf 1122313)) (node (lf 12953460911) (lf 7453223273088327909388) (lf 12953460911) (lf 12953460911)) (lf 15101272279) (lf 3457381)) (node (node (lf 1812127763) (lf 954875276826345530) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 6125057705276382412822) (lf 864796144030826654) (lf 864796144030826654)) (lf 15235375275) (lf 94567328940076)) (node (node (lf 85837127663781805736230924) (lf 123158993354828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027366537) (lf 936839987327189024) (lf 14027366537) (lf 14027366537)) (lf 761917) (lf 918820090991149084)) (node (node (lf 95668720124038) (lf 101164196823048) (lf 95668720124038) (lf 95668720124038)) (node (lf 15101206735) (lf 7453340386469849055280) (lf 15101206735) (lf 15101206735)) (lf 3522861) (lf 123155772276764)))) (node (node (node (node (lf 1138821) (lf 105559827677224) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 7969786148149640167432) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 7969903271426765963326) (lf 48933972254741) (lf 48933972254741)) (lf 3375425)) (node (node (lf 112710479093893) (lf 123156846018604) (lf 112710479093893) (lf 112710479093893)) (node (lf 12349489300) (lf 6493929535256949604372) (lf 12349489300) (lf 12349489300)) (lf 14832803997) (lf 3506553)) (node (node (lf 1237015) (lf 15033221178) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 909828289865531414) (lf 5033730115) (lf 5033730115)) (lf 16040730801) (lf 963875882433953856)) (node (node (lf 12819095707) (lf 123159664443478) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 7453232293481722200100) (lf 42336231399437) (lf 42336231399437)) (lf 3547567) (lf 7822239228152575868956))) (node (node (node (lf 1409359877) (lf 8053801000) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 666609712812425228) (lf 3154468903) (lf 3154468903)) (lf 52232641470535) (lf 3244363)) (node (node (lf 1695883) (lf 7822338321638029361206) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 7453223277486374420500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 141302345490649) (lf 3539327)) (node (node (lf 5972877321) (lf 963875879414054976) (lf 5972877321) (lf 5972877321)) (node (lf 13758931139) (lf 999883785980084250) (lf 13758931139) (lf 13758931139)) (lf 2023635) (lf 116557293076564)) (node (node (lf 2886000675) (lf 909823889604427824) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 855785095410728998) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326223) (lf 7896071240443822080028))) (node (node (node (lf 11074183301) (lf 94564040261676) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 6124994649384040972300) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 3490135)) (node (node (lf 3288604689) (lf 123157517107254) (lf 3288604689) (lf 3288604689)) (node (lf 4362575917) (lf 7010456384819777716246) (lf 4362575917) (lf 4362575917)) (lf 13134604257418382426148) (lf 112159246352424)) (node (node (lf 85232590957989897410068490) (lf 954875278034370636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14430101703) (lf 8781559990880253329434) (lf 14430101703) (lf 14430101703)) (lf 974903) (lf 15033491556)) (node (node (lf 11611185315) (lf 828744803935240200) (lf 11611185315) (lf 11611185315)) (node (lf 14966989007) (lf 7453277332776530870314) (lf 14966989007) (lf 14966989007)) (lf 3227943) (lf 954848889755303964))) (node (node (node (lf 79174032212100) (lf 918828888695078956) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 7453250294686092181516) (lf 864788446912544912) (lf 864788446912544912)) (lf 52232909840411) (lf 3539303)) (node (node (lf 14161191059) (lf 112157031759930) (lf 14161191059) (lf 14161191059)) (node (lf 105015575691422) (lf 7674584207470803320854) (lf 105015575691422) (lf 105015575691422)) (lf 15168258218) (lf 100063611633675)) (node (node (lf 120956816408724) (lf 112158239932492) (lf 120956816408724) (lf 120956816408724)) (node (lf 1777873) (lf 882802288551657504) (lf 1777873) (lf 1777873)) (lf 7449862207) (lf 85768618180636)) (node (node (lf 22542605918217) (lf 936823494652723208) (lf 22542605918217) (lf 22542605918217)) (node (lf 15101206733) (lf 7969903263730184568880) (lf 15101206733) (lf 15101206733)) (lf 3260721) (lf 94561892663336)))) (node (node (node (node (lf 1204359) (lf 112156226453544) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 972878683709308936) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 7969903275824812474438) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3522881)) (node (node (lf 7526974222789667537028) (lf 864791188308705334) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 7674521155976508391444) (lf 34638307581975) (lf 34638307581975)) (lf 6376087639) (lf 3375485)) (node (node (lf 118209782145171) (lf 8053899322) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 7674728322658879438870) (lf 14161584323) (lf 14161584323)) (lf 17248690353) (lf 105559827677195)) (node (node (lf 14966841503) (lf 117655798071382) (lf 14966841503) (lf 14966841503)) (node (lf 51132458639373) (lf 828759099465662500) (lf 51132458639373) (lf 51132458639373)) (lf 3227913) (lf 819740902141902876))) (node (node (node (lf 2483134469) (lf 8053899304) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 6493920523659648335884) (lf 7449468967) (lf 7449468967)) (lf 103367511432038939215151126) (lf 3178833)) (node (node (lf 1433759) (lf 918834386387435574) (lf 1433759) (lf 1433759)) (node (lf 12953526455) (lf 7453277320681902964756) (lf 12953526455) (lf 12953526455)) (lf 1153045214564942032) (lf 774704907143184412)) (node (node (lf 5972959241) (lf 123158187950144) (lf 5972959241) (lf 5972959241)) (node (lf 13758931077) (lf 7453232287984164061210) (lf 13758931077) (lf 13758931077)) (lf 1728691) (lf 117656804704342)) (node (node (lf 11208532131) (lf 7674476113383164837896) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 936849888703545382) (lf 1695823) (lf 1695823)) (lf 3195163) (lf 864776897207730204))) (node (node (node (lf 73735) (lf 94566053527596) (lf 73735) (lf 73735)) (node (lf 35737416605737) (lf 7674521151578461880332) (lf 35737416605737) (lf 35737416605737)) (lf 9076798001593970114710) (lf 3440987)) (node (node (lf 11879456909) (lf 918839882200645690) (lf 11879456909) (lf 11879456909)) (node (lf 35738356244535) (lf 792716001010778134) (lf 35738356244535) (lf 35738356244535)) (lf 61029808136231) (lf 9060515880)) (node (node (lf 86871821664394) (lf 963882477154910284) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630405) (lf 891802890870751264) (lf 1630405) (lf 1630405)) (lf 16577642678) (lf 15033221131)) (node (node (lf 56628003282983) (lf 7674521149379438624776) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714443) (lf 7453367404769078444074) (lf 16040714443) (lf 16040714443)) (lf 3457321) (lf 963856089010061340))) (node (node (node (lf 614411) (lf 1008922876306948140) (lf 614411) (lf 614411)) (node (lf 3959840787) (lf 882806691430170636) (lf 3959840787) (lf 3959840787)) (lf 12765570287405265141786) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 116554944118842) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 828753600967917590) (lf 35738356162593) (lf 35738356162593)) (lf 7315497005) (lf 6040272907)) (node (node (lf 1302559) (lf 963886876543598676) (lf 1302559) (lf 1302559)) (node (lf 972891882010476680) (lf 111063023042592) (lf 972891882010476680) (lf 972891882010476680)) (lf 2105569) (lf 774704901707366428)) (node (node (lf 1333091880732491784) (lf 7969732104954111623176) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 15101206673) (lf 972881985465417790) (lf 15101206673) (lf 15101206673)) (lf 3408183) (lf 94564711235624))))))
set_option maxRecDepth 524288 in
private def p22082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ba40b28d35811a000c0a84c87807e07522ebc1b700fa08cc2eb8a651666033410982ff0406178434e85f304d1175e14f818f036e01f40318233058a03bc10385e30bc2179c345869d0cca175c30785c3190e342c0a881f505fe2d845348b7f02d20a4c5584d3384662ebc59f8b0514e601f40c582c501de084c10285e70cca170c69b8150915f22bc5108d31963604cc5c24cf580f633d2457c8af1a6932de03e8081040e08140da820f196e2e5a657c49f094232ba457c23d115e0a7c56d8b1113ba2c3403d81f901a60b140db82070bc21a742f98cab15d122be45789e715b604cc59948af847a018c03d818b1a620b140db82070bc61784345869d0bae183c6438d0b115e34cc50a8b1103ee2e8c0978d3985262afa69bc16516d934d65038b0502662db21acc06d06b134ce0fc82ff13e934c65868a0f1a5f04cc5ba4cf582ae17061038cf50b81184e3328612915f2fac0fc8a1c9147228c17088ae8c73185431c4d2d805a0d0a0f7c06b03dd34ae0df81da991b038c6464cc99992081a694c0db078a029a2d9c5b3014d349e0248067197d34960b0815098a301346284d23809231422c8c0e707ae0312048c591012134863c882e30f41347e1fc84c29a3b189c2cd458f80be01fc2c78d0e9a37150c17941e983d2029a68cc237190d18d634e86349a2f021412180c49a2b037c062427384e60312689c1f7187d344603582450189343e1e0805f06320d322d8c5b1014d34362c8808c8b6316c466080748b6f16dc05343b1815a02cc1d8458d80be16322d6c5ad014d322664481e68d071a8c34185329a170b1417445f5998217d21d8c3b1013d32ae17f826a83d332ac0f446118cf21842684c20f04ed326600980a719321622683c6650bcd33861538ce09a0b06142554d038c7e0faa680c069033a111409246258d16189267fc0f1191518c630a86308b2316440534cfd8b5e029a64dc2c5014e326c0a844ab878a029c1f584ab0b5933ee675830698f701ac63d41fd99be07f42ef869499bf150c66f4cf985ae097c1834cf785a20b8418046078d46181a67ac6790bc9336e0338cda99e70234678c5e70cca16a2677c0df044609da676c08101be088c65b4ceb8d22186a674c1d10531339e2b18ce58ae21a3c35186a08bbf19fc2ef4c83990606ba671c0ad017232c22b2c543080a11a424185648b2b16543284c7b848a31ea670c30905e1337e2a5856299bb1ac432ec6a30cb91a4634986908b6b16d405346578cae199c35a464b8d46192a66dc0e3196133660cb82f682bf06540af4cd784f60b9c1644cd59122127c4444cd387b20312668c3e5095d333e0798c94990302b40598c80991701a40cd8c8a998f331c17b4ccd80c616cc2ec80a70a0607aa665c2031993029c64c85e0998f0afc17a4cc5836e137c0f54cc38d16175a660c68b0b3d32fe06e8076995f01840538caf023918163578604997b178465982668b4b1a742d24c85990a099a621c57d0d5b15c462186ac9977135c648c533192219a265bc053013932b634e85e0995732b42eb45db80c632da2e9c18102ca029c04785918b5a1a6c2d1458f8c62029c2c885b68b0f174c2ed85870b1e166c3178caa8c5716c4053458d814e16b42d885870b1a166c3158cab995601d265cc68b0c5532de0db81e6996b023413285a519671a742f94cb1809601da2dcc68b0b7132be2dc8cad8d1616c22fcc58f0bf132ae003834c995319e42e04ca78d36174a652c69d0b7d189e34d862699470f0c032818d1943029c2d68587193f18fc1f34c9d814e326e2df8c998d3a16ba641c0a71906172a0adc08302b5325e0568276992b065c61c4c9381e2048a648c6af0d01323e2c785da991b012403b4c8b854e048a644c5db014e163c2da415f8106057a643c1b703c9057e07c815e990b029c2f88c838d3616b2640c051013931fe05680af05ed31f6035825118f706fc0f64c7980d609440df81ee986f152c2bd8c370ac130e6041815e85e7152c61c42f185e602fc1784c7781820bd263ac33d0c07125421345978b2e180a639c1c9039615022b2c41b0ca215942cac5950d2d31c60a5816c8b331a342cc86ad18df152c2be4c6d8a42095c1804c6b85060a5a30ec61d060531a62b7830298cf070c0184c658382014c0ed4c638aae15f2630c409092e044421445fd8d5e17f2342c11b0545196e34285328c9b1a4c32645c58cb61abc2e245bd8b2a16f262fc05703b5317633086670c15316e3248c598d5e196a2c9c5930c020a8a62bc6490ca71abc329426f84ea09bc0624c55823610fa629c24d0419161619980130c461a6c2c2444b889e112c07f4c5180ce038c03b445d86461172627c2670ba61a6c2f845bb815a02c425740bd8cf216ea05bc0b7017a00c2626c5710cda1a4c35241c3838607142a04c4b80ce01da256c0f1022912ae34d863e88bb021c1ed838c88af117429b8456874f021c18e83a687ab12b406084aa874f0e9c1ea838c989315c418086a10d461862623c4990ae931162b8865b18871abc34f4c41838e083261fc5430ac6135c61ec68f0cd71a8c33545ed8ae217b433f86a6987712442ba43fb894211fc1e6857887df0fbc1fd80c49873158c2bd8c378d1a30d635786ac9867150c2a784670ac930c6205840d006130be13d82df185b0b441634c2b880e11e22b0c5430ac1) (ReplayFast.packedGroup 6 0x150c2b145678a86159a20cc5470831081603e820489bb151426e44d58a8a135226bc54509ad19b60348cb08cb71a4c32d46558d261952300c6930c01199e349866c8c671a8c34345eb8d4617aa2e3c6a30b8d004e34580128ba31a2c2e845ad8d3616b2310c69b0c65187e310861e8c1b188430645ef8c4217ba330c6670cc1194633386508c7b199c31e45c98cce172233ac67f0ce918ee33f863a8cdf19fc337458b8d5e162a339c6af0ce5185630a867c8c8f185432346658cca19ea2e6c6790b990a0634e82808b131a742c445cf8d3a173a2b8c6ab0ae11a2635485708d0f1a842b846818d3e15c22fdc6a70ae1179e35285708a671a2429945e18d0e14ca2c5c6810a650a062fd82808027162c00945898b12004a2ebc2c5031608e417445af80c634620a8c18102a1167e0428c52871b021c1c640a38102028a050c081014107b603581ec83e301ac0f841f380d607ca106c08504190d6e0428c40824701a4091412980d204a2095c0690255027e040809e813b020404e412780d2049a092c06902490566041815882bb020c0ae426b84aa334a053c5d704d62f1c5f78b4d17ba018c118807b036e2e140c080d706b62a1c1098165040617842f3869d0cca16bc2d480a7011a00d40208c4f14410d6e5f78b85169a06045ee807b1966288409c8ac301e2035c0348123033a30641ad844d84222eac1498bfc86b707e40db823100c6080c2f185e10d161a742cf85af014e34a41e78c1518260d6c2268c1084d7175c643826b115e2d1450a8bb317ae29ec03d818b047a0b140db80c9040e179c33285c317d62dec0b2815119e62afc10a8293174522be11988af167e279c5328b43166607e403c8213036e080c58d8264915f08cc03d88af1926283c53b8b7501a607e401a82ff02ca04e465a8abd04322e741498bda9927018c0c5807b046601a416281b71a66081c09181270bc2067434e85af0be62fe406980a703f2034c649821304cd324e5348a91027e0f3c547844715152fe611989f51a6a26f2457c07b04662ebc5038b6d14e60b140698165006a084c45745bf80d2324a135cc870bae09ac5a28a1517662f5c03d818b058a017c11e81b7040e17842f3869d0cca16bc2e18b7b01a2029c0a88abf01e201a40918127033a2fe41e78bf3088e04fc5fb415180f603b40b1815084d7321c2eb826b16862ebc507807b0316018c0fc8b75027216fc55e4d25899e00c22dfc0f1046601a4093813f17b62f942df803917c30a4c5ce45bf81a6111c2228be117ce0ec61e785b084d7321c2eb80690b7e018c0db826b13ce2ccc09c8aa501e2048c0938b47033a2d540c280d300fa08cc1d8869d0bc2080c108829316750ec62d780a7079e04fc5a7844716a509ae0db806300fa08cc034818b058a081c2f185e10bce1a2c34e86650b3e16bc2f985c31a8234940788123024e06741d880d303f2029c13582ff172234a41e78b8d17160d6c5c4844d807601d2135c23304d50ec60ce80ad01e201440c58233010227d451780d71a52029c51583cf0942289c0aa8447089a058408a809f0762180a6a0c23300fa06dc16282070bc61a2c2cf806301da17040b189f501a607e401b80749a4b08cc03e81b7058a081c2f0869d0be6272455880d3196f07e465545bf80fa08cc0348a07167e2db4069818b058a04e455d80f10246049c056819d17a6350434e85bf0bc2081c65b800d1a49350602f85af014e0f3c5e68447027e2f4269fc50d0ae932fe2c18c3a990f175c0348c87168a2ecc5eb807b03160b1411e81b7040e179c33285c3196629ec65f8b7b02ca17040768d3f157d32fe03d80eb01e205440b48abe990f175c1198cbf190e2d0c03d8b7501ae0bfc6598a7702ca35046a1c033009a2e740fa821919693506034807701e234fe671812280ef29dc5ba80d7168601ec0318abd007a01dc072836b06ea2f8c5f08bdf07860e6c2e94c8780c608cc034807d036e32cc6438a651666033410981850406178434e85af0be6029c13281f51676013403b8d3d81ca0dac5a883c3169d321e0db8233190e2a045bf8d35819a084c0b28cf2990f08cc0db8d3300d2321c0fa8123015a338c03b8d0b009a17040768ab69a6703ac07885c11a17342c0b281631491342e53481691561321e119807d036e0b1410385e10d3a17cc643821314d2035c6554c87846601f416282070bc21a742f985e30d1617441328a69019a321c679c07d058a081c2f386650b521704001808c84cb08cc1324c8794d205a45588293190e2d82132c0d705fe09922e0c07d03160b142e08150997f08cc5d78b3f00fa062c1628b6d01ae32cc539821302ca08142f386650b52170c69a4cb3809201a465f4b1b99661782457ccf30409175e45785d7178e2fbc5a68bdd1636018c118807b031206dc5c280d71a4e2a1c1098165040617842f3869d0cca16bc2d480a7011a0104627cc1106de0d8460a83c31825175e2eb8b4517662f5c588807b03160b14077823d036e0a7c10385e10bce1a74332860f0b86342c0a881a916f5175e1198d271a66018c2eb8b43161a29dc14f80cd189e2e740268b75026a34ee5f28d3780f6019c03b80e506e60da45f18bdf17c20e6c02083c30ba5313e0668063036607d410c8c4f03c9175e119807d036e175c56d8a5d03160b140668213040e179c33285a90b86)) (q (ReplayFast.packedGroup 6 0x9ae693800304d6283c1d88abd19fe34bc58643b182722dd2177c0af015a0bd2135cd2700061a9c03181b704d607d40fc89fd13ce17c414982ee863f03840b983b3013d0bbe06b89e7030227f4029822f00fa272409d812d145a2774153819b191604a40158445088e28bc51383cf0d5e076a135cd2700060ec4457831f0762035c353800305de09ac67f8133064208444db426b8302035c07081b7045e01f40408139027e04cc5668a9d00d20a9c0cd8129088a111c5678ac9079e1a2c26f826b15a10c7e001831f015e02b466345cb8b5a1ac42db431f8d4e06dc031822f00fa349c0408003063e07d40fc89fd13ce28ac02985f10302036c10b85ad0b6a172c6838203041e097c352809c9463070c0ed431f9a4e000c1d8831f115f279c09c8aa519fe04cc56d431f87621a9c00182ef01ae06dc4578cff02660c7c4dbc29315e922be0c080d700c608bc03e8081027204fc0998acd153a01a4153819b0252113421884470b5a16dc56486b18b3618c403a800706951abe1078cca87630ec459946a7840a2cfa350c43b02390bbe2f8820500060bbc35080af015a03740db822f05ee0a742d785d5195a1a9a350c003040a17c417786a101ae1a8c0db831e8d4f080c10886a2842f0efc1e283c3078e28bc5138a31033e01b410b46a180a2312a226c3bf15960f141e38acf15a2067c10b42ef81ae0604031822f00fa113405780ad01ba27240b1812d0276277451682a702520bbc223844505f2289c51783cf19051a4e2e581ae889b06dc11786930406083c108844c8d27020406b8181036e018c117807d0bc632b46838cc319fa079414e8d27139204b409d89dd145a01a40cd8129088a1a4c51783d31461113669389fd00a6113404e45f1840a06dc11783b103ea17c45348b6116fe084c06682031a0e16a414985f286370c6c1ac45f183f217c21d8c3b116fd0bf664782fc8763000c03e822f040a1a9c06983b11562034c19082110d410ec60318037025e04f45748b7f171e0a9c0cd8129088e11145c58b91031a0ec2355c31517151aa66608074863f084418f46a7840a06dc2f88a690426033418f46a3852627f234ec04d18951a6e1e18b8a8d27095406283bf07ca16d40c68a2e8c1f066c2df45f394d2342c558803d011917c669389f4889b028424c8176864306dc18fc22f197a080a17ec3cf0b69085e12a80c4840b000c5b68205177a035c0c0822f1a4e29cc1098165007e2e5c0268c4b015a03945e78217157633fc5828061026a2f441b9836917962f34020839b0786024210bc12d02762c145e882a702520dcc222836917962f4c5e6839b0d3908165038bbd02722aec67f8133160900fe01f81b502a302346788202814f0c8418f854080ef06342d64003814e0a74102806302a201dc5f78b4517ae26dc53d8239058a062c03d81b7040e178c2f28cad1a0e330c65486110b5207ac174855316f6059406582fd02aa170434d8cfd0942000c10b85030af2023c35884850c6509a60258c4a84cb05a415d407782a208141328bdd17b629dc5ba82ff168605941348b9d00ee283c09c844c80ef29dc5ba82ff168605941348b9d019a01ec11880671a860a4c03b4269846207d4066803f04321a4a132c205046205440db8265195a17cc2f88b4d1666299417f80cb042609a22f8c205014e0a740db823102a209942f18cc303ca07e40fa8d070b52179430886a30c1e2dfc2f88bfc8d472fe4510460f8c1e033410986a3170a0594046804106ea3042351c0cd0426175c34d82ff1a161a861498b608c1f29a454385f185fe175a132c20304ca084c53245d98d420492226c293157909961038203058a084c5434151840a029c14e8d2704ca2fbc5a28bd7142a08e416281b7040e178c2f28cc3195207940fb8beb17462dec0a88d3884cb349c10280a7089a2d0c5ee8a0f00f6062c5ba8139157a0a740998b0d01e201445ee80d303f208c4031813f17ca2f6c6808be704ca07940d98be084cb0bfc2ec8c8f194e17342da85f1078a09945f1820f035e03840b0809c889b08141188d27014e0a740db860f14422e140fc81390b5e2b0c2ea8cad089a080a307c1b704620a7435181f913ea279c17f82c50bae081c656860e8d4706dc118829d0b5e17542ec8cad0b9a081c10182c5041e08444f38b331676034c09c82ff026606145528adb0d461a960b081ae8d4703c46408291024a0a4c350c55d05690aee07685c085670acc29c82ba840b029c14e8b3f178e2ebc5d982c504721a845398213040a179430885d705fe2db2350cb3f178e062c5d78239058a2ecc053829d1a4e281c5b682ff05d204e43078abb195a081c0da8b9705262ef234fc193195d1a7603d8ca28d3708e4679469380f232d2048c07901211a2e0318c8883d3018c0f44687847e33322e9c0cb0ba5163e1e4858e8b0f01942c345c18472170233fc0d507cd19f61e283ea8cf708cc655467980ca331203ac05f00e913662a284d889b7151426d41e580c60792101c07d0405054e03d815282af01ec0ab434f80ca0d3a1a6c0650699023603c808c870b01fc1c2434b80ca0d2a1a9c06506a50d46032835082ab01ec0aa41eb80c607aa0f3c06303cd0476030811c870701fc1c1408f80f2023a20ec547083910862a38420883f151c20f441b8a8e106a103c07d040d0e1e03f83868ac7) (q (ReplayFast.packedGroup 6 0x341c10382e7046e19e428b8b56823b2d1c09c8aa502662b6c67f8b4d030a04fc5a980f11a022d5411b806300fa12aa01fc0030b5e00cc28e803e81df1344692403f846e06dc031807d01de091c08e80ad02fe066c0cf826502662c5c01f815484cb091c03e86a716fe05562da83090a1104760778265046e018c03e8155023a33fc6068b7f18120dbe0c384aa823b08dc031807d0a3e04740998b27007e2cac2d6863f0cf90556077826502aa03c467f8d0116fe04fc605415581de091c0aa811d848e04745bf415582662c5c08ec30905e903be132823700c601f41b7844d01de03c40ce85f3036e018c54881550d4e0a7409f8127023a111c0d0c1a1078a0f3c60e41a1984a0f0c610411d98460f1461340ef84ca11341b781b700c6095c69881a11522127407781330a221462077c1b7046e0b1410385e50c22178c2dc8b8d15d20f0c0778137053e170467a811d0bae0b642aa8407087a0c1c30f8658889b0dbc11b81b700c601f422680f10246049414e85f102aa17ce60a84ab1831055611b81b700c60b1454882070bca18442eb86a7035214440aa45f186de340422785f115222e1409f8c168be317c409f8c230786307a226c36f046e06dc031807d1a620b14548844d007e03bc099829f19ea1a7c5c8444d836e34c41b7806315220efc226813f02662ca459383c30be511361df8b8d15d20f0c09b8b8b089a2e3a2f9cb21089b110c25942658a3a018c0db82370d4616a467085a906de17cc5488265033a113409c86a7971a0f145c84265877e16a403486a7027209945c68a69078e020406f8b9304920312353c3bf0b5201a45588acb089a04fc1e38acd15a2340412480251a2a34ca351cac102722dfa226c44d159517ce5618139170916a62d48ae902722a722d4c12f02662ac20aac237036e018c162818b1522081c2f185e5198632a40f581550942140c61445099a0e142228ccb27078e2cb2226c3c5159d00fe59383c5165500ce2d781b7000600cc4f389f50576279c28e803e842f125c2ba403f943a28ac2268a21046e085c06f803e842f08dc0c08217007f26f40b2803f0d45085e1848247046e06dc031807d0102085c28c444d830206dc0318a91078a0f0c5178a27089a2774078819d089e0492226c1b7046e0b1410385e50c2203bc14f85c10352175a15dc9f513922a2409686a7057500ce00180330a2e13d2019c0030b5e336c11b803318a22ccc5528b3b1a4629940b5803e8067314411b81b700c600cc6938d0b150d00ce62880e300ce01f46468c4b1a16005c01986b1140e091c184869b04ee147c1078203195a341c67e85a9089a17cc046812d14b92a1e540803f1751281e543803f17551ac62e086b101da00fc52445af80062cfc5478a0700be2db40688139027e04cc5de8abb17a22c140788cff1a022f1c5e985af078a0f3c5e78363179916be5b68181152200340da8ab7172e058467685ae957f18c41a54ab780fa08e464d4a8f8006336c5474a9180fa08e41628cc8951f000c6288b97036a038c59f8abb01da2db40968163177a2c142e0869b178d2a2e54580cb01b22a32545ca69019e2e3215dca2105762722544c9c902c627d253dc283052929ce28e8be294df16041864a2d87c20d6250ac3c50b5927f6034819b018916be2d78d0a936f168432383ea8b5f26dc14985af150126de537816516c11ac65378265156d1abe0ce81228d4f27746708a1c8d4b0c7c13545198a3233f2284c50904ed1a6e6458019189517c634d8b8c8b5f05945bf451f83020624574451984ee32b4284c20f04050dbe0c5818117090bf624a857484d7147c2ba420588da102463a4151862a0d2a066c5090189000e1358beb04d62f6c1358b47040a06dc11880030426080c68380cd00fa018c13585f10302059435785b502a2010450e8c0306de30241e18361180d000e1358b4704d62a042f8818101ae01f4102823100c609ac0018d27143a07e409c813f0266302c5608b17033603c409181251a020a742238c0d0b5e0bf4603426b800609ac3528bd716f61a9c28c8a148d4f29ec5d98237168a2dec0b280cb007e2e8c1498a7b176608dc5a28b7b02ca032c01f8ba3009a01ec0318abf007a04ec6258bf701ca0dcc1b48bf517e22fcc1cd83c30ba500fe10a803e82a300d406481508d4b09ac001820500c608c435280d70d622d0c532807d036e084c1018cad0d4e2a9467f8adb030633f44db813313cd26de1188b4314ca06dc3538aa5009634f462546a781ae05ac01e86a68d631ac44db813902662af467f8b0c936f08c40db89b7006a1aba4dbc139149233fc0998a5c8d63035c11880630d6229dc50789b7161a33fc6458abd003204ec69d49b7825a04d455e8be5009634da457c39b011d1ac64db89fd0d6222bc01e8041145a33fc1ba8b1c945b0dd456248af915e297409d8cff149127f64db80d7046204b44fe89bd1392084c0b2803f0d4527f609a88af00820df41ba8c1a936f06dc0c0807b01ae08c403186af137a26dc52e82a7033633fc6458129149203ac09d8a8f088a111c5488a8b079e18ac009831506e62a224dbc231036e1abc09a88af86fa2a3a358c9bd13ba00f467f89c88d5f035c0b286a784260542352cb330be22dd2102cb3f040a2eba135c0031a4e09ac50a8b7b0a3304e40998abf19fe2c421d8c5190ae9) (ReplayFast.packedGroup 6 0x303623684269817074c27e89c8980f09140f94bfd837e07c22c3c5ad00160d2a08ec11d0b0d2fe61f2819f095d2dd60db8b7493bb277416882d50f691ede16882d50f6d2fde241848b09121f1a5fac48f08512fce4c8833112ed012606e804897e3012c2564bef843a2fae0e081da97cf121c63844b78a9612da5f2c5810a410e0e18b839107052f8e1ee84ae97c3133c1c584f097bf124c2e04bdd8a6a14ec639824503dd2f6e0a88cb90c860f9a5ebc46508ce262a5e9c4fb09a92d562a684c716aa158a5e8c4fb187d2e2626f8b8895db04e45764bcf892a10b25e6c483080a1062547c57f1875174629b853f0579169e10c8bcd0b4e17445474bcd843202325e5c5a50119032e0b580cb011d2f1e2ae82bc976715fc25f4baf826628da568c1b303c928ae2a785608bb708dc2ed49e78b32337a4dfca2b072e26fa2c5c48315a1138627084df096f15844f3868c837712dc2ba41b9837606e42c54bab8ac2162c3464ba9898e13525d1ca37030628ca2bcc54b0af12e8604d83bc973f0b846374b9d86320e0a08ec011000a0472594c4fd16512aae0348067155517d60fa81f7142d099e2fa826696e30b7415e4b0980d601a40338a0b161204cc5b846f38de61d740f086dc93af287c09a89d695572a6455589c700d2019c5cbc12d13ad2aae0348a9900ce27ba54ccaab026604e454c4aab955604bc57049cb93be04b44e54b938602187c35b4a9f826604e454f4b91843a09da5c7c1f903ee2e7a50cca1909be284a2c3c58703cd2e360ca844702492e2e0d98b89847e079a354c6a90c852e1618e838c82af11dc0ab4b7f80c206442da4b7b864e15025bac23703d517a610185e90c2a141a53cca790a0d2db6260856696c3193430d4b5780d607bc01380c496ab1a3c33584d496a710245a8c55d0a812d3e24984be969b14b420d4b478c7a19c231dc5fb0c760e925a2c55d08a92d0e143810b05312cfe04d8226967700646964b3389fa0b5c0e9825f04352cb602a80a29657122c0828ace9653074c26e4b1f8202106a52ccb1f14be0e4452c4b1f87260e5c58f4b218a7e0a5a1bcc54f06f114ce3288532963712641dc4b178a0215ea588c5710c1a335a586c471084d2c160408083092e04440bd437988c60de257ac48f08d6175a53cc6650b690bce2a182e705e529b6043808514da144427a4a6d8a1215cc05a80b315d1084610a821114f1084e536821317412ba617b830e95b7179c348856695a3101420d46858ab61a12567c40308ca106a566c081010605e2561c081010a08a2556c5fb0cde1352356c6ad0af5298e040808504e2089a0b4c081010605a45314a678aa22b320b4cac3155a05a453345938b261aca531ca6316612b3615185611593165c34c45958b2a106a28fc51f0bcd196632c84189547150c1bc4a63954605ac5314ac382c605945214ac184962af60e381ee9577091455841cf839a073c2a04ab1837e07ba552c4df06a12a7603f83cb0b592a3e0fb8a8b83660752544c5530af52a1e121821d14ef07041064a2f80d228ba539c39307222912534ca4d026e28ca532ccdd08f528be0368456944f11dc1c14a21810a09340624a1d80b600c2507c19501f204aa503c499013605f24fac24705ed279e61a857893bb1e9416c88e09393131c26b47678ce619a23afc4c719751d2e24785748e73123c1b446b1891e109a355c54b0ac91a9e13883108d4b03cc0ac444d889a1d9a351c2dd061917ce16885f28d3f038405046598ca21a22226c44d0c271a3c66f444d8ebe15fc32e844c8c23192c33584d50a5a106223fc49f08fd113622685748be70b8416545f18aba0ada2f2c409085517862bf8d1e8baf102421445d38d1e159a2e0c57f0ae916e62c1830c8b5f172434445a98cbe147e326841a8a33093417a45178d1e1582284c5810ae909ce13682728577120c15d44c199d60c0a25dc1110531113603d807f0902123c3a582bb0e710de6672856086d3160c2ba42e984f60b9c16742bb880a11f2132c0630c5e32e4647862b0012079a0d0c4e50cea17820aac055013d04761a68d1d00e903b611982ff0b6a184c1744071892605f2024c049013d013e0ca80f902b1010e2608573097500fe0ca81228067076c14282968007000c0198baf007e283c5ba8139027e04cc5ed8abd17ca2c340218cff17ba08f40688b43030201ec031804f14ee00d453980f11a022f9c1e285b0809f33fc5ee823d1686060403d806314e6014406f80f11a022f9c06883c50b6e16b4323859b00ea0f9c01c838f173a088c050404383ee2f8201fcb4316ea2f6c6288b9d01c6019c03d806319b6323455e8c4b14ee04ec09680430032013c5f28b0d191634045ef837906d22f740d08be3047a0e6c2e94033800616bc01980c7007e01cc06880d500e203245c68a6916fe08dc0db806302aa2ccc2d48ab1027a2e3c0768ce1170903b6076807d058a170410381610bc633b42e8801316c20754107809d00aa0d8c3558b88807f00cc001803f13ce2ccc03380cb191a299201fc0330b5e000c01f811d19b627d406589bd02ab0144352411d836e0dec15d403f8066000c545803f1a460364515403f93ea348c54540338b5e08dc0db806300fa000c019803f166604e409f8133168e2a945a98adb01e233fc6808b4d16aa061408e8b5106c62d3c1e785b5191e)))) (q (q (ReplayFast.packedGroup 6 0x158c34c861f0e6a0c04168870283bf1d5c3ae854d0de61c642638745140612945e8872f07ea1cd40ef44a580da019c0fa81f71431077e3ae8a0303be153437985630d32187c3468c350d1e192c38c86ed0eae131c35d806d00d2019c68d85030afa137c24e86cb0e7a12945148301142615b46894a2980da019c02e826303f216b46818a2894071d7437987190a9a158c39a86990c3e02ec05c806b00d2019c38182d106060bd450181331601281e13d82df05411d1637987190a02346c39ac2e10e051bce376875d0eae131c2a6858104e21cd428085631a361a5416e86750616139415f86f28e6b1bb45f383f50eae1cbc27d86ed0b021d74263854d015600545aa8c3f0662074439a85751ab6125c04f46ed8eba1d5c263854d0dda13f465e46cb945e11b439a84610e8a15945e68101020a0cc43658a070e5d331628a822a969f160c5a745a7998a334a064c0c90b4d03b60c280ec809b01346334cc98a8a33226c4c4850bcd361e33584dc897b11c425e4d85850e0a5a6bec1d109b913062608562996b020404383ba973b0f2c23b8b9c98430a246104bd5827204b44ea499f8a96267a5cdc405083d2e5e2ae8cb49533142c6be8520938f2a644f78b97138d29d6100814905950866295857c842308445ea8a7504322e6a4f0c08713c1360e17182e11081360617082c89aff02a405a82769abb030c6ae4d7d848609242794d7b848608325ffc2c117fd35e616e8d1a9aef06540924d7597d229f410c8ba6992f02fc64b4d7382662c626aec0b104ed2ad624985749543160410b40cf8082033a4f0c31d006127364f08ab5139a04cc5504d5b84e208aa576c25505ed27864fc8aed13c127e6096812f13f134e615c82b50336049268ec2d71a392fb62be8c631ab9287e50f8bed03f22f02699c0ad1a7111d6303868308ea0b224cfc555133d331e16882e106052d461418b508bb317641594b8f99f62692508cd33198e261245acd5b116927ee50889fb171e2e526b8c93505c2240a6b7c2b901fa1502610c55d184135b627b850b041935ae08480309ad30a14143803085130a246b44d61889211042a04a119ac228426b4c28b0061284e509843b13a9359e12981ee9acb247c170894e916b23b417388b49ac72d0c14c8285006135860fd81f514012fe6088829a978f1574208828b0a8112be5fc84af07aa06745e34d5f85360a6414182c09637026c58d4d5d8aa62372616c2e1185928465d88b8f142122b647082e71159356e17182e111511ace30086b281eb03d407b85409ab3152c69e4d57987205d26aac0fb08b5084e0db82129aa720ec0f089b09aa312146204d4f85c2346a6a6c2e3186d352e249836892f311a44bc4d49802a008c033806d06860dfa4bcc46712f1115622d86af08a9351e24984c2933f154c4cf41178aaa045a62ac49f18a924de2028403126d31562038c549a8b124c6a1c46f0bc1316662c86809a830b0414a4d3d8aaa155c4664d3b8c6a19022adc4070ab534e605884b29a6f34dc241848512b134de4c2848912d534d624e8bb29a671014203897e9a63120c4d04b71892e10a221fc4671329045e3298c35080e127c21f857d022e2dc2697c46910fd2c7e2418405163e0a6232bc657087d16662a58598987b30f426b4621885a0cac26e45d788da175a2d1c6210b4519562ca85668ab7156c08d865508f534b6171830094cb1554203849f14ca15f2694c4c70d0534960f084e48cab195421f4c23805e104a60fcc2309b9103e0a48c1e8653103c1aa8328996b103c2a04c5998b211ea4c0ccb512a612144c04d238aa215344634d1f8906269268ec25f060134664d2840513153456241893e983f120c60f4b93816e02cc257465f972615ea2bcc49f0af1195632a865e9a17014404e4d07934a12144b84cff80a2037c04e4cfb893e266267ac49f13292b6e2a18ada8c3b172430e4cf38fde12344b84cf1924a12343dd4ce5891a1dd2670c96d091a1faa66ec25f1891334e4c084870fa5333628082570a41332627e8632998f100c4c94cc58916331232cc4fb06621962662c4830fc518461988610997b074c61f4cbb87ea2e8265ac4830912259225cc4910971321e64386709967131c2a68c3e8cb3151c32c4cb1811205ba26dc3f7097d12e61fb84b887470e8c5a384da995f15342b14b7b80a6028a192c32516f532ae23189948c7b022c344863d0745328e65187d3091a254a651c48909161f2264dc053013d324e3ec848d12b1323617183029913095c1124c3d987a159a643c6510841320e16e830098e30cc462dc4fb16a9314e62684d6989f09542904c418aaa127c6214c2999f61582613c55705c615ea612c41f184719443384c218822150260fc4050576316c20c4c1d893e265a60dc0db1941306608285648b3316642b04c1785c22472299c4c70a65305602d83bc97df0cfc1de4be784e22f9255bc6330c2507f60f081fc9523062c55b421383162a42108c2110425163e06a858e954b0b545f34157831a055a457c3d11549033e06788ae88ff101c23f467d81b219f233dc0d70cf519e611d8678961b123c5864be380b62fba1c1c3c10705032e0cc8be2807b00f40654ba189322e82353c5810d4d2e3607c8b8c98270b8c631403f81f200fa34dc0e30d350c7e028831e86b7092c1ad411d89be0472608c4710971) (q (ReplayFast.packedGroup 6 0xac4116802b03dd35ce09f8a4c856328ec11b8a3d046228fc11e8a43047e2944116817f05ee0bd41458a37061213ac6b782b11aee28ca0c9c1931b9a0a9c52146dd82fe0492350c125146518c61e382410c551636521818f1466062c51a80f902fe30e21c2c3d109be0d3211dc1f90db9004e523823b09be28ec1be8abb149a28e4009867c8477291c18a83c3069a32e4321867c836b0c541e18065069a04cc3188a41146611140da89c519a628ec1538a35047e290c03d8d72817b37c425583d100ca08ec03e85b30b5a16dc05e859b0c62163426f8a3b1576301c51c829d007201d41c28a33087636ec350458d80fa08ec1e88065095616d464785b70c6205fc2c682af06a228cc2188385147636f409442038476080a6fdc51114a112ae06c8a3683930d7c522419d807629120bfcdfb14962ebc5198195146a01ec0bf81c91476018c51b80d90336290c11e819d0956293a6fdcdfb06f626e26fdcdfb0a1f143c5284e098a3a28fa703ce05146d380606b8a36839338046eb81c89c033804056801b189628dc4dc8e05826628ca5d7cbaf1c0728dc6f0c1351bc1380605f81ee9bff29346fec13f146d37ee51b81331466066c521819d0aed377e1b18a4a855f10ec1a841c9817e07240f641f387c60d620dac3c3048a03540f98ddf007206d20f9c06519822b040f781f3147a00ac1578a431bc605fc0c58df9987228d26efcdd9070b091455d81f31bbe28e20daca3914820aa463d412b87820c5c1c24013808e0c5406c83c300ca190c3238cb90e32054451984310866293c560819d147a01f40da823b002616dc075812b0306061451982af14852ebe5d789b89bef04cc6fac123146537ce218843b1bb937c60c38a369bdf113c5274ded86ca292a6f5c08714920dec5258dbf86d636fc5234de980ce038c0624de7830a08cc2d6415982b228d26f1c07d047218aa6efc1f714820aa451d4a1d814e28726dfc0d91bc628fc6ef86431b7d378e6f18a4f06ea29cc52280e301b20f041be8c4b149a00641f3864319721c0c38c8431146637960ce81249bc70dd453980d907820f9c3218cb90e0610cc6f0c37d1499377e65c87030862377c0c181811466334c51a4ddf957a019403f83c101b216b431f80d91b7d2af6116822f046228f455e8a3a9bbb04ac51941c9837e072414c4ddb80ce344468b8a3b0d3628f26ecc0d500e9036e06d83ea9baf0aa452045e9847617a26eac1f91372374e3228dd186f6292a322c23f09be0f4406d8dbf0c8a19942834dcf81b608fc0fc811c8cf30f4426f807d047e018c1a6862f1972323c33c829d1b9e37343154dcf81a228da6e6c03f1b4728d40c08a368d370dac5238375148a01f411f806309be0f4418a8a3714821a6c521837b069a368c5254dcb889e15de2bb8a4e9b93015c08a4dc788d2261a60bcc171299360e49882e111fd2e065c088b305ce23a25c0c2e305c2229a570cd8310860b9c42749ef970227bc09b8ae0952722c417388e6827b04dc09e813f152534be69788969b8b114c2a04dc3824237062ae8458987f12641da4ac794e62b1a565cc3f15960e5c5254c3f87360e4452446a981aa1aa461f4dbf87860faa6dec29d0cf130fe1c88c3e84532b0455d82289b77003c1a54db996ce2bfc0998a008b5310142d484789b6f0b8417188a4875b0eb46c64db5891612344ab4db38806118c20d4db1880a041420d474b8afe1d2a6d7c47117e936b62b8861f198d36ae05a80b305e936a60408085044d369e203847a8423020404282109b4b021c04284f69b4718c46b948fb91f6121c24187a491f71ea424588fa9b43243424387aa9b3f1eec243893e9b3b12343d54d9b87be0e326ccc229168f037c04f467798a20c421d2c4fb074a2d1c26e45978b2e19da648cc9109a935562638aac8c7713ec31d4417808a105a692c5591a49322616882df185e0c041008c8898930b4462444559aaa11526cbc051014536561428294984330840184d9385ce1544564c5951592337a2cac1e10b29018602f806100ca276a32bc5550cae15f26c8caf5091e11ac02c8426858f0b9c13d82c69b1f125c2164c0d8812303208ec3d1023935ce0c280d90b6d2c4e24a842e93af0a4c18849d593ae04fc6b949d193a204fc0998b1293a3363c4ea46ed93a204fc3764d8f826a285a4e8c9ff026a27420e7c1cf041936361ee8b849b170c6423b8386938304d44e04bd5832e056a56bc18515ad0b2613d82c8938b067409446f38de62f544e24d77825a2902689c79b0eea07843f6424b838e092c0f64d0381e2338c0914cd381f235da191c3db06460d6265ecd2b191b0a0c15f8057052d317600580110d153136078812684cf066c09440d381a6099c03a4c3f87820fa2608c48f07f215fc6084b018916041421046558806118c32a4af9822231aa517c2d9191928a648a82e711a5286624a83bc942714045f3445b8822116a501c2bf18d51d862a182d5091a2ada3aec2bf14f51d5e13887458b020c3a39ec05b13c11cd662e847a8b27155c2c98c628e5f05c40ac45b180be16c238cc3c3086a0542381c3c906320d2a350c1910d41105e18a841706651bce09c8133152d1bb60998af88dbb034c03a46cb991e07aa35dc38109e1165613d82a08a0731345e941df8dba077c3b044a58b2a15820efc75d0de61c640ef82570a9a) (ReplayFast.packedGroup 6 0x64c0c88a32836701f453c419d802626e40ce8a4103ee28e47048a4b095628fc05e806d00be05fc68b824307c20f6c1f18309149e29245288a37148601fc11f8d04833b382452584ab147e02f403681e902fe29040da8d17033a0efc1f083db07c628e45278a4914a206cc03f8b8b047e323c101868a836b29047048a4b095628fc05e806d03d2004c4dc805f02fe28f403e82370bb6330c64781b50dc603141df83e10b6a293c101c19316fe28ca0daca3d00fa12ac00989b900be09241238a5114861634318419d9c12292c51f80bd00da004c4dc817f1a2e2f8c1ed8a45149200ec35440bd8a3a08a452381e9002626e40bf8a4b09560f0c05e8a491a1e32e4321819d147a02146888a3b0a220fa45288a73047e094c5f181f71471067652381e9002626e452580bd1492343c3178c8f0406067451d823716ea06d42c78265853a3734519419d840202f4114817f0339080e10080bd1492291c525822902fe080c51d819d97ba067427c420383d2004c4dc8d0f0c5232b40db82370b1e1444528858d0406091c6844245853a0a7c6ee41b58786004c4dc84ab00be29041848a430b1a0a7c6f18cc316e902f6114817f010e344451d8a4b148e004c4dc851114a208fc12981f7147202f4138826f004200540ed40bd8a222944525851b0aea004c4dc823f04a607dc51c8243147a02f452781e9075a291418a867914d206d451b424384862e42114ca4703d20914288851d14a2292c13282291475099610783bf002626e411f825303ee28e410e8a3d036e17a2129c013137212ac08e424583d214445288013137214745258d5d00c605fc1228a3b03d7290451b81eb1bed091600989b9047e29041848a37148606142c78a4907ba15da116c9b71bb107a60f48a3b0a22294426f8a47002626e41b38dfe83d305fc1228b5703d208a46ae41e995761d74603415998e607ba009ca370026378451940139ba228dc031817f002606046fc4013946e05fc0ac8a3f01c637ac11681e90026294452783dd1bb508b651b8dbf1491004e0ac8a3f146e37ac0bf81e914a20dac0ac8a3f06ea29140098a3683d30f7c1248de8835f018c36e415983d205641ba8a4482b30c541e18abd095629040328a3700c605fc0928c8b0862290c1a582ff0c5a32e42e6862b035e01ec0b0815881d7291c51d823100ca12ac1df806302fe191452883df07ca2924527807f063237c42da85ad0c56323c2cd8cb9069637cc219829d149a03ac1be89b88427301c51b81ed948207ae1548e0481f308c4031817f1982330c07c8a69053a048a0e4ce0107d506761298b5682af061c54e40fb830628da031c063146603ec70189b881fb099462e835281f7018c70340eb81d601d207cc1f9047603ae00281e480e7110c5344063845a03ac01680f901f603f451a807b03d6084c0398a51049209541278253147e290c51e8a3b1c020b14031819d148e17dc52784b11492055c1e58c9c833b00640f580af00e629441298a3b049228fc1168c4b1372018c700821301f228d403d81c90b3a33f41e483c31492292c11d83a7033907260f5807314a2095407c824f146a290c51e82c504a607b2039c3d70baa07ac0e48a3f048a28ec03180f9146a090c51e81b7042601ec11682b119fa0d645238b890d3601cc4dc435983d6072451f80f9048e290c07d80c3005a0d64225857687af03e451a81eb039228fc1238a43048628f4162824503db28ec0db822d195a081a0e4c1c91476290401582a903e107260e481f91baa07a44dc41c99c0207b452783d3039226e46e981e986d6291a0e4c21300c603e451a807b045a18ac65c85b5191e05fc0e48a4709be2e240f48011053a0d4c21881288393084c07c8a3500f608b42d8803b039107b60f683c707a20f5a1e6c365148d07b60318e01042607ac07c8a3500f608b401685b50bf2323c0f68a430cf628da0f6c0c3049a28f40db8b8903da291a109c0f91b4507b6227835883d707ac521817f05ee0a9c52041eb83da28ec03180f9146a01ec116818b03d60f3410983bf07c60f941ef85b7148e293c52486391b15084e01681eb08a60f3407c8a3503da28ec07d80fd004a007c0bf80c507fe018c0bf84510a8213ac109445188a212ca229c1eb079a03e451a807b045a062c0f68a3b00c600b407d80fd004a007c0bf80c507fe16dc31c8591195203ac52788af149211dc0ab82c5147a13ac2a083870632291c22981f2915f28d403184ed0427084c51e43ff87fe293c1e783cb148e2924258c1f309d237121ffc17f0bee291c1e18a4b07fe0f2452443ff87fe13a42a08451096117de22781f28b2307ac1e680f9146a062c0f68a3b00c601ec11685b307b2293c2c883c30782291c524844f064516460f580f9146a062c03d822d03da28ec03183cd0b66009400f817f077e03141ec8a4f0bee292c2c880e5146e28fc65b89b887b30f141e783d79bda291a1e6c01f004a05fc06384ab018a0f6452541eb803e00940bf8a5103d6031c25580c514960f5c2bb41eb94a203e451a818b03da28ec031807b045a0ac43158cb903d610c46e588af148d07ae2bb82b1005a28b452389c503da28ec26f806301f228d403d822d031616d4647829d16ea07ac0f48a3d0366375451c8a87147d0ac607d80f907a60f441e68a4f148e2924225832283db375c01581ec845b))) (q (ReplayFast.packedGroup 6 0xde61d48574854f101c496418f94b20a9c52e839b164d062e3e187cf0f8a2fdc1bc4189979618a20c1c4d1041613ca0c0c1810312060c0c78b30830319e40c0818b15c519e656b8ad28c8b150c673407780f601da0abc3c101b2055c64f463d9926122c24487ce8c730b6c42943c7878e306a31bc19b14de325a316c07d045e18aa313c4890662321c0f6461d8c3a25d427f889a8c3b13f427d887a8c23080416545f9916613ec45545f78c3a2a922f6c289006213445a945e385c216d22eec1a90605176e2548dc28b9b040457a45cb827a04ec4e0424785ea091c62745b5860633ac66f45af823e03fa2d4c7a1090e23922cbc7350591165669082e105ce1e4a2c8c4090d61086617082190955163e61a8a8882b314f40ac458d88d2254a1e4c3c90acd161e0d487aa847308f411c8bac8aef0e541cc83a1151910f6203849f08790f8627d83e08a3f120c6d84013847a004a157c3cf055d145624185a882570e44095450f8442319227cc2710449136e2048d90809b019c02643798a8e0de225ccc6f17d912be1458d6e87cb0f9425743a389f60e8a076c0d701d912ce2aa8c54896304c44fc44ab85a236021e5c05718cd0e0e1e58391070634ec33f44a5832e2882229c57f0971114667484dc889f15642ca444b892e3032221c27b0d0910ce2a3851e87ff121c0a58c5887c706a466343e1891218421eec543156d0f6e2638d2487b32d8466343d78916041432a43cd835230cc1e4cceb198d0efe2bf849109b506462c08190877b176409143ad85b6022c24685ed04350ade03e8cca84a3078408d82a482b30adc15c825102b10e9e26381ec86eb0b9c42f435d84f61a0a1acc3c307d10d4e2628527162e13ca1a7c0ef09ed0c26201854f09490b1628a8574856b0ad43c082d10efd0ad616b82d30f410ac616d82d510bd0aa6512839314450a9e52c8b1c853f006c015811484ef0f2c513426582f201440bb42538b2a165c692424585aa16bc552409f80a2027a121c4ff09f6223211bc02f041a093c5f04229845208dc4f681f716c908de0fd81f513d508a65ad89e903f22d62109c02b0032076a103c2d51545033628580cc840735a414c41ed86622f4a0f5c573077907a6646875c83cf07640e4c10d053106de14182950be2076408f8030836b06a4181861f091a15c20d9c5290916147a0d7c2d905a21ea20c9cbd7032611a44bd419d88d226220c9cbd713310646138830a831b27544f7418585b613fc31e417f867a2c4a0a6c49f12190476173827b0236119c53340fd85320cac6be40fb88060cc4244841881f30b5c66440eb83b2044c14c40e9806230c419d8d8e81cf347c4c540bd8a7a14d415a40a581e61cba039c19702e9018e06c8a14802300445d78a3280270a7c0f2401180e6031c00989b900be018c0bf81af086228dc0528627002237dc09f81ed1482293451d82a7088e290c5238185047a161a008c0730022039c52581af07860f146f78a46814b18fc51b8013137235cc0398011146e039c52581af088a19f45274011835e00445238447149a004c6fe89b8802328fc05e8a3b0462004c4dc81f9035e10c4052859b0c4e329c07480fb03ce00441a740e9802603a403940a5802626e451f80bd147606bc21880a5149e11146ff40a58462004c4dc81f9079e37c403980c7002626e402f80fd01f6029452540bd80c605fc6eb8122814b172c0008dd880e706345d181af031a03ac523801313720294519819100e6293a052c14d149604740758a47017a28ec05280131372111c07c8643039106360a68a4b023a03ac523806d014a02f451d8231002626e40fc8e0100c605fc0c98a3d0366291401d818d0b62166c03f8009194e29240f283db053a28840ce41b381d60d7c5234193823a029405e8a3b0462004c4dc8e0100be01f431580131372029405e8a3b03f205345258cc1031a29140758a4706ba03e20c6c03b1bb1053607583cc823b004c4dc811d14d203ac523814d149e0f146ef414d81d6291c2218ddf01d6291c1e08323149104760758a4700c605fc092844f07b2293a07dc4df0a1d03ae0758a4b0a1e004c4dc80a5017a28ec11881f91c020472075c345014a02f451d8231002626e40fc8e0102fe373c07583c314a2053451e8085049e03140348a3301f61ae402f862b0b62172c6618005023607920a6c0bd1476004c4dc80a503f208c41e18dcf14a20d140758063036e064c5218255036603ec51989fd0106021c51a8a49031a0c645278d0101f2178c31b8207029a0e1a0d9c0bd147606dc03e83c3002626e4052823103f2380402f806302fe18ac2e58cc30862079408d86a0832702f451d81b700fa0f0c00989b9014a08c40fc8e0100be018c0bf81930c56172c6618431048a07920c9c3c3002626e405280bd147608c40fc806302fe063c519819303ca1774653859b0476001c0928431157d064e0c78264817b004c4dc806302fe07aa052c013137228fc0528213147502967048a4b147e02f4036817f032602941e383c114a2292412480870189029651f80a51bf50676521829f1be9029651f81e9033a28f411b8e09149612ac00989b900be06cc0ce8a3d036e290451f81e9014a163412383090a2209dc528820f0bd1064e0ce8a3d046e004c4dc8a411c12292c2558a3f017a07a402f83bf07c20f8c5278a510366) (q (ReplayFast.packedGroup 6 0x1761b48000800b001414c40378a9a1912002c53f17e9000600283df000206a40ef847117be2a3c36486d10d9e1b3463886c680030f7c000803705c21c3201bc72500020b04141806b00d200dc15e855d0e861d942a983df0e1a331c30b8c350afa127c3a74037817602e417a40018a961c9400284610ace1a6430f82c105060f7c03580690002095c28d8c29060a0b6416882dd057a15743608bdf042e11ca000c001000a11841ef806b00ce00dc11481d100ba2db4392800505820a0c035806905ba0af42ae84610ace1a3c32583df00da1cd42398a8f00ea13ec38440758e521cac36e86c680db1c9400282c1050601ac03482dd057a157429b81d100ba0a4c23085670d1e192c1b8806d0d9e1cfc55186dd090210b439b406d83a20f7c659870880bb0f7c2b682d90d9e32cc366403797be077a009c5730a410016392806900ce00dc00282931399001601b800100ce00144ff893d0026285a002c05d000207e4009800480bb2c2401bc72500d2019c01b82930b9604c201bc013000201ac03480670452274409f81350dda07d44e9401383be14742f0874b09223522002c00100d6001409b8ba503ee2ed2002c06b00d22bc40fb8afc80031b7c0ef846f0db61b7c0ef84710db20004002812d0dbe118437381df08de00dc347864b159e122454786d6800b1b7c0ef84710db20004046811902361b9c2a786df08c20f7c0ef846f006e1a6430f86970b7a1a3c325868d000a150c036806700ba100c03a812f020e1b8405581b90026175435c8589068e27ca055c0010dbe077c23786e107be11843738005006e1a34347864b0d2e16f434c861f011a046c03a8107080604642a7854300ba0c0c18282d1046206e40f285d505021a0c26686b90b1101d62a78075028d023636f81df08de1b6a03ac5430f8a2b3c201823d0ade06e420e81e5060e00ec038cca70b3608ea01bc5611456153439f400987860d2a002c1df07f21af42498d3500ce01ac000800502661b7c35e849303762832002c6df00020014392806b001204bc5b78aa701aa0a4c5ac803904590026035806713d50016036806b00ce001400483c3140a04cc5b5400980d6019c504813316dd0016036806b096a00140998b6b079e2dca002c06d00d6019c50683cf1409000636f806d00d601a40008b0303be00141e783c3161612d4583400580d601a4033800113a61c941ef8005035a077c09c8a9505262bbc01c80750b42191c1fc83eb160d0016035806915ba000637086e70dbe1184036806900ce15342b086970b7a00dc00089db0286137c4f1837706e2277c4ec83c3008a0c5408086df07be077c238846f034e06b437384610ac21a342a1806900ce017435c86db0db2144408184030de606e41188c9880031b7c1ef803703be069c0d6872500da01a409c8001000a00e40048a9b05262bca004c46f06921b6a002c6df0dce11841ef854d0ac21a3c35e816100ea16742d085a50b9e191c0388005011a0024392806d00d22a6c1498a8b15e5023636f81df0dce1184055806d00d2005410780a1071e0fcc00483ed164501c6046808f09fe0b5c2a1846100da01a4004863306ee0e745914009879e1382002c06d00d2296c1e1837714bd000636f81df0dce11841ef854d0ac21a6430f86bd02c201a4000800500ea1684323800900e203241bb83eb14bd032603a859d0b4a01e4064808d0b620b5c11e830080e31b7c03483eb0289002639286bd052601c2002c72500d200e401a801105262952000c1df0dbe11c4373846107be15342b086990c3e1a3c32580090002001401d8141047a08c4180856f08421b620a0c72500ba18ac661871103c9002636f81df0d7a124c0a084df0dce11841ef80750b3616742d08ca70b9e191c0b885b1001235340f241718dbe1c94373846107be15342b086990c3e02ec034823d0462078c18082d703aa0fac0a2829319de2a5a0a2c37715ed050635e872500da01a454d829302e22bcc56c803900f616c4118823f161e0b14592403780da01a457386df0dce11842a685610d2e16f40a28141006e1b7c034837715d603541e1822c8d7b1b7c3d086bd0e461b6c37383d70db11c8e39186de92eb14fc2164175814205d236fc6e10dbe1b9a098c06900ce04f44e7813113851b7e36f897512f526de08886e292f701b4033837f07f2077a4bac4c70e4a32bc347866b0c960cac26c8b5517a607442b582c10dae0a0c19e82990db204042348420927b01ac03381fb03ea282a384c2e10e1122be29f84ba9137026c115450389f6131c28147c588c628ac34786990c96187c6348db28f4311bc0ef472583be1c94555801f002a2f7c08a472580d2019c0c6872388e2077a38ec1111642363a38bc57f0e2b0fe42904711853a0b02361c1fb14150f7e0ef8bdf07be1c5c0ef872500da019c1fc846f06fe0cac38e872318b62a3c38843df8e4a0f7c347864b0d861b7438a87358e96077a1efcc330e49073e16982d50f1d016e0e7838d07be030c10684f28067016c01941cf89e213dc12781ce8e5f210416d87908dc7125c21746dd891604146d942df85be2b22358c48f08251aa65c18a8502ca2d2a350c7e9093e1f8234dc14b14c90f46699804286a30f441a8468b927a127c4a146858a8a151c4c7467b88e2123c2174679986210b231dc489066218ea1d4cb971841) (ReplayFast.packedGroup 6 0x295a4eacbeb0d8713cc27a8087015517d636185f513fe07e45d246c3976a1b0c5cc49d398f631f4185401d805a007408a49d18da22a8a4e2c99d093e26a214bc4a5052d26fe08d8830937b046c46d49bb92fe046c46449b98236235a4c1c48b09061fa24bdc081010e0eda256c295052e015c25646e18dc225ba496c485091a1f8a471c8e3091a12143c348e38f06121c43947a991c6123424287a891c723c424387a28ee7238c49184870f651dc63b984830ee11ed63da84871259107620e8983090e1f524bac487090a1f2249ec7ed090e268a49bc7751257121c41941b383662a8a3ccc469125d1b7636e8795090a1e623c9c32307691cde39b879281df192c07744d58cd6192c26a852d083d118e23181188cf7122c33d48e3891a12143dc418b8ad6062a470c221076d22fe6988986916f23f408c88f28cf7120c3dc42a7926e0a9a0f1c1d703c5001633d842f03ae0012456c3f900851c760dc82948d271e9434941bb974206ec58d403397f20444019871c913f074c428485d85a20b5c428479190c20b4c46f41758a7211541aa81b8825304a45078c4d015a05d239bc2d905a21e422aac7eb0352251216fc54d05bd10f62aa843c86b303641ac4685960a1cda00ac4970029148e2a1868484a715641294185891a06120d9c52303650f1e11a83c68f4b035c6f34063830e018a31cc7a505aa18e23d2c7a505a61e123dbcc4d1b0a049a3bec2d50ef90ff63db83fd10b9218e44f886305a6238244fc2d705a2214a3c9c89f05aa1e4a434c7bb05aa239a42ec7b711c5213e42787b305b62182427c2d705b21e0a421c84311be0b543d9484385b20b443d14841835228ba40dcb8109fa2b823e8c42f16191f166db88ac8f4f2c143d0c0210e5612ea310c1d1052618823b5c4610986064a153c2a7125510be1a08339094a05046d74427884e10bc20584a48da31b443b582db0fed1e5e3f582db11251e363c687ad05b6216a3c6c2d305aa1e2a36dc6db0f5a0b6447446db85a20b543de45d7892e175a1ffc407093e0ffa36cc56118521a3c12b85c7196208aa36bc6db091a1b5a0c5cbf70316123424389508bdb12143b9459b8db236d42f6418b8ade2fdc2cd818a8ef31ddc24688228e9f0b54183470d8faa36cc3ee46cf8a9e154446545e588da1792341c68309f117562ea82d705a221722f0c6cf0bc114a62948aa28b9f1c342e745298a5215442a68d230e9e22fa3b2ccab130d1d3e32c88d88e8730744d1473f87f215fc2388d468baf04442eb45b18b6225b22e7c5cf0fa91b666da87d68c07180c36c87bc8e7b1cf43c682d510b91cf616d82d30f5d1cde088871d0e6b0a5c395c341067206e222ac53f08a91ca614a829b021a06e2392c07503720a5a391c72305ae0b444204723913e0b4c421471199ca2082386c48b09121f2a376c2950dda0a5a384c4690fa5119e23389048ddb084c6e4426f850a09ba35ec6bd116e12343cb46bd891612243ca46b98d7a122c35c46e78ef2123441246e1890a268a36fc683044903860708c9a8dbb123424388b88db71f9424287ca8db30b6c43446d7890e259a2bdc54b0af51b4616a82d30ed11b3e16882d710b51b360788de48d9321fc241888a8d8f03d408a46c192de12244c446bd903612343b846b989121dba358c487091a25a234fc94703521fb2341cc9b044d19e6233846912f9180e16b82d90f1517b624487cc8bc321a416988e88bab21ac16988ea8a2f040435542b5856a145c16a82db109d174e017801d03b5173e24689548b9733d44d045b18912261a2cec2ed057e06422cdc4850fa116466d7842b08da0f52140c0eb05010ff616c87a6818b0fc41fe80c4894b044c25245898f4e127c3d4451785b20ad2270c48312191336079815c896b127c5cf44af857e2be21d6c4ff07591296085803088d7097c67b4429890e1a6a20ec48b09061f921fbc501186d0fbe2578d3887bf309c6668d2c8797076401843bf85ba1d5a1d4c46b0b2103be20280ee86bb15fc1ae439d89f60f721aec3f7069f12442614265892601742dc86a713ea067c0cb8b4f077e05e4132869e86930b4c6644347813612640bc43338236127c2c943078296121c58842f58a8a2ab2154c42d00b6103420581d903ae00c2144c28905520e4c1c88a7e8553300c1cd8a8080d701ac4df8391073626f2144ca8318120e5c602428183ae0502139ccd302ed09be14f82988003000433c423d80020ea211dc0010bd908b600083ca8407000425241e580020d3a0f1c001040506de00081b6819b000406641df800228720eac0010e7903a600080e8837700044f041b9800235a20dac0011ac506b60008288834f00045104171800209ca0a2c00104dd031600080c4828700041f74031800200c20a0c001186104d616c81a9060d04c616c81b482330f8428b40bb88d202ea077c35d09a62f3206ac5510c8903260158c2281770f842e940b98a8202ae00080ee811b0cec3014075800204346b5406d81e20492035c2a9137501a618a833280cf13ec6c4405d8b060c42000c00103bd016e4ba82988043044425d853f1b1d007e08d818e802b044425d853f085100060008583004215d4000874b017602e400f801509260454501802385ee1d5a010c023003e01741fc8491091e352423786b1002a124c08a802103b60a6429c853d00b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2b6a02dc54b0ada15ac437858100b6064c2b0868f014613ec27e8529103a03de43c80f39b262112051c8d30ac21a342fe856b10722764082825080b70fe454c8a5109e6140402d84fb09fa2114179885080b719e451384b7093e257c443402b803e14fc14287d10e560a1c09381f100b60a3c051802b07661e34368873d196607840e98aff0236364c42a402b8a9600aa051ca0f087e028a02dc54b00b610ac240846101462b6c3c686d10e7a32cc0e982068147283c2e58a290b31012e00f82870146012c6af40a3856a152c3a58a4b141e00ae32c8644803f007c0bb80f7003200b4015829901e603c46a08b3b0b02062c0518119054a157c6ac8101014615d436384c50a46284424d89bb07f2104c0f9837f08c2189c460827b0a65062e671826919b602bc57440f782ee007c14c80f70202062c2af854b0a8213140d983dd0c720ecc3c681f78da21cf45aa8cb31b260cc444f41b390de158c32a868f12be19ac44381ed10e105de5a1801e82bb3674479411991521ec448e890b10be23e4408811b03a6022c52a40c9943e03243f987e90f3e1f843e7854505ce3542064cd590192151434085fd023223341ff88d0823309ec173830713260a8a064c74f11b626a44e2852505ce052c2cb404b85e2365c0938115053e0b0402581f1019222d45d38bb714362c540fb89be819307c416082f1056a03245d38bb714fa286c0fb83d71aea08546bd8bd88193206c2ca401f803e032424d85090192007c17881b308e6064c5ff40c98532157c0898d410b0215d421180b8803f0a646cb81011a8205dc08a801d009601641fc826f03e2062c093858302ba157c06484c5082607cc1bf8461023218742ac8a111376106c32786490cde17f400f851109ea0e0428a882906120a9200fc61d098a0c3c5f282dd09d2110c00f830983a6135a08cc54b0ac21a3c335864b1102274456d86390f1a1cf408c8309181621c2209c4eb1af614820bbc7391a8103262a0841301920c9450440a1842605dc0be8053014100de01b8ada942b09bc0f746598e22338432c81d311c500de01b819c8ffb02ac0428a148ff70fd41bf47699a4e314411343d78ff61da43fe83d7100117d63bd88270116200200fc84d1112007c43d41f3864607cc27a424b844a092c2fa4a59960a044415483410672078e0f180308ab3148c4038811104e20bc41b883d0ab220fa48dc89905a6246a52bcc0b1a5d294e39788d2931320ac2348a48916f262408c896e8efb154445b472f9186046445d4559898e10142ac827b0e5d15362a686448e5f0cc464843b38e5e0b4c3be424d815e09b412686df044e0ecc2904a1f943e1fa424287ce943f1234243896a8beb287c14685f494a3083453b826e937b074c505482583e22ff46ca426784ce1d5a40ec5430232158440e88250d1e100c694453392d61f3c4bb85330a3d0a9669e898f107a1fcc4d9899d11b6078413d8b2b137a19242fe82a48a070cc428142518fe209443ee4a4f81d60a540eb8296949b03145f34a4b9072234c4a289ad05be24524ecc5610d1e192c6d9895f110e0f84438495f89fa13fc4af4829923e22a44ec890a8ee31dc4243848b1051276608d81e113b1292641c8821023220aa4eac21313a91966679865919c1081e42c82070f1129164c5833112e101560be805502ed23b652287c105aa23b24c9c11b1325145666a88910a2a2212122c48704891cd623684090e6a10aa4e5ca9f1395291e1058a14937b26f44ce4a4585b20b443d849ed89e613d4267838c8de71bcc55489ed025e2b7a521c0391bb129060288114947f03342794a3d89fa1e0a293c527141528ee26384e490fb1dfc24588528f0b1e14245848710f911e623c8c2b080a25f22a6c54d0aa2235202ac055014114a62948cc909f6214251cc8ff121e30643d647858f0a120c3c34a3783521e2251ac54308d210145d545958b2a0f722eec61f0bb928ce6db8a92945b1f143f74a2b820a1f2a513c24312cd289627d84fd10c128662a28d5491032204437401380260ed24adc3f511470cf450c46e1866230940f6465999661b822d4c4890cb1110e48e88db088626722cac595090e228c17182e70b5121764ad885c944713fc3e54a0d82262832510c1a90f45287650e82e705c6237a50ec8a105c222aa050c0a102f9285e4b48cb312cd028605080ad1871256e16982d711d9217642f82d110d908de267823713f11ab629386ac8f2321743c848818b1636cc121895a90df220427d84fd10dd28566cc82249103220427f89549307260c4c284870fb11ed633d87b4941f13f427d88748f8b06a44a441b3916a1f1423482b50b2a2b845c088b50f8a13f42458105036528360a087d0940b06e411b8a04941715146294a099ada13c24ddc7d9120622144ac89851376022c0a58a52940b14f44fc81b88e5311cc1ea872893ff369411e49f9871613da394cb8f181d117e29c853f08b311641b3845e88ab14e41bb836508a91c9601381da894f1ca40eb81d90e490ac62538042839f073c15887b08e9f1fcc4d4891d0e9e236a4f7c4990a1127ae64a8176828b12a42538144831f126c284406b831e01ac0978acb158e2b120aac2711ab6055463f830e937f26fc40349e383a60eb24f0c53f0816129414c49df98f22aec18549db99da0c4214bc1b9052d27665778afb042a) (ReplayFast.packedGroup 6 0x30d430f8a1d1a36140410883f907be1484493881304ae07f2108c56d0afe22ac1fc8c6c83170f7424085c082ef028c0bb80c903a232cc05181d10e96152c50b87cd1832255a0bbc3f9050a13f406481770e7221cc3c18551183221ba064c0c90aa213ec05181d10ac61a3c33584dd066232cc2e0874b09021f5c08c82d5120105764e4858f0cd1032605181d10a961d2c27d8cb30ac6231c34783311b0d028e025801f12da007c02580a30e962552051c01f0096152c3e58c1912cd007e00f80f300961b6a00fc04b0dae0f7405184ff003e0574079804b0ad62514141856d0a96032414c843f0aaa04041e486d90f59057600f80a3009603cc0ae8283053204040258cdf0d1e192c2b582110e96062a108c74b0e1905763a5815c8193012c449401f81460324079804b003e2e04367856313ce1a3c34c86070c3e08446448907093e243a108c8cb093e233a064c0f3009617e43de856d069223a2051c0a300960dbc064874b19c1007e07982f100962e0400f86ef1afe08421b7c04b0b9e0322147c60307b90326079804b06f5028e1b7804b01e60a3c20480a305062d443a58555019203ac5a187fc819315b42da82e10191028e025828f0e9615b41d98915014620e2147c36f00960f340c5c56d03160a3a1e6c04b01e61f546af85170fc90ece02588d286f71b6c1ee436f81e6012c1b78945102e10243908af509b6042c0558b511166252c6c988e886df03cc025815c8693205c051876082bb152c49887bd18322502025c0f302ba012c42141dd8e962492025c15d00960a0c14c834906f60dbc07983fd18661a3c346865d186a0b4416c80f307fa0ad40898b430ade1ff40d785890af20774615437b82ba03cc1a4874b10d10dbe1a480f300960574141829902262d0c5a987fd05690d260ae80f301762772100c54f08c5059e198841e82bb03cc0b3836f04020f74678815d0bc606a43e4420186de0d24100804b0506059c0798a0f01d62d0c3fe8b53124a23cc1e6895c86df1d2c100434982ce1f22100c16704020d241ee8487091625421a4c20102ce1f0c5fb83dc8403059c02580f304020d24490818b11dd0d262a584fd0ad60a0c1848349053204042a5846903521b621a4c18b10a10c2660c892284030a0c3e182990a2e1f1a0c5c1a90bc5059e0b3892d0739059e3a5839d09021704651405b891a0462025c0f30096210c02580f300b60b64168816713ba1d2c3d541678ada0cc45aa87ae80b703cc025805b0e6e059c16a8d930f7d059e079804b02ce27743a588e682cf15b41988b5511d60b543df405b8eda0b54404404b80960c241b7805b031615442b1868f0d32181c30f82e306920c0c0b38cd70f51062e079879519be1a6450e85dc80b70dbc184804b01e6337c1ee868f0d32181c30f818b05c60c0c66f86990c3e1a3c303805b191228820c5c79502ee2874450830104ae0894100818b11710dbe07983091156012c46f8d93124d0c261ce848d0612012c36e85510ac61a3c34c86070c3e0d2624082e31a3a0d242ba8c890afe1eaa1a4c6bf003d0c26079877307390c1e1008c2c80970c1c02588030aa203cc40985630d32187c34786070ede0f74517816719ae202a025c3071006154407988130ac6012c34c861f0d1e181c644880a860f0e7424685ec85e71e6c16a88a4858f25b427f8892854b040426a42a3891e12f214fc4cf13f10236205808c850f0b542fb42518a8a3242125c5470c75036606c836e82ab09c434140f381e6298c6ad84f904e216043ae85090416092c10b89e102aa0944290831f06ee10aa125cd5b050e09c428485810eba152c128852106ee0c7c1bd829908aa064c1258a48851f152c51c428787f20a165f382518a020efc68d41198a4e1912079c75d01e503de19884dc81e703cc53687a1003d03ce07b854b1312337c347866b01ee03cc6e38a57033903ce07b8cdf0d1e0464079866b04a2220c48086c10691094660588471b26214a079ccdf0d1e0f8433580f30d8221e41a488f681e7302c0798850823303dc2d8854b0232153448d821505a6245210ac84b1b26216a08cccdf0d1a17f451480c914a6113c4d640f79a9629b400f405b81ee0462025c05b0095081e12a830e83ef11a443741dd8a021aea0d9c4ff07b9062e0a585f28187030c63b41598a760562087c497021e05f20aac58102a900ae2008b50803f00ac00f417789f613f4422405b89f613f43fc402b80b604640bb802b19be1a3c335818b0c7206cc428846907c106ce16d8b2906621e8a0c5c56d19be1a3c33584090e7a302c5d4832b161a21620bbc1190a9603dc32287a90dba152c322848119be1a3c3358d9311c62ca41958c0d0b3503de27d84fd01ee214208cc54b0f1a1b5c32280c90146212c27f88bc81470b9c08c405b8da2028c02d411999be1a342fe868f0c0e346c4f383d30a96364c13d82c7054207742f484ff12e5032647a84ff10b5028e2b586b90e221de41d4832b16aa1b9a02dc54b19be1914347804b199213ec3fc402b8766364c39e401f8056007c0e785230c3a18f4344865100b6073c30e80c880b71ec44818b2b1215007e015801f050a14fc3e8861d039e032448c404b8ffe13fc411402b803e012c015853d04f2016c05181190b361ae435e8cb31b26074c43e41198a96191431c81f70765028e3c685cf0cf2)) (q (ReplayFast.packedGroup 6 0x280407184e5976208d41178bc509da2eb226dcb6709b604e455c44db96ce01bc05684e481b703945df83c501b6190431a84da89cb04fc6dc8bc1088e01b2270cbd51679136e0728bbf06be04ac5dc40db81ca2efc06383e7072629c406f80db17610dae0728bbf17860f141b58a7101ba1354500805f16ce03945df83c5018e18fc03b813f1b722cf45c68bc089ab03945df845d818e0faa1b5cb671786061c03c80e5177e0f14063836b0b5a18fc22e83e686d7017c1b58a008987130c55c445d871e0e4c22e8bbc898705840b284bd8d4a2cf2222c06d15fd0ffe6dc8139088a1b3455c40e581ca0ddc5e040e581ca2d9c09f8a00876301b455c433b827e2f020bbcb67140236e409c85bf1571039e1ff80e719be1a6430f817706760ec423584bc8763169c26189810d92135415f8c6b14f607a40eb83f50761135626180e701de22fa261c98101ce1b242d3856f067612f41a3ccdf05c21a3c34c86070c3e0d1c18082570292184459f44bd89c223f2000c4950001122e24b811105510fee48f848b07f62272245c48b107e074c4d9448b89160fee1fd89b0891720fc25e894f05c2227423586190c2e19ac3038c35060e26cc27e84d687f70fec25e8d6487f7130c3fa874b1322122c4d984150a8a12f44a784c30fea0b641fd8501151e25dc5f984fb0d5a0bd2261c4931a7e0fee2bf87150986247c25e894f04ae26ac1078cf70c2e30d430c865d0c0e0b84168814b0be612ac298852b037a197c1fd85e889872f7c3fa44bd923e130c4d589b30a8a12f446e827b0fea0b540a584d5132210142ab82e719ae1824305860d0cb6198435b84c505760e0458b84f089ab1ce44d844bd897a130e6a589b0897b12dc3ae81d114060afc25e89770fea22746cb808b136a16041d68257062112f665f89b0896f0afc353423b881208ec6e04397916a09ac5c04317862e0e5c13b85a3011d12c629d853d01fd069e0cf81a687b3155c15086b318c508c659581a907b107e6173844e81a72fec5db8a1b17d200ec11881f901a50dd61ba884c88c72064170881088af08c40fa8ad0814f029c11644558b76115a1dcc447024d0eae16b8cdc80ab125c5b886e3081a01521cfc081010e0ee2127c3f90afe2a1c290824f14ed0d4e5f5805300ae00640e0820d017e355a163ca0f058d0c1e297830706a50386138822709f22f9c27a83ab01c1086e2a284ff0cd617ac3198b29073e086a226c2d10bf505fe238817e87230f041c8867e827b273409e844d096204ec4e7444d827a27044e14443892e0282211c3250719107e55989f7025e2baa1ebc53707ad0f3e5dd83cf1785104e20083ee8823097c1d6428b982e1a6c48e41598a6a0562087c28b021d0ae662b858a82bb13ec0ae41bf837e0ae2200c58113bd0fbe35383ef0eba07a40ed8beb038a1604188827584ea28fa1ffc82b090620ca1fec0bf02490fbe176812105650f864cf857c87bf0bb418643d78a7614fc1f743cd8a8a1224281423b823e08ea1d9c92d07650eee2a2875e876725d44b2433b9a2a24ba14bc1d706760a5a087c4110b5d025604a810e80bb124c02e85b90446333c0bc42b99ace2aec29041b78aba0a0c14a81d718d6007425681b718f20ae21d8c10903750dee0668a4c8677125414f833b071608841dd429b8a7e08f2135c0c90536126407783b1188e09ac2898da917c20dea1d8c0c9053603bc58d838b010e0dea14dc29b019212641d8436f87160cdc61f429b81de032424c82c1188e2b3414d836f0a1a27521bdc2c1094d0dbe24c809718290d2624c809717dd0a6e6a0829b021a28120fec38b006103be0648581156a1604064821701de03244f780f303a2163427d8cb3033903be2c080c9042e03244f780f303a2152c2b0868f0cd60d240fe84fb12a615141b780ef0ef90dbe4b488f11b26207a1a4c9c9116d0ca61c58337099e0ca2190c46911f907f62a5872e839713f44de40c98396152c2b1868d0bfa0324547834905b20b443d541f18582293a0e5c54b0ac61a6430f868d0bfa30d4347860703fa03240f88a8f041e0fd41a4836f05c6309c69683030a02072c609818701ae309c11a83d30a960bc4190844d0a0e18543ad85b68643035c613823518260b8c190880d0e021c140f080d917910dbe2a58a8f0ac61a6430f8a33060606a43cd434983fa032454788b1128e07f41b741f183fa0ad41bd854b0ac61a6430f868d0bfa1a3c30383b306920b8c696830303e2035c44a82e310b20c866178a07089e0c821a4c37b069221221d9c54b0ac61a3c0fe8d9f1992219a1bdca8f019107c607c825f126d072e0f88ac1039613ca1b7c8e7102a28cc22743498a96158c347866b100a302c46a42f387e6124423884c284231d2c3c241fd819232fc0fe8cdf0d2a19d41fa821117ce14041a482d5101a0bcc1ed89168693152c3f684c71a261392108c1fd0192160417e8cbf19be0d2416d836f042221fa1b7ccdf019232fc0fe834905b60b5442b43498d1e19ac3c4877518161fb2142c88b090e1e220fec1fd19be1a3c064850909020fd466482850192142424a887f111608462a58c190f1107f665f80c882ef120428440c9819205dc41088bb12de364c4794177819213ec05181d119661fb43b089168193028c0bb80c90afe15d424081fd10860f720fec56d0afe074466f868d0d32) (q (ReplayFast.packedGroup 6 0x98c42c82e518d6076448b8101098e272426c8bd10ad623cc0b6816f052e05240448041012206dc48683d509421aa2015ca7b0003203448c8cdf0d32187c34b85bd0d1e192c141800103a2074c42c8299020200ac3d5804b0b0e04d40fd814706420814233402b8f4e00a407383210176029c2104001901a246466f868f0c960a0c383800101a207243d382990052039c19081010212195420d80ab00562412068ccdf0d32187c34a86750a961c0438287ab0096161c09a82d9071e0fd45b1830304ba098c172891719420f1c26383c309c50006406891919be1a3c33586990c3e152c383829301a21eac2c38cf910b207640eb8917098e13645e8832b11e6243460c80010051034640680a5019e131c48b40cf89b22f44053c32b197623ca052c8591816245a049c5fd0cd1023e4dc8998803f0e3c00f408385821a12040c33d092a11b43d381111a56084c5e7827313d6174203bc1d10f4d01be13d81a080c70f6c3b38ba880bf11c40028113141a00bc0eb871c80b30784003404f870a137c365862e807f20940034029930e262c01e80ef04d6254c27d88c3125e039c01480d4807b262c01f892f130e23f401485e301ce0f7401e887f09f6254c1a381a90fa500fe01e84b710fd00f6073882b130e13f40e9898b02320b4c47e4035898e072a014c2d111f9003e24884930145002e17782bc801302cc0cc84b10061001e5b38007001228040058aff025a09a455c400b80122804003837d178204ec3368ab8801301bc09c813f1b722ae45e080f100c62f0c0048447024a334c0608b3d06360c8c5dc8bbd06c611dc1c18bbe80130024037813f1782018c5e18139157236e45dd83cf007a003c00584ad082a10945dc803b03362edc59e807b030e03c4068805f052a07440148ced0c6e2a1c538820f047205946864029862a00ec03d818701a2017c5d882330f4a18ac3118cb900d20cd41a5834d09f610c421b8439024e0eec14e82c301d9002e0cd80bf01660f3c5e1818701e2034402f8161052a0444014847308821124053800a805305845db8b3d00f6124c2dc817919de2ec417f869280172ee41e78bbb01e210c42208449001629c402880b8801f00f4037813f1782018c1e780091786061c09c8ab91b7203c4068805f02ee04942ae8431088200a4538805101022eec14a81c30a1e28c411181df175a2ec45dc800f0c5900a607881251ac211042ae8b3d1786034401a8165007e022459e8295021a2be402781790052021c24c8bbd062e0d0c5dc404f838608b40ef832717720c5c5de403f88da12b201ec06f027e2f0403183cf001204e455c8db901a206540528a71007a0584027403d99a6110401f80f1006a10c42ae808317760a540e1805703be28c45dc820f03120542004c2830011003e65c815080130024538806f027e2f040318bc3030e04e455c8db901e203440bb860f007e31341dc80b3167a10c45dd83cf02ca2cf45e1800b177201640dc8313063a0d2c5de862908ee18d41c3400b967a2edc01a80791786017c18b8151177a32e46f1862b175a09042768bc4801314f429c806f027e2f040318bc3030e04e455c8db901e2034402f80510012066c0ca8b3d050631341dc800b08da1b1a005c3cf177610c403d8bb700a202040b08173001607340188313069632e4315823304822ec41628bc480172eec5d68a911bc6003c65c834a80130a0c0bb400796ce001c50080090675001e05680dd14e22d9c003816102d6059425e8ab8800f037453880e5177e001c5dc839b018e033c2d5864707d9001e00383611775001e06e8a7100122f0400580e5177e01dc5dc80db01ca2efc1e18b6701ba29c40048bc1015a0d6432186411972169401e8ab9011e001c1a58431086a1112047c0dd14e203645b3407796ce037453880e5177e031c1cd804106b2190c3208cb90c4a169438c8069082e023c57f8415157205845f8400980160d9c5dd807714e200245dc80e5177e0f0c1cd80c71a6610c45ed400986e601dc1b38bbb00162d9c5388a0101ca2efc1e180c70012190c0498bb907ce036e1c783931b1a2ef206cc0c7015a00f4261808e81270f0c1cd83e880ef002c06e806396ce0ffc500400b9786036c5dd800b14e22d9c03c806501ca2efc06c806301ca2efc1e280771402038c5d8822f175a13543218641197218d42768bbd06320e4c381827708762cf40af8afe80ef03945df83c5018e02c4004864307ce0e3c1c9839b177a2e145dc400980de03945df80ad015232e409f8db9027205dc5e08ab901e201b4218855d08820024189822d14f5018e5e280631762038c5008b6700ca03945df80770cfa190c28280ad19720d44157843115fe04e41d8407796ce01e407280d9177d018e03c806501ca2efc11a80d916cd002e06d8bbb1786002c5de8b6701be2ec406e8a0100ca03945df8bc3078a031c03b8bb900c60e3c04983e702ae19041198635176e2e7427040778722190431a812a80c72ef403f8b6701be2ec403280e5177e018c5d6822f01b1018e06f80dd01ca2efc031807704420d4c5964077940227ec5218b9480c716843238062801703945df83c5018e002c1f5406381ca2efc1e2845c80172d9c06e806501ca2efc1e280c70c8618fc65c836b00c601dc0058db9167a0d2c2188cd286d7037c27240db97860dac06d8bbd09b6) (ReplayFast.packedGroup 6 0x6a449f412385fa1072075c0eb02810466298865682270124089849d18222e3a089c04902261d2c1ea411382962d2c16a848700922cdc08982bf0232266446b840705ce165a08cc5830545044e3a587c480ff302c1fd407d806a0fea03cc0790d1e044a03dcbdf010101e608c80790246197403d807f00921bf423f86fe80f3181c03e85eb027e01e409186e916661b5203ec13f00f601f40a641238c0e048a08cc119028d048e091813e823301fc03d865d0576181c09f807d023105362f9870a828f181c09f807b00fa17cc37d40ed865603b209fc13f0227337c089413f827e1a3c32e86070cd6044c0a6875d01de1bd40a3870a829b044c28481510e1603bc0f482bf1406053400041518226054407781470de90546284848103a2160403d807f00fa0afc18682dd05960b3c2b6852f0a62135c23e8746829b01ec03e8493099a1a9c5f58b40828f01ec03e82e8827f1c6c2bf813f156a1b1209fc13f151e1c6a09fc1130e261c7c27d87610df1044e38781130c1619843a8876300f601fc15d874b0e75044e0898727024701ec03e85f2823317cc37f411382321bc43b18cbf0e6613fc08986d3091a0b6c03d807f06d2123c3a8873b0576151c62241198ec61ce439d81190c161c3c08986d30ec6160c03d807900fa0b5416582cd05ba09ec37b82bf14f6280c266830b19da0874530411980f601fc33082bb0ea1044e5ef8762821304243a58af907aa1d0c34f8b8282131d2c1fd8581061a0b743a189e681a7263460c89a6812f2f7c4d64095881a102c0178095006102060418081012e09ac0778925040200a2040c0ef0102025c49c40838106032204bc0c9012e020e0778082812f039c02d839d012d0206089810901a6039c27d80808227175c064410981a613ec07780c900660424024844b06562d5443541098052034c27d80ef06622d544a340d381de09ac492826b006621d402480e7012f09ac45d82e300661cb439880ef12de32bc4f38d1b0d320f4c282861f010215b418085b501ae061c64281e1058200fa040c3dd00b70b440004033806603bc02d84fd01021d740e88cb30fd9020601980ef095e034a019c0d309fa083c084803319be1a3c3358113092e04446af81d102fa137404b832b010226da089c0d30212125c10781110142357a019c10901a6083c1608032821313f42a5820f056a19146cf805b0eea337c34c861f08d63682069c0e709fa044c069875d14060744080810919660b4c1908567187a1a3c296864b08362402089c0ef01a7034c084c54b01ce13f432240d389fa0b5c4a38cb303a6205202dc4fd00b6074c16d892b07b9016e0b082db09fa0464659893c803f007c0e880d309f6042408982db00b5044e084801f03a2034c3ba87bb05ae097c66f821b0d1d0426069878909f6007c0e8848d056a0462069c89309fe0e3c670828e817305b42e28da68153272c20f404980920d042368009017202a46258a6d0166009409182c1031902e6069800903ae012419c84a50e6a0b0405c8be70212034c0eb804908121f4439581d10656002428084eb0a82152408980ef0ac61a3461a8a290af5044e4d783fb098e13643348673011228ea084c0d303ae012419c84a50e6a175c10280090582042408980ad02a9044e57687568213175c07040d380920d0419c8ac3036a2b0c2eb804906820ce41028a47094902e61b6804988da002410783a90bca112c0248291017236a408982c1104a293c1aa813f05e2034c08488b4827f1a7468184548227303405c85e5009215cc4eb40b980920874628851d040a11b41bf8357014f14444f64049801217940248ac3058211b408980a7052901261388c0d1586112c10285e508da08ac024831f06fe0d54252802f805e134405c4129810a02da05cc20b016d021e04381fc816f13cc6cd84f680131574204828301d62d4426884cf016e2bd450180b90252047c0878009019604fc15e8cd10a3213d209fcac11ace13d205bc40916a2133c268828301d6042c25280b7015202cc05a8ac314c636ac5ab8293077a17c205cc40916a2133c14180eb01720094236823a8173102414180eb0aba02e40428da90a221b0a094cb930171049e08f855d06e20d7c22d4019824e099c00c8128826b07b429680d8825f349c34e822a825b0b9c129412b8662307c06c410d933a0a2c4d4410981922e02027c23f009d03f651b886681e32b944f8812f155d03b6582848a81cb123c217842681c713ec335848906620a9422840df83ae08aa06ec4050775036e3d38685136e044414680fc800b11c400240d98912059a06ac49714b103466d28a3e819f120c5cd40bb84aa0932053c28302e9029624486e08123131c198825080e30b841834039807201c422b40899aa6235a02cc3c90001012e3ae82bf18d607a41a983df06220424055827480830cf410283f308e20bcc0f583d11a1500ae44d8a410455000600088e712322454077875d19be1a3461a82bf0a961c1c2c0840107de241418682dd029a15f2010c82500b1000648c89150002032413588f3122e13ec62d8cb306560cc40e880210051000648a880d1232337c347864b0cd6152c000802b03a201043428c6b014a033c01480e7064204045a64041901a246466f868f0cd600ac0e880010d32187c2e3854b0e021c1c3d582d90b0e04d467c830304ba)))) (q (q (ReplayFast.packedGroup 6 0x3a40e087a68017125419e842d081a0ed465a88a30716035c102800b041a0ff40dc400b8a6e006c0e3809d015a01b40054039867a12541da84ed196a228c1c58d27001a0a741028415071e01440928c75161a01f45608111013a320467f80c700da1a9403084a5036207043ae82ef02a206041148177008e00ec4f98b6b16f200e45af404796ba27c45bb803916d100ee18a803b00f201a40a7862516722cd40ba8b30807700ec02389e8824b228c028833d092a0ed465a838b01ae081429b81410382071c1eb87a700a20274640806d057e002a06bc53f035a01445e7407d867a125410283630f2501b60368125081a10b203bc53b0535019602484091461018e25a800c80bb1e740d481fb0a961e7445982d91702130201bc17914ea089a006c06317be268403e800d00f6018a006c07d19be1a6430f868d186a1a5433a868f0c0e0a742a5805d00c6058401b807710ca1bac42b82d10bc633dc6a78b9f030e08d406b83d300ca059415b8ca5001a06f40a984aa80ef01f466f803700c601dc5ef803280ef1a6430f805d044500de0318037092e01dc2e089a080ef018c01b80770136256a03bc03700c6125c2e0803700fa018c4b289a309f601dc659403780c600dc09fcbdf000100de03e8cdf0d1a30d4031813f05a22e7c1a3849d006e124c0c6403785a201f4073803712ca13ec4d0413f80c601745ef893e80cb0b841688c2d059614bc13f827d02a6170c654866502be059c283806509cd04ae168834680bb04ac02e807d01de018c3ae81d1196612dc4f781fc80bb01f409580ef027e01740b7c75d057e09c46d4841280bb018c03e812b01de1d7409f8a03057e017425783d508e625e43a18c0e827f01f40958063111e352c019412b921e20d403e8063025609c42c089ef134e03cc6c988cf13ae280a095c749106a01f403185810096081c467407d8422018c095807d1a0e34dc088847100a901f6095889112260b4c4d4807d106d04ae1fd8913106e08444b589a909f61d4c09581d103ae272433485fd03f22344141813f01d61f444d2413f80c620dc489821112d626a427d812b03a2272433485fd03f2234433785451a6e11344a182bf140601744d2412b906e08444b589a909f61514031812b0cd219bc2fe81f911a20a0c3ae84bb128634dc226412b935208444b58063074e1e9c4c240df978e08f410580df075e0792031c13f134a04fc10d89430256018c65f8a1e825704fc4d484fb02fd018e09f821b128620dc3f489a9035e08bc031889104b20984116808b106e074c3a6874b130a0cc40828b29074a04ac338852d0b920e8c0b783c1034605ae0b583ea80c704fc10d8943197e04fc10d894300c626a2117c13f0436250c4d4822f197e018e4b583fb07f22f9c28088370e961a9c4c282bf0662018c468422f827e26a441b889103a6086c4a185450fd20eb4116ccbf12d5086e09f87e90436186c1f189128437086c3a5813f1349086e09f864d0cce1fa44d48985020a04d44b58211951e26920bfca8f12d504fe66f86990c3e1a3c10d813f035e0844111822d00663324020817f0ee108b63c3885707c62192111c835121e2234235894084230844141821b027e0afc3ae858113b6256c376417f843604fc66f869902fe187c019804111f611ac65f87b48437086c05181d1045a1b5c6598222845b086c0d783dc843707f409fc21119be1a6430f821b045a13ec25b813f11e2248c1f187c6827f2a3c09f422d835e0f7424085c1027d088e35887e684371f94487821119be1a6430f84b707c62502108c0c9119e243c41a82079b26269a09fc13f0192268209fc20705f2337c34c861f0fc604fc6638000840f12dc49f417f84220a12020c04102fd06be10382d51226081c16a890f035e23942b680c90eba07446598910840f06bc2b687b90fca1fa4064875d03a232cc3f3401188d2041458083a100210646082898e81770afc2c08509032202ec16e82ed1a3603145094201947a1f2a00fc01f109d07f6513824309fa21ca0fdc29d019207ec47488171b26252a0fdc2e3053a07ec0fe82570afe346c280871483fb0a7417180c90aa2158c34c861f0db60c020fdc0c90aa2158c34c861f10821faa0dac7eb18322682078ca2b12a902c62a58257044a15fc29085010a460e3c36f8bb3015a02c4240815b00060e34016801d024a271c146856108461a3c2af864b140603c400782a7036a0cc420d81050f7903c661b82fb05fe18cc1cc80f082d7191c0b541df8eca26ba0e6c2d11b59072e3a58948839306a408282868387151427e83aa8373167c1ad85d0836b003c33d82a7083106662438632832b0924103412382461b5a0c4c3790a41050e4cd814309f6258454789968287050c49d854503122424346869105a20b8461a85e707c2120424e8997031b15fc1fc84be8313337c1fd41438e820fec4cb8583133603bc66f868d186a0afc484830d05ba0bb417583e1028632fc24e8961169e13ec3b087de801f00a449a857f031207440078574831324d466f868f0cd624c449984c70afe135c27d8c3b124105de408880f00661fda03cc0790b0905d603c863082db01e464c416b80f216da0b3c0790b65059603c8cfc82bf01e434341578ee21e1468e87b482ab1a2c0d486a082a328b407ec0fd006615520a6c3cb1abd051e62389ec827f) (q (ReplayFast.packedGroup 6 0x1a7c0a1874316e615e4027843c80c3125c3d3862115f1014604280ea808b0114018801300a22a840ee40518192004c018801b008a12dc0ee4045802600c400d804919be1a3434c8c350c3e01141708d1b0a02060c028806312b9014667b825708e236a40724045806200ee3a58000806301e4012803b0062011427d8cdf0d22150c00689dd1b1101160128031001e004c01e857f07f200cc4774031802600940188cdf0d1e19ac0e8803b0102152c02283090f65011666f868f0cd60744040801300a21f242bf83f900661e8a01dc0250062074401d80610a96337c347866b0102192c34880130a862f7c073858d0bce24943968821001a15945e6804502060cbc2698a350002337c34c861f0d1a30d467b8d4f173e09f4131825d07a6128c0b6406199be1a3c335808100262f7c02d892480772f7c01e403180260a0c14c80310202003401d801305060a64018810119be1a3c325866b026a00f201dccdf0d1e192c2c6858b007900c65ef80a2804b12dc00d4013802600941fa801b151e002c239803b00d200c201dc00b00362a3c23983f5174209ac3ae803a806300c41fa8061044207ac1db84ed031101860f9876906fd00c6628821d03e61fea009c3f5004a25ec006801b17422a3c005826b0506337c34c861f0d1e192c2ae832902de004c1c48061005609b40b8807d03de04840078799057a162c0cb8101021e0532015c00b065201840db855d151e0a0c01581d9052601dc018811f021e032c22c402b853200ac11284ef01e901f62ae828304ae09b40b8812100fa0b7415e8ab1142901f6180830505a2161a009c01b04d60fd4012897b02de15740068ba100160a0c66f86990c3e1a3c32583b5076e0264693801300fa095c1368ced043e0a6413781e5020207bc08f858b057a003c4ee8c8280fb15cc2ae83f5151e037c290853b09a202ac6b3811f07ca1162019ccdf0d32187c67b8ccd1a9d004e1fa8a8f0016337c34c861f0d2a19d4230819d0f321fec2a584c7068a0c842718cf70a02095c009402587ea006c547800b04d60a0c195833f006605bc006807b004e009405980b51b562b0c0f785d9037601f419082930e1205a4170879880fb337c347864b179a00f203dc337067e002c03d8499013615d40be8075894e0a4c03a8cc5030501ee093811503c500ce547800b032609ac1958cdf0d1e192c0068bcd151e002c01e401b80361604077875d03d20afc1098beb0d8614043518d1a803f32fc05b401b80362f7c00f807b0c260a0c03e8033011901f624b84bb0222028200fc23709322f7c019807b0c26192c1fa800b06920e7c0d6800110ce00f46a7850108d200344ea8b1e802b2c1400a401b81b6007c071809d0016006c0518beb038a01f407484fb010d03a666f868f0a860664006408789fa289427988510a02353a03ec0e3001601f427d820080fb150c00f8cdf0d22038c00580e900fa021c17087a281d3289403e87b281c703a466f86990c3e1a3c00f80f701f23324071877e81f323ec170815681ef1ed4664878081d3003400f848701d20f745478a2481d300342438cdf0d1e007c07c83dd09f603a4547885081d3337c34c861f01c7353c67b850104ae1c5a06dc01f0066219c00080fd0bc5035e43781f70a3d01f66c4800c803f01f4141801f0ada218c2a585d51966074414c81010aca0032046c283007a038c43a407d80fa1c8a00fc00b011a007c063c7a701730444221408d8a9611c4046409d88e2002c0728017160a076c051408d8ada158c347866b01b60ad2043c791010e02340198874810f021c437874b141d021e3c88087013a337c68d86990a02187c18082570e2e283a04ec41507ba039c046c3f907ba279c2408d34810f2894430818b0065020627d80f680fb0a7403cc07b01910056238801480cb03240fd88b280b301644a2405580aa003441e8079129a247403e87f305aa052c4d7858308de019446d82e70592182430081f907f501962ae828314060afc3ae81e9099a2d2433b89e500ca04dc2568ad480fb01e44a68d4b135d015648e8079129a26744e2807d11b6280c15f81e901021fcc02a84af03be1ca2040c101001a058424382d5029613345a580b91a661b346258ad50266279203ec91d04f60b9c4ce83330019008614e802107f501e64d7807917be1fca03cc00d05f206a44d7891d182e01e40c8828680f3003424382f9123a305c08685cd050d01566a5894c802b04444db801516e20154395828080db0cb40b640698716238414f406183ae09ba028c54b008f3064006404186ba00ee1ea803b08a6000201dc03b00160104229803d0fde26641188948808300ec005845319be1a6430f868d186a1a3c325803d00822cac03187ba80831f6c1f189388077032402882f105820e5c0aa8b7c80731f743d6811d0f39002e020800b0076020402384950a1200e201dc041008e002c24a820507aa2e3c284803a8083125419e8cb5161a14fc238808d008e002c65f81f10081011e39f800b040a0f5402389ef00a30bc40284047808e2e3a028c2c1072e3002023c0810b9500ee1608a2d170500e60fd88d280170fd400588a3067a125404c83b5196a0aa408580871a7e060a005c00b067a228c01d8bcf00a200e408586c28077002c29d84f30073125469f400b867a125465a8039085a1034501800b0692) (ReplayFast.packedGroup 6 0x8ac04f829904f20eec04881a10de607d4008406b84420a4c03540ab871e142424d80738046008410480530182142453182710b020c3c09781a713fa0c44039822b02e60a6409e845f08e501ce110829300e5014e531837a804302b42ce8271044a02b406080bf044e014c011850914c6160401083af09ee1d5c4fe8cd913ae02aa010c0d3015a0304138822503a2008c02a84c70b021b7c187814705ba14040ae8020815712c405540ad8046142453180cd01a203845f384f5099e12641f8838c804702b405786a7057e008a010c085006604b402840038006008202ac00300a9023e001808e81c7000c0e540df8006044a03fc00300fd0226001808881b7000c51640d780060dd2069c00307f5032e00184628193000c2fa40c780062912062c003143d030e00188ec817b000c50840bb8006260a05bc0030f8902d6001885c8167000c0e740b180061872054c0031169029e0018d708147000c68c40a1800633ea04ec00312fd026600188cc812f000c485409580062662046c0031291021e0018958810b000c4604083800621ea040c00312c501f6001892880f3000c4b8407780061dea038c0030f9d01b600187ee80d3000c3c7406580062322031c0031075018600186e480bf000c442405d8006225a02cc00310d9015e00188d680a3000c47c404d8006217a025c0031205011e001884c808b000c3e0403d80061ec201cc003102100ce00188268063000c444402f800620c2016c003100100960018818803b000c403401b80061f82009c0030f3d0046001882e80131f64001ccdf0022004c00480030b022512001cbdf0005002600180130d1a30d4004800b0bae00544ca8063000100260018bdf0d32187c3468c350d1e192c303854b0012000c00d80130a861d54000802902560b441708b9f00e2331c67b896d1a360f4c0c3823504c6371c00684750d562f3413f827d020e01b2008c0130006002400d8ab5188e00bc00889ad0eb200044a282df05c2234c4f38283006612742e581e706ca0ddc03b8b4480230024138801117ce14046bc8744802300241388003188e03cc1f8801d13ae004200ec2090a1627b2008c0090006311c07983f104e2085c0098ab51b8e298c062874505ba01cc11083f713d9002600e80110006006c0098025114e002416986990c3e11ac459850913de12040d988bc804b000c00980970006006c6c9813e803b004400d8013042a2262008c00317be0004009800317be004424c850919be1a6430f801b112611ac4a24011802600742f0801119be1a3c001854317be039c1638632803b000c2c081e90eba1c9402540118016031c0014009802632bc46c400380620044012801100120fe401c80a303ae00c41418047003a0a4c001846f13fe0ac429d84cf0bb6056c08781e3010a029c6d440038062004400480130afe048c36d83dd001a0fe401c80a3037e1d2c141804703a2337c34a85df0d1e1974325868d003619e4022802d0a6a00f42c5800301e100f608b897c80070fe45e6839507420e6415d8149000613a438b8257168e07fc09c8a6a805b00c400e80110072028c66f868f0c9600243a5800d002615fc09186db07ba19e4022876905260fe40df81d70506197405b84f709e600b41c081d5064a140423c82ad007a1274288858b07f2004c05480f101621bca022c3f90146004c10e82210e2e1404276803d0b162f342bb80f0807b004c6c18d1a803b0044004800d07f200e4051857f037e1d2c0eb80310506011c66f868f0c96004c635803d020227fc00e84ad0cf20d0c05b82b30b1608840618955071a0a22004c0110062004c2aa8045001210fc02c4045802615546e38058802300e40518031002207a42e98beb03b6134405b4011802200e41d982b5058e0f72008c0390146337c347864b0026174c2e0874b0902003412780b70f1a14ec29a8a3100ae0f7443780d71446004201ec0bd02b2066c1234039951e00c4009800b0a9606d401e4031802600c40fd805d00c900c602680390026298c01880450092172c657868d186a0efc25c40318036013400980310f3a364c3d64031809a006c2a5800d00a2364c009803080a3004c60c88c4809b152c00987f111b207ec4d6873901a500e6009803919be1a3c325804d00161fac014800d1b8e147a026c039058e0132008c0a316f6004c43b80110f150136009803919c21e5c1ee403980261e342a58051058232fc53680a30426174c14986d70e96093c006801f0a7614d4026805f08c211bc01c85610d1e192c06b83dc80bf0fe402186af0279014654780510e961bb2028c0a30ba6006c028853d049e007a028c0a303a2004c2a181fb00ca212c45e84110f39011e0f381d901450116002805f00160a4c0514031983223fa012ca630175006e009801b1072004c40b83f9101e15fc019401b8026006c2a58d4b0eee142424780471059006e41c80138036004c01880250a7614fc20580450146075c02880b6808b01140e88060808b011466f803100361a3c33584fb01da1372030c025115e00c2027c40b0a7604a404a40258062020c02284fb0062004c00d8cdf00121a3c3358061014607444e48109003600c402284fb19be1a3c3358061004a004c05181d109ba0cac58684d70992132c26289c905061a343298c3500120a74149842b0b22003423085410556))) (q (ReplayFast.packedGroup 6 0x18c04a840300aa006c20d4011801200840088027002e29b40ed8a7a8023002401080110eba32f41f74011811200fa001c00f00120084001846f1a8a0fe43768283010a010a001c00f0012004c0088019001a000c015802e8033003c00880550012004c0108019008e007404c826500d62b3c00dc64f0cde01fa00cc00900420062008c0090042004403280198eba280c0f485d317d6317c0e2801e8023000c008400f80120afc007801100aa0194004802100be012c0698c0b012607e2007c009057e006c0168057012a2f5c239808f001a02841ea802b165e003c4f78018805b01540048013057e00840698033008e007404c8c0b0ce219440168ace80670084069805500261604019802f0062302c3388651001a30ec0678331010100ce009800d0057119415c84b28037002401082bf01a6154c00d8d450047008c02a401b80120afc06985530042003c02a801b0047034c02e800100ae022403182e704f60a840498c0a8037002406985470b020084015800d1876014c02a400f8026041403640098056015429180090096003c03580c3007a1a24328801b0662014408283f5001a162c23080010afe0d3a00dc02b0bf619bc5d480d2801f04fc004c00917be148c007825700b6039c01586330c3233dc046400f8012008c06980e70056019c291805500b61a04302808d05c200dc04d808a801300342918055005601ac06186330c32003c0228cc705c2310400d80db0012350a007c523001a030c015806b0c66186401983e3001d00ce344865100aa1014082824501b210cc23081a9016e0d7403e402581b60732011c023151e00a40738025016a00ac2a386330c320174031846b000100960128054805b120c0064025804a2f7c046402580b2009405a806b0069008e016803300d60ad402a802300b200d601a80d28047148c01982b500d600b401586330c32008c034846b0079008e0158033056a01ac29186330c3200b402a802307c60132011c5710bde18cc30c846b00462cca019c52300ce02d4016805500720184019403980be003c05380390385018603380398b82039a019c02b00ce1a24328803300a200042bf83f91a8601543b580fb012d00ce01586890ca218cc30c80670066020c02e857f07f2350c02a876b01f600c2019c067005a11ac2e0808c805b00ac0128011005a00cc2a382d709121a24328803900ce018c2bf83f91a8601543b580fb005d00e600885470056009401682d70066122403080c900ee00e406581cd189206ac0d2825b00aa0cc41258185078205aa015c02b01620084015804100f215fc02a80090ae9010627d805480572a3c015805509fa0172015ca8f00522a3c015805500420fd40c980410932311c04d8acd06de2c6c5d0807507020034195840f02f501062398040805701ec547802b004202a406985530002034c02a84c700c601bc02b407b805601540698553098e13f402680d7008e00b4037c27b0ad215b40f0844f07b217fc23a800c805700ac0108581188e0a0c15f86ec8057015427e802b00b2003402a84fd00de2f7c02e406f80aa13f402f8405009a15ac034805d029611bc229849d00dd00ae02a83f5001215d41cf807b17420ed428d802a810f01ac505405380d6021c2fd866f00a6004401a805e80a7131c0294087898e18e420280a501060b6c038405383da135c0298082809301242368c61016611b4630806b00aa034c263800b009202c404382f500920cac1d4806303a60172043c46d18c201ac02a80d3098e002c02480b11415019e0438493092e126403c80010052019c02a40878926016e02d808c80cf003420284fb0926151424080670b52193406c808d02760732004c0d30122034c24080c3013a003404384fb00120cc450c4087801a027404f848f0922021c03e807105c2072204fc573013e0bf403c409f80da003404e8029011a0b8408280db050d00260048011091e018a004c4fb0a8a027c2478009001e029c098409f871e030c240849b01c600d427d85450aa60b84621805d0092028204ec0d3013a1244000409d818601441e6804b091e0002048c4810932124c24b8001011701e427d808d018e0b4450c408594da05142548583061e2bb42904023809a022c02840138e72004c0808a030046024439c8d4b0026027c237809d08c202140808a0300ca0024035800d093e2e1c0b1855a81231ce400981011406019404f82dd08de027408d8461001a127c048409f915a02161b485830e72352c042830f04ae004c24880870022002401080550a46278c02f40858202067c0428a030b061c5c0ca82f6812304642c94085940627d2009c0211a960404501810500ee004c0348557007a09ec54780550162074c06980dd001901ce242807880cf1514033406f88f6198c330860d0d6a0862035c0c5001602ea029c1d30065008e03282e70095008601180210412014c060806b15421ce400687570406000406f806c80d7008c010820900a6167402a80d3098e1424138806b0eae0b7403784910e2e00cc02880850a02094a037c07304e2160401180210412014c2ce80d30aa601542638545031e0fd429085010146000402b808900dd01ae02a84fb071e0084011820900a6030406984c70a8a298c13885810aa602ac6a583f90e2e1a9c097850109da0c3c0d389fd008611bc1b880bd00d6) (q (ReplayFast.packedGroup 3 0x125c00480490022002c00a80e305c209cc02e80030d0a1e9c146800b0222035402780ff029200340398a648023000c0888b05009200c40028094800f003c10780030f4e084c003400f800600ec007800900060124008807d010201c4170842900190046001874b00aa151402080090006038c0358024801f002c00140098006002c02a80090eba0afc57c81d1004202c406984c70166021a004c02100061d2c00180491ab2008a003c00300161e9c06a80b88007003c00180070022064c004875d00221edc239808f1631001e00780030012160400989d30112001a009c011032600440048a030202039c010802900ba) (ReplayFast.packedGroup 0 0xe000c0078111160a0024026800500010026001800f0222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22082 : (runProg 6 (evenMask 217) (s22082,get4 s22082 0) p22082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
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
  have good : Claims4 f s22082 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5071 u84 84) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,⟨Z2083,(R Z7738 u28 28),Z2083,Z2083⟩,Z3575⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1256 u26 26),(R Z6995 u28 28),(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2348,Z3833⟩,⟨⟨Z440,(R (R Z5546 u93 93) u115 115),Z440,Z440⟩,⟨(R (R Z1628 u28 28) u64 64),Z7218,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2825,(R (R Z4393 u48 48) u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5761 u48 48) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R (R Z7449 u28 28) u80 80),Z1871,Z1871⟩,(R u126 (R u120 Z3305 120) 126),Z4924⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5141 u48 48) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z6850,Z1108,Z1108⟩,⟨Z2162,Z7820,Z2162,Z2162⟩,Z3620⟩,⟨⟨Z296,(R Z5420 u93 93),Z296,Z296⟩,⟨(R Z1363 u28 28),Z7049,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u63 Z2415 63),Z3874⟩,⟨⟨Z538,Z5598,Z538,Z538⟩,⟨(R u65 Z1695 65),Z7272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u120 (R Z2928 u118 118) 120),(R Z4448 u114 114)⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5817 u48 48) u109 109) u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1943,Z7513,Z1943,Z1943⟩,Z3359,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5208 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R Z6891 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2219,Z3690⟩,⟨⟨(R u71 Z331 71),(R Z5462 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z7131 u28 28),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R Z2505 u80 80),(R Z4066 u93 93)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5626 u109 109) u114 114),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u100 Z1753 100),(R Z7333 u28 28),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4604 u115 115)⟩,⟨⟨(R u65 Z843 65),Z6731,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R Z7593 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3446,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5236,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1194,Z6920,Z1194,Z1194⟩,Z2242,Z3739⟩,⟨⟨(R u71 Z364 71),(R Z5511 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1557 63),(R (R Z7192 u28 28) u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2633,(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z652,(R Z5720 u115 115),Z652,Z652⟩,⟨(R u100 Z1848 100),(R Z7405 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4666 u48 48) u124 124)⟩,⟨⟨Z926,Z6760,Z926,Z926⟩,⟨(R u71 Z2021 71),Z7667,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3519,(R Z5027 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5102 u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),Z6813,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2112 121),(R Z7754 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3593⟩,⟨⟨Z247,(R Z5283 u124 124),Z247,Z247⟩,⟨(R u121 Z1276 121),Z7010,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2365 62),Z3840⟩,⟨⟨(R u90 Z472 90),(R (R Z5554 u93 93) u115 115),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1637,Z7223,Z1637,Z1637⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z4398 u93 93) u114 114)⟩,⟨⟨(R u7 Z716 7),(R (R Z5769 u48 48) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1900 117),(R Z7462 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3319,(R Z4930 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5149 u84 84) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6864,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2185 u122 122),Z7841,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3644⟩,⟨⟨(R u71 Z318 71),(R (R Z5429 u93 93) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R Z7071 u80 80),Z1375,Z1375⟩,Z2434,Z3878⟩,⟨⟨(R Z544 u76 76),(R Z5606 u124 124),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1706,Z7279,Z1706,Z1706⟩,(R u57 Z2940 57),Z4514⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1952,(R Z7525 u28 28),Z1952,Z1952⟩,Z3378,(R (R Z4971 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5215 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z6895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2225,Z3707⟩,⟨⟨(R u7 Z335 7),(R Z5471 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u61 61),Z7152,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u57 Z2515 57),Z4082⟩,⟨⟨Z599,(R (R Z5636 u48 48) u124 124),Z599,Z599⟩,⟨Z1782,(R Z7358 u28 28),Z1782,Z1782⟩,Z3018,(R (R Z4628 u109 109) u114 114)⟩,⟨⟨(R u65 Z851 65),Z6742,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z7600,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3456,(R Z5005 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5241 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1206 u56 56),(R Z6940 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u12 Z2258 12),Z3775⟩,⟨⟨(R Z386 u80 80),(R (R Z5515 u93 93) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1574,(R Z7196 u80 80),Z1574,Z1574⟩,(R u117 Z2757 117),(R Z4199 u93 93)⟩,⟨⟨Z657,(R (R Z5727 u109 109) u115 115),Z657,Z657⟩,⟨(R u100 Z1853 100),(R Z7415 u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 Z3188 62),(R Z4904 u84 84)⟩,⟨⟨Z942,(R Z6779 u80 80),Z942,Z942⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z7688 u28 28),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,Z3525,(R (R Z5034 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z6829 u28 28),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z7770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3610⟩,⟨⟨Z270,(R (R Z5290 u109 109) u124 124),Z270,Z270⟩,⟨(R u90 Z1322 90),Z7024,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u126 Z2388 126),Z3860⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5561 u93 93) u109 109) u115 115),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1658 u80 80) u94 94),Z7242,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u120 (R u116 Z2911 116) 120),Z4426⟩,⟨⟨(R u7 Z723 7),(R (R Z5781 u115 115) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R Z7476 u80 80),Z1925,Z1925⟩,Z3328,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5163 u84 84) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z6873,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2189,Z3651⟩,⟨⟨(R u71 Z322 71),(R Z5436 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,(R Z7076 u80 80),Z1386,Z1386⟩,(R Z2452 u127 127),Z3882⟩,⟨⟨(R u12 Z550 12),(R Z5611 u114 114),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1729,(R Z7298 u80 80),Z1729,Z1729⟩,(R u57 Z2947 57),(R Z4527 u48 48)⟩,⟨⟨Z811,(R (R (R Z5845 u48 48) u115 115) u124 124),Z811,Z811⟩,⟨Z1963,(R Z7578 u28 28),Z1963,Z1963⟩,Z3385,(R (R Z4977 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5224 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z6900,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2234,Z3713⟩,⟨⟨(R u7 Z339 7),(R (R Z5486 u109 109) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1504 62),Z7162,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4114 u124 124)⟩,⟨⟨Z620,(R Z5709 u109 109),Z620,Z620⟩,⟨(R Z1790 u36 36),Z7383,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z3022 57),(R (R Z4643 u109 109) u124 124)⟩,⟨⟨Z864,Z6750,Z864,Z864⟩,⟨(R u7 Z1996 7),Z7619,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3491,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z5259,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u120 Z1223 120),(R Z6961 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u100 Z2279 100),Z3782⟩,⟨⟨(R u65 Z415 65),(R (R Z5534 u93 93) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1601 u93 93) u127 127),Z7204,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4247 u124 124)⟩,⟨⟨Z683,(R (R Z5736 u48 48) u124 124),Z683,Z683⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7419 u80 80),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4911 u84 84)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6785 u80 80),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z7706,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3545,(R (R Z5042 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5125 u84 84) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z6838,Z1088,Z1088⟩,⟨Z2157,Z7784,Z2157,Z2157⟩,Z3615⟩,⟨⟨Z292,(R (R Z5298 u114 114) u115 115),Z292,Z292⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z7043 u28 28),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R u126 Z2394 126),Z3864⟩,⟨⟨(R u12 Z497 12),(R (R (R Z5570 u48 48) u93 93) u124 124),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u1 Z1672 1),(R Z7253 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R u116 Z2921 116) 120),(R Z4442 u48 48)⟩,⟨⟨(R u71 Z746 71),(R (R Z5800 u48 48) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1936,Z7497,Z1936,Z1936⟩,Z3341,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5172 u48 48) u84 84) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z6887,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2206,Z3670⟩,⟨⟨(R u71 Z327 71),(R Z5456 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,(R Z7097 u28 28),Z1391,Z1391⟩,Z2501,(R Z3903 u84 84)⟩,⟨⟨(R u12 Z557 12),(R Z5618 u48 48),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1740 100),(R Z7306 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2957 121),(R Z4571 u115 115)⟩,⟨⟨(R u1 Z825 1),Z6713,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1974 u118 118),(R Z7589 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3425,(R Z4983 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5228 u48 48) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1183,Z6909,Z1183,Z1183⟩,Z2238,Z3724⟩,⟨⟨(R u7 Z343 7),(R (R Z5494 u114 114) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1516 62),Z7181,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2584 u52 52),(R Z4150 u84 84)⟩,⟨⟨(R Z646 u93 93),(R Z5715 u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1817 u115 115),(R Z7398 u80 80),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R u57 Z3033 57),(R (R Z4652 u48 48) u114 114)⟩,⟨⟨(R u90 Z907 90),Z6756,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u71 Z2013 71),(R Z7643 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3503,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5263 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z6983,Z1235,Z1235⟩,(R Z2316 u61 61),Z3823⟩,⟨⟨(R u65 Z424 65),(R (R Z5540 u93 93) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z7211,Z1606,Z1606⟩,(R (R u117 Z2771 117) u125 125),(R Z4371 u93 93)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5753 u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u100 Z1862 100),(R Z7437 u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4916 u84 84) u115 115)⟩,⟨⟨Z976,(R Z6789 u80 80),Z976,Z976⟩,⟨(R u120 (R u100 Z2073 100) 120),Z7720,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3550,(R Z5062 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5091 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u53 53),Z6809,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),(R Z7742 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3579⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5272 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6996 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u62 Z2354 62),Z3835⟩,⟨⟨(R u12 Z444 12),(R (R Z5549 u93 93) u124 124),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z7220,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u63 Z2842 63),(R (R Z4394 u48 48) u93 93)⟩,⟨⟨(R u7 Z710 7),(R (R Z5762 u109 109) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1893,(R (R Z7450 u28 28) u80 80),Z1893,Z1893⟩,(R u126 Z3306 126),Z4926⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5142 u84 84) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z6857,Z1114,Z1114⟩,⟨Z2169,Z7833,Z2169,Z2169⟩,Z3632⟩,⟨⟨Z298,(R (R Z5423 u93 93) u109 109),Z298,Z298⟩,⟨(R Z1364 u28 28),Z7059,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u63 Z2417 63),Z3875⟩,⟨⟨(R Z540 u76 76),(R Z5600 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1698 65),Z7273,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2933 57),(R Z4450 u115 115)⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5818 u48 48) u109 109) u115 115),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1949,Z7516,Z1949,Z1949⟩,Z3372,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5209,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),Z6892,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2220,Z3691⟩,⟨⟨(R u71 Z332 71),(R Z5466 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1459,Z7139,Z1459,Z1459⟩,(R Z2506 u80 80),Z4070⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5630 u109 109) u124 124),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1763 u114 114),Z7337,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4614 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6733 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z7594 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3447,Z5002⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5237,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,Z6923,Z1199,Z1199⟩,Z2245,Z3741⟩,⟨⟨(R u71 Z366 71),(R Z5512 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1560 63),(R Z7193 u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2634 u52 52),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨Z653,(R Z5723 u124 124),Z653,Z653⟩,⟨(R u100 Z1849 100),(R Z7406 u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4667 u48 48) u124 124)⟩,⟨⟨Z930,Z6763,Z930,Z930⟩,⟨(R u71 Z2022 71),Z7673,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3521,(R (R Z5029 u48 48) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5104 u84 84) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),Z6814,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),(R Z7755 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3595⟩,⟨⟨Z267,(R (R Z5285 u48 48) u109 109),Z267,Z267⟩,⟨(R u121 Z1277 121),Z7016,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2367 62),Z3854⟩,⟨⟨(R u90 Z476 90),(R (R Z5557 u93 93) u124 124),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1654 u94 94),Z7224,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u7 Z719 7),(R (R Z5772 u48 48) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1903 117),(R Z7468 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3321,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5150 u48 48) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6869,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2186 u122 122),Z3645⟩,⟨⟨(R u71 Z319 71),Z5432,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,(R (R Z7072 u28 28) u80 80),Z1376,Z1376⟩,(R (R Z2448 u109 109) u127 127),Z3879⟩,⟨⟨Z545,Z5608,Z545,Z545⟩,⟨Z1712,Z7280,Z1712,Z1712⟩,(R u57 Z2941 57),Z4518⟩,⟨⟨Z772,(R (R (R Z5830 u109 109) u115 115) u124 124),Z772,Z772⟩,⟨Z1954,Z7533,Z1954,Z1954⟩,Z3380,(R (R Z4972 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5216 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),Z6896,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2226,Z3708⟩,⟨⟨(R u7 Z336 7),(R Z5475 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1471 u61 61),Z7158,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u57 Z2516 57),(R Z4094 u48 48)⟩,⟨⟨Z609,(R (R Z5638 u114 114) u115 115),Z609,Z609⟩,⟨(R Z1787 u36 36),(R Z7359 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4631 u109 109) u115 115)⟩,⟨⟨(R u65 Z853 65),Z6743,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z7606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3469,(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5242 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1207 u56 56),(R Z6941 u80 80),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2269,Z3776⟩,⟨⟨Z387,(R (R Z5516 u93 93) u115 115),Z387,Z387⟩,⟨Z1584,(R Z7197 u80 80),Z1584,Z1584⟩,(R u117 Z2758 117),(R Z4221 u109 109)⟩,⟨⟨Z663,(R (R Z5730 u109 109) u124 124),Z663,Z663⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7416 u80 80),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u62 Z3191 62),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z943,(R Z6780 u80 80),Z943,Z943⟩,⟨(R (R (R Z2055 u36 36) u48 48) u56 56),(R Z7691 u28 28),(R (R (R Z2055 u36 36) u48 48) u56 56),(R (R (R Z2055 u36 36) u48 48) u56 56)⟩,Z3528,(R (R Z5036 u48 48) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5116 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,Z6832,Z1079,Z1079⟩,⟨(R Z2131 u109 109),Z7776,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3611⟩,⟨⟨Z288,(R (R Z5292 u48 48) u114 114),Z288,Z288⟩,⟨(R u90 Z1328 90),(R Z7038 u80 80),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u126 Z2390 126),Z3861⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1659,Z7244,Z1659,Z1659⟩,(R u120 Z2912 120),Z4427⟩,⟨⟨(R u7 Z725 7),(R (R Z5794 u109 109) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,(R Z7478 u80 80),Z1928,Z1928⟩,Z3333,Z4953⟩⟩,⟨⟨⟨Z35,(R (R (R Z5165 u48 48) u84 84) u109 109),Z35,Z35⟩,⟨(R u7 Z1137 7),Z6884,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2194,Z3661⟩,⟨⟨(R u71 Z324 71),(R Z5437 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z7077 u80 80),Z1388,Z1388⟩,(R (R Z2453 u109 109) u127 127),Z3883⟩,⟨⟨(R u12 Z551 12),(R Z5612 u115 115),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1734 u36 36),(R Z7301 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R u57 Z2948 57) u61 61),(R Z4547 u124 124)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,Z7582,Z1965,Z1965⟩,Z3386,Z4980⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5225 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),Z6901,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2235,Z3716⟩,⟨⟨(R u7 Z340 7),(R (R Z5488 u48 48) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1509 62),(R Z7173 u80 80),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2566,(R Z4115 u124 124)⟩,⟨⟨Z621,(R Z5710 u48 48),Z621,Z621⟩,⟨Z1791,Z7384,Z1791,Z1791⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4644 u109 109) u124 124)⟩,⟨⟨Z877,Z6751,Z877,Z877⟩,⟨(R u7 Z1997 7),Z7620,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3498,(R Z5014 u48 48)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5260 u109 109),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u120 Z1224 120),Z6965,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2291 u76 76) u124 124),Z3784⟩,⟨⟨(R u65 Z418 65),(R (R Z5535 u48 48) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1602 u93 93) u127 127),Z7208,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4342 u48 48)⟩,⟨⟨Z696,(R (R Z5738 u114 114) u115 115),Z696,Z696⟩,⟨(R u100 Z1859 100),(R Z7420 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u126 Z3202 126),(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z6786 u80 80),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u100 Z2067 100),Z7712,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3546,(R (R Z5045 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5138 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R Z6839 u28 28),Z1102,Z1102⟩,⟨Z2159,Z7804,Z2159,Z2159⟩,Z3616⟩,⟨⟨Z293,(R (R Z5301 u114 114) u124 124),Z293,Z293⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7046,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R Z2396 u109 109),Z3866⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1689 65),Z7259,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4443 u48 48)⟩,⟨⟨(R u71 Z748 71),(R (R Z5802 u114 114) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z7503,Z1937,Z1937⟩,Z3351,(R Z4959 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5176 u48 48) u84 84) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z6888,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2207,Z3675⟩,⟨⟨(R u71 Z328 71),(R Z5457 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,Z7101,Z1392,Z1392⟩,(R Z2502 u80 80),(R Z3947 u48 48)⟩,⟨⟨(R u12 Z559 12),(R Z5620 u115 115),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1743,Z7314,Z1743,Z1743⟩,(R u121 Z2961 121),(R Z4583 u124 124)⟩,⟨⟨(R u1 Z827 1),Z6723,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1975 u118 118),(R Z7590 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3427,(R Z4984 u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5229 u93 93) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1184,Z6910,Z1184,Z1184⟩,Z2239,Z3733⟩,⟨⟨(R u7 Z344 7),(R (R Z5497 u114 114) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1520 62),Z7182,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2585,(R Z4154 u84 84)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5717 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u100 Z1845 100),(R Z7400 u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3034 57),(R (R Z4653 u48 48) u115 115)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6757,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2016 71),(R Z7646 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3505,(R Z5022 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6986,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2318 u61 61),Z3824⟩,⟨⟨(R u65 Z427 65),(R (R Z5543 u93 93) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1608,Z7215,Z1608,Z1608⟩,(R u62 Z2789 62),(R Z4383 u93 93)⟩,⟨⟨(R Z703 u94 94),(R Z5754 u48 48),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7438 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z982,(R Z6796 u28 28),Z982,Z982⟩,⟨(R u100 Z2074 100),(R Z7733 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3555,(R Z5063 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5095 u48 48) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1047 u53 53),Z6811,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2089 57),(R Z7743 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3589⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6998 u28 28),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u62 Z2356 62),Z3837⟩,⟨⟨(R u12 Z453 12),(R (R Z5552 u48 48) u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7221,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u63 Z2843 63),(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u7 Z713 7),(R (R Z5766 u109 109) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1894 u53 53),(R Z7455 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z3317,Z4927⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5143 u84 84) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6858,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2177,Z7834,Z2177,Z2177⟩,Z3635⟩,⟨⟨(R u7 Z315 7),(R (R Z5424 u48 48) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),Z7062,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u63 Z2420 63),Z3876⟩,⟨⟨(R Z541 u76 76),(R Z5601 u48 48),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1703 65),Z7277,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2936 57),(R Z4462 u124 124)⟩,⟨⟨Z761,(R (R (R Z5821 u48 48) u109 109) u124 124),Z761,Z761⟩,⟨Z1950,Z7518,Z1950,Z1950⟩,Z3373,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),Z6893,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2222,Z3694⟩,⟨⟨(R u71 Z333 71),(R Z5467 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,Z7146,Z1461,Z1461⟩,Z2507,Z4071⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5632 u48 48) u114 114),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1765,Z7347,Z1765,Z1765⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4622 u48 48) u109 109)⟩,⟨⟨(R u65 Z847 65),Z6737,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z7596 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3451,Z5003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,Z6926,Z1203,Z1203⟩,(R u12 Z2246 12),Z3756⟩,⟨⟨(R u71 Z367 71),(R (R Z5513 u93 93) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1563 63),(R Z7194 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2635 u52 52),(R (R Z4181 u84 84) u124 124)⟩,⟨⟨Z654,(R (R Z5725 u48 48) u109 109),Z654,Z654⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7412 u80 80),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z938,(R Z6769 u28 28),Z938,Z938⟩,⟨(R u71 Z2023 71),Z7674,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3522,(R (R Z5030 u109 109) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),Z6815,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2119 121),(R Z7756 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3596⟩,⟨⟨Z268,(R (R Z5286 u109 109) u114 114),Z268,Z268⟩,⟨(R u90 Z1316 90),Z7022,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u62 Z2368 62),Z3858⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5559 u48 48) u93 93) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1655 u80 80) u94 94),Z7232,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5774 u114 114) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1919 u109 109),(R Z7474 u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z3322,(R Z4932 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5151 u84 84) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z6870,Z1129,Z1129⟩,(R Z2187 u122 122),Z3647⟩,⟨⟨(R u71 Z320 71),Z5433,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,(R Z7073 u80 80),Z1377,Z1377⟩,(R (R Z2450 u109 109) u127 127),Z3880⟩,⟨⟨(R u12 Z547 12),(R Z5609 u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1717,Z7282,Z1717,Z1717⟩,(R u57 Z2945 57),(R Z4525 u48 48)⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5838 u48 48) u114 114) u115 115),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1955,(R Z7568 u28 28),Z1955,Z1955⟩,Z3382,(R (R Z4973 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5220 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z6897,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2230,Z3710⟩,⟨⟨(R u7 Z337 7),(R Z5479 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u61 61),Z7159,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u57 Z2521 57),(R Z4098 u114 114)⟩,⟨⟨Z615,(R (R Z5641 u114 114) u124 124),Z615,Z615⟩,⟨(R Z1788 u36 36),Z7364,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3020 57),(R (R Z4641 u109 109) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6744,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),Z7612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3472,(R Z5007 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5245 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u120 Z1212 120),Z6950,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u100 Z2270 100),Z3778⟩,⟨⟨(R u1 Z392 1),(R (R Z5519 u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1585,(R Z7198 u80 80),Z1585,Z1585⟩,(R u117 Z2761 117),(R Z4226 u48 48)⟩,⟨⟨Z675,(R (R Z5732 u48 48) u114 114),Z675,Z675⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7417 u80 80),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u62 Z3192 62),(R Z4908 u84 84)⟩,⟨⟨(R Z964 u84 84),(R Z6782 u80 80),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2056 u36 36) u48 48) u56 56),(R Z7693 u28 28),(R (R (R Z2056 u36 36) u48 48) u56 56),(R (R (R Z2056 u36 36) u48 48) u56 56)⟩,Z3531,(R (R Z5037 u48 48) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5120 u48 48) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z6833,Z1082,Z1082⟩,⟨Z2136,Z7782,Z2136,Z2136⟩,Z3613⟩,⟨⟨Z290,(R (R Z5293 u48 48) u115 115),Z290,Z290⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7040,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u126 Z2391 126),Z3862⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5566 u48 48) u93 93) u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u1 Z1663 1),(R Z7248 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2913 120),Z4430⟩,⟨⟨(R u71 Z742 71),(R (R Z5796 u48 48) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1930,(R Z7491 u28 28),Z1930,Z1930⟩,Z3337,Z4955⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5166 u84 84) u109 109) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z6885,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2198,Z3663⟩,⟨⟨(R u71 Z325 71),(R Z5441 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R Z7078 u80 80),Z1389,Z1389⟩,Z2485,Z3885⟩,⟨⟨(R u12 Z553 12),(R Z5615 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1736 u36 36),(R Z7302 u80 80),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u121 Z2955 121),(R Z4562 u48 48)⟩,⟨⟨(R u1 Z817 1),(R Z6061 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u118 118),Z7584,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3388,Z4981⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5226 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1175 71),Z6903,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2236,Z3719⟩,⟨⟨(R u7 Z341 7),(R (R Z5489 u48 48) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1510 62),(R Z7178 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2581 u52 52),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨Z623,(R Z5711 u114 114),Z623,Z623⟩,⟨(R u100 Z1793 100),Z7385,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4649 u48 48) u114 114)⟩,⟨⟨(R Z885 u26 26),Z6753,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2007 71),Z7634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3500,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5261 u48 48),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u120 Z1228 120),Z6973,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2308,Z3789⟩,⟨⟨(R u65 Z421 65),(R (R Z5536 u93 93) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1603 u93 93) u127 127),Z7209,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4347 u114 114)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5741 u114 114) u124 124),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7428 u80 80),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R (R Z4914 u48 48) u84 84)⟩,⟨⟨Z971,(R Z6787 u80 80),Z971,Z971⟩,⟨(R u120 (R u100 Z2068 100) 120),Z7718,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z3547,(R (R Z5049 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5139 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z6842 u28 28),Z1103,Z1103⟩,⟨Z2160,Z7818,Z2160,Z2160⟩,Z3618⟩,⟨⟨Z294,(R (R Z5305 u115 115) u124 124),Z294,Z294⟩,⟨Z1341,Z7047,Z1341,Z1341⟩,Z2401,Z3868⟩,⟨⟨Z519,(R (R (R Z5575 u93 93) u114 114) u124 124),Z519,Z519⟩,⟨(R u65 Z1692 65),Z7266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4446 u114 114)⟩,⟨⟨(R u71 Z749 71),(R (R Z5805 u114 114) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1939,Z7506,Z1939,Z1939⟩,Z3352,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z6889,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2210,Z3677⟩,⟨⟨(R u71 Z329 71),(R Z5458 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,Z7112,Z1393,Z1393⟩,(R Z2503 u80 80),(R Z4050 u84 84)⟩,⟨⟨(R u12 Z561 12),(R Z5623 u124 124),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1749 100),(R Z7322 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2962 121),(R Z4594 u48 48)⟩,⟨⟨(R u1 Z828 1),Z6725,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1976 u118 118),(R Z7591 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3437,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5230 u93 93) u115 115),Z88,Z88⟩,⟨Z1187,Z6911,Z1187,Z1187⟩,Z2240,Z3735⟩,⟨⟨(R u71 Z361 71),(R (R Z5501 u115 115) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1553,(R Z7189 u80 80),Z1553,Z1553⟩,(R Z2586 u52 52),(R (R Z4162 u48 48) u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5718 u48 48),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1846 100),(R Z7403 u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 Z3060 121),(R (R Z4654 u48 48) u115 115)⟩,⟨⟨Z919,Z6758,Z919,Z919⟩,⟨(R u71 Z2018 71),Z7654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3506,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5269 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1253 57),(R Z6992 u28 28),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2320 u61 61),Z3825⟩,⟨⟨(R u65 Z428 65),(R (R Z5544 u48 48) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1609,Z7216,Z1609,Z1609⟩,(R u62 Z2790 62),(R Z4387 u93 93)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5755 u114 114),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z7444 u28 28) u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4922⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6800,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z7735 u28 28),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3572,(R Z5064 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5100 u84 84) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u53 53),Z6812,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2095 57),(R Z7748 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3591⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5279 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7003,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u62 Z2358 62),Z3839⟩,⟨⟨(R u12 Z455 12),(R (R Z5553 u93 93) u114 114),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z7222,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R Z2848 u53 53) u56 56),(R (R Z4396 u48 48) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5768 u48 48) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1897 u53 53),(R Z7458 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3318,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5146 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6863,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2183 u122 122),Z7837,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3642⟩,⟨⟨(R u7 Z317 7),(R (R Z5425 u93 93) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1373,(R Z7069 u80 80),Z1373,Z1373⟩,Z2432,Z3877⟩,⟨⟨(R Z543 u76 76),(R Z5603 u115 115),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1704 65),Z7278,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2939 57),(R Z4463 u124 124)⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1951,(R Z7522 u28 28),Z1951,Z1951⟩,Z3375,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5212,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),Z6894,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2224,Z3696⟩,⟨⟨Z334,(R Z5468 u115 115),Z334,Z334⟩,⟨(R Z1469 u61 61),Z7147,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u57 Z2509 57),Z4078⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5633 u48 48) u115 115),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1779,(R Z7356 u28 28),Z1779,Z1779⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4627 u109 109) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z6738 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z7599,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3452,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5240 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),(R Z6937 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u12 Z2252 12),Z3763⟩,⟨⟨(R u71 Z370 71),(R (R Z5514 u48 48) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1566 63),(R Z7195 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2637 u52 52),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z656,(R (R Z5726 u109 109) u114 114),Z656,Z656⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z7413 u28 28) u80 80),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4703 u115 115) u124 124)⟩,⟨⟨Z940,Z6773,Z940,Z940⟩,⟨(R (R Z2052 u36 36) u48 48),Z7675,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z3524,(R (R Z5031 u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z6823,Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z7763 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3608⟩,⟨⟨Z269,(R (R Z5287 u109 109) u115 115),Z269,Z269⟩,⟨(R u90 Z1317 90),Z7023,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u126 Z2386 126),Z3859⟩,⟨⟨Z484,(R (R (R Z5560 u93 93) u109 109) u114 114),Z484,Z484⟩,⟨(R (R Z1656 u80 80) u94 94),Z7241,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R Z5777 u114 114) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1924,(R Z7475 u80 80),Z1924,Z1924⟩,Z3326,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5155 u84 84) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z6871,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2188 u122 122),Z3649⟩,⟨⟨(R u71 Z321 71),(R Z5435 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z7074 u80 80),Z1384,Z1384⟩,(R (R Z2451 u109 109) u127 127),Z3881⟩,⟨⟨(R u12 Z548 12),(R Z5610 u48 48),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1720,Z7287,Z1720,Z1720⟩,(R u57 Z2946 57),(R Z4526 u48 48)⟩,⟨⟨(R Z782 u48 48),(R (R (R Z5841 u48 48) u114 114) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1959,Z7572,Z1959,Z1959⟩,Z3384,(R (R Z4974 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5222 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),Z6898,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2233,Z3712⟩,⟨⟨(R u7 Z338 7),(R (R Z5482 u109 109) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1473 u61 61),Z7160,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u121 (R u117 Z2550 117) 121),(R Z4102 u115 115)⟩,⟨⟨Z618,(R (R Z5645 u115 115) u124 124),Z618,Z618⟩,⟨(R Z1789 u36 36),Z7377,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z3021 57),(R (R Z4642 u109 109) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z6749 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z7618,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3489,(R Z5010 u124 124)⟩⟩,⟨⟨⟨Z141,Z5258,Z141,Z141⟩,⟨(R u120 Z1217 120),Z6953,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u100 Z2273 100),Z3780⟩,⟨⟨(R u1 Z398 1),(R Z5532 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u93 93),Z7202,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u117 Z2764 117),(R Z4232 u114 114)⟩,⟨⟨Z678,(R (R Z5733 u48 48) u115 115),Z678,Z678⟩,⟨(R u100 Z1857 100),(R Z7418 u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 Z3193 62),(R Z4910 u84 84)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R Z6783 u28 28) u80 80),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u100 Z2061 100),Z7699,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3534,(R (R Z5040 u48 48) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5121 u84 84) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z6835,Z1086,Z1086⟩,⟨Z2151,Z7783,Z2151,Z2151⟩,Z3614⟩,⟨⟨Z291,(R (R Z5296 u48 48) u124 124),Z291,Z291⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z7042,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u126 Z2393 126),Z3863⟩,⟨⟨Z493,(R (R (R Z5567 u48 48) u93 93) u115 115),Z493,Z493⟩,⟨(R u1 Z1666 1),(R Z7251 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2914 120),Z4434⟩,⟨⟨(R u71 Z745 71),(R (R Z5797 u48 48) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,Z7495,Z1931,Z1931⟩,Z3339,Z4956⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5170 u84 84) u109 109) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R Z6886 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2200,Z3665⟩,⟨⟨(R u71 Z326 71),Z5454,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,Z7089,Z1390,Z1390⟩,Z2486,Z3886⟩,⟨⟨(R u12 Z555 12),(R Z5617 u109 109),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1739 100),(R Z7304 u80 80),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u121 Z2956 121),(R Z4570 u115 115)⟩,⟨⟨(R u1 Z823 1),Z6509,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u118 118),(R Z7588 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3390,Z4982⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5227 u93 93) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z6904,Z1182,Z1182⟩,Z2237,Z3722⟩,⟨⟨(R u7 Z342 7),(R (R Z5492 u48 48) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1515 62),Z7179,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2582 u52 52),(R Z4146 u84 84)⟩,⟨⟨Z625,(R Z5712 u115 115),Z625,Z625⟩,⟨(R u100 Z1796 100),Z7387,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4650 u48 48) u114 114)⟩,⟨⟨(R u90 Z895 90),(R Z6754 u28 28),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u71 Z2012 71),Z7637,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3501,(R Z5016 u115 115)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5262 u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z6976,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2310,Z3792⟩,⟨⟨(R u65 Z422 65),(R (R Z5537 u93 93) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z7210,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4363 u124 124)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5745 u115 115) u124 124),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7436 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u63 Z3231 63),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z973,(R Z6788 u80 80),Z973,Z973⟩,⟨(R u120 Z2070 120),Z7719,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3548,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5140 u84 84) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z6844 u28 28),Z1105,Z1105⟩,⟨Z2161,Z7819,Z2161,Z2161⟩,Z3619⟩,⟨⟨Z295,(R Z5418 u93 93),Z295,Z295⟩,⟨Z1358,Z7048,Z1358,Z1358⟩,(R u63 Z2413 63),Z3873⟩,⟨⟨Z535,(R (R (R Z5579 u93 93) u115 115) u124 124),Z535,Z535⟩,⟨(R u65 Z1694 65),Z7267,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u120 Z2924 120),(R Z4447 u114 114)⟩,⟨⟨(R u71 Z751 71),(R (R Z5809 u115 115) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1942,(R Z7512 u28 28),Z1942,Z1942⟩,Z3353,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z6890,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2212,Z3689⟩,⟨⟨(R u71 Z330 71),(R Z5459 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1421 90),Z7122,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R Z2504 u80 80),Z4056⟩,⟨⟨(R u12 Z564 12),(R (R Z5625 u48 48) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u100 Z1751 100),Z7326,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2963 121),(R Z4602 u115 115)⟩,⟨⟨(R u65 Z840 65),Z6726,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z7592 u28 28),Z1977,Z1977⟩,Z3443,(R Z4986 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5233 u93 93) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1193,Z6912,Z1193,Z1193⟩,Z2241,Z3737⟩,⟨⟨(R u71 Z363 71),(R Z5510 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1554,(R Z7191 u80 80),Z1554,Z1554⟩,Z2632,(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5719 u114 114),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z7404 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4655 u48 48) u115 115)⟩,⟨⟨Z924,Z6759,Z924,Z924⟩,⟨(R u71 Z2019 71),Z7661,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3512,(R Z5024 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5270 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),(R Z6993 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2321 u61 61),Z3830⟩,⟨⟨Z436,(R (R Z5545 u93 93) u114 114),Z436,Z436⟩,⟨Z1614,(R Z7217 u28 28),Z1614,Z1614⟩,(R u62 Z2792 62),(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z705,(R Z5759 u124 124),Z705,Z705⟩,⟨(R u100 Z1866 100),(R (R Z7447 u28 28) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 (R u120 Z3304 120) 126),(R Z4923 u93 93)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6802,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2076 120),(R Z7737 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3574,(R (R Z5067 u84 84) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22082 ok22082)
