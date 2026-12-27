import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s40465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 8781415873493153955862) (lf 57349)) (node (lf 1297071879269629968) (lf 774704900767809564) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 44535120453641) (lf 1035933474257109050) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 1130496975696117792) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 221195) (lf 3441023) (lf 7969903251635556663322) (lf 221195)) (node (lf 32438613270563) (lf 8412679153700431380508) (lf 32438613270563) (lf 32438613270563)) (node (lf 14430150867) (lf 963875880487796800) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 1130522267282505802) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 981884783653765174) (lf 972870983906541610) (lf 12013723795)) (node (lf 132503030833297) (lf 125359358771240) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026697) (lf 1026937270387376212) (lf 136903762026697) (lf 136903762026697)) (node (lf 2105595) (lf 882780299124572168) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1116998268757737483) (lf 1044953873959813188) (lf 1269787)) (node (lf 483383) (lf 900819985864540214) (lf 483383) (lf 483383)) (node (lf 123710025212065) (lf 1130494775062216712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522845) (lf 882806691430170636) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335429) (lf 3375461) (lf 1044942875756363798) (lf 1335429)) (node (lf 1335331) (lf 8486276978811053899804) (lf 1335331) (lf 1335331)) (node (lf 1044953874296242312) (lf 116555346772026) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164155175485482) (lf 137999849930790) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 253969) (lf 954848891969896476) (lf 999900283084193824) (lf 253969)) (node (lf 11068532865974057410602) (lf 8855464061865049227292) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 119311307530437) (lf 9150611986836148224064) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103079349665842) (lf 7231754255613330292744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295408787) (lf 105562444922938) (lf 96762392526896) (lf 14295408787)) (node (lf 1515669) (lf 8855256905078282829868) (lf 1515669) (lf 1515669)) (node (lf 12765570287955625001034) (lf 8855464093750886432854) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17248821441) (lf 1044953869933281288) (lf 17248821441) (lf 17248821441))) (node (node (lf 981871590588432522) (lf 1080980466318344203) (lf 130857453862982) (lf 981871590588432522)) (node (lf 1153027619828400288) (lf 8486367065097252634678) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6913024035) (lf 1130494775330652172) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 999876089399083020) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1071984264730230806) (lf 1409392645)) (node (lf 15369347235) (lf 981870486714007580) (lf 15369347235) (lf 15369347235)) (node (lf 5436432397) (lf 15033253946) (lf 5436432397) (lf 5436432397)) (node (lf 62129856929895) (lf 138004279935018) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 15033491496) (lf 1071944679627030560) (lf 1695903)) (node (lf 3288719399) (lf 105557411708968) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 1008926176720928840) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147495) (lf 1044917586049024008) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 126453166161978) (lf 127556503666756) (lf 12282159251)) (node (lf 1107986675685179542) (lf 8412580083304722071596) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 1117012562409242714) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 1044916486805815308) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 1080983764853276683) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778593349) (lf 8855392018564662329398) (lf 6778593349) (lf 6778593349)) (node (lf 15638241477) (lf 1130496974890811412) (lf 15638241477) (lf 15638241477)) (node (lf 3244351) (lf 720657308937617428) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 3449251) (lf 792718201510559770) (lf 581639)) (node (lf 88859811084653856798556166) (lf 9150449837458353291292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 8412616123096857378880) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235950) (lf 15570763893) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 11879456909) (lf 900814488306286603) (lf 127555698212902) (lf 11879456909)) (node (lf 1450033) (lf 954873077803057192) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 1008923978502946900) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988264583256) (lf 7231889363602151653384) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14564139159) (lf 981890281211904064) (lf 1071975470918910040) (lf 14564139159)) (node (lf 3959840795) (lf 1008926174841880620) (lf 3959840795) (lf 3959840795)) (node (lf 6376087631) (lf 1117024657037197418) (lf 6376087631) (lf 6376087631)) (node (lf 3277077) (lf 720652910891106316) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 1080989264223535204) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 123157516992566) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 138004279771158) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342667) (lf 1044953870738587668) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 8191147084731138834454) (lf 548869)) (node (lf 12953329823) (lf 981870486713860124) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 954873077803057210) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465800) (lf 137999447277600) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1269899) (lf 100064886702087) (lf 1071984264998666266) (lf 1269899)) (node (lf 90068884532267570048622602) (lf 8412697168098940895260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 138003205521488) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 1026920777309929483) (lf 972870983906623530) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 1117018059967332392) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272265) (lf 1080980466318524500) (lf 15101272265) (lf 15101272265)) (node (lf 2105565) (lf 8781532959386884407304) (lf 2105565) (lf 2105565))) (node (node (lf 50031738707987) (lf 963880280480464968) (lf 999910174259494982) (lf 50031738707987)) (node (lf 450591) (lf 123157516599350) (lf 450591) (lf 450591)) (node (lf 1153045214564942040) (lf 1130511267736879112) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277089) (lf 972878683977744396) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3506533) (lf 127553415725078) (lf 1597575)) (node (lf 3422904355) (lf 819740897981153308) (lf 3422904355) (lf 3422904355)) (node (lf 7181262915) (lf 1026938369496236090) (lf 7181262915) (lf 7181262915)) (node (lf 893035) (lf 1130525563401519142) (lf 893035) (lf 893035))) (node (node (lf 1187979) (lf 123155772399644) (lf 882793493264105504) (lf 1187979)) (node (lf 11068532865974057410572) (lf 94561892663336) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 121510330671253) (lf 1080969471202246720) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 5682263782215928414216) (lf 2023603) (lf 2023603))) (node (node (lf 14295408773) (lf 117653516009483) (lf 1071953475719970864) (lf 14295408773)) (node (lf 30239992635415) (lf 981879282807029804) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 1026943874973335642) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 123159664312331) (lf 8781623067663315697738) (lf 15944730714125)) (node (lf 5570617411) (lf 7822320307239519846454) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 101164465954828) (lf 15369789603) (lf 15369789603)) (node (lf 3391789) (lf 1044953870201716748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122437) (lf 3342703) (lf 720660608143589402) (lf 1122437)) (node (lf 15369347205) (lf 85769020981276) (lf 15369347205) (lf 15369347205)) (node (lf 6241787917) (lf 1080989262411497530) (lf 6241787917) (lf 6241787917)) (node (lf 7584211047) (lf 138000521019440) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140957193) (lf 126453166161960) (lf 1071984265401319456) (lf 1140957193)) (node (lf 385067) (lf 125351036928040) (lf 385067) (lf 385067)) (node (lf 119311441748119) (lf 1035951073020133448) (lf 119311441748119) (lf 119311441748119)) (node (lf 974935) (lf 693629114103578632) (lf 974935) (lf 974935))) (node (node (lf 14429905047) (lf 131948912001035) (lf 122058139484230) (lf 14429905047)) (node (lf 16711622839) (lf 9150449846254446313516) (lf 16711622839) (lf 16711622839)) (node (lf 761941) (lf 1080989269927788644) (lf 761941) (lf 761941)) (node (lf 3244301) (lf 828744804203675660) (lf 3244301) (lf 3244301))) (node (node (lf 720662262378037388) (lf 126458870685798) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115941660810297348) (lf 8412679167994082541622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65428391780423) (lf 137998642053140) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 792714903646765076) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3187075) (lf 101165405175834) (lf 1122313)) (node (lf 127005875298467) (lf 900805694495195164) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 9150485886046581620800) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 138001863196740) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 792721505079361672) (lf 1080958476085461003) (lf 909818389160575014) (lf 792721505079361672)) (node (lf 35737416605737) (lf 109958276907048) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441764553) (lf 9150548947436481200212) (lf 119311441764553) (lf 119311441764553)) (node (lf 141303956185305) (lf 792708306576998408) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563844233) (lf 123158188351552) (lf 909834881834991684) (lf 14563844233)) (node (lf 4094124077) (lf 8855419034664868462636) (lf 4094124077) (lf 4094124077)) (node (lf 12913148743045081579550) (lf 137999850315814) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927))) (node (node (lf 10805829787) (lf 126450951569419) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 9150611981338590085174) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185963174) (lf 1130496975293464602) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3490125) (lf 828747003898052630) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3440987) (lf 101165136658454) (lf 548875)) (node (lf 12953329821) (lf 774704901707366428) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 1026930672914726970) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 1130525562998865952) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 3020136461) (lf 109960223064075) (lf 7231916398394055458848) (lf 3020136461)) (node (lf 95669055742090) (lf 9150566931048665137180) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 1130525566756962392) (lf 958563) (lf 958563))) (node (node (lf 1243008891726479364) (lf 1035927979182309430) (lf 101166881488944) (lf 1243008891726479364)) (node (lf 3691405347) (lf 819749694074175532) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 981902373625217110) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 999873890375745544) (lf 974943) (lf 974943))) (node (node (lf 85232590957989897410068490) (lf 1035937872303685643) (lf 122052099571782) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 1080963973643714614) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564909216) (lf 1130522262853320712) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227943) (lf 882782497476739084) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3424615) (lf 972859988790345750) (lf 1335443)) (node (lf 1466531) (lf 8043600157037493141532) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 123159932780602) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194605) (lf 1130500274902138922) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695889) (lf 1116978477548142603) (lf 972865486348402720) (lf 1695889)) (node (lf 15906218155) (lf 1080958476085461032) (lf 15906218155) (lf 15906218155)) (node (lf 990909030104334484) (lf 8412670170690432434248) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859795) (lf 666607516339306504) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 15032860679) (lf 1044953872617635888) (lf 14295408773)) (node (lf 101717107859607) (lf 94565114003500) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 8486529214475047567450) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 6493920523659648335884) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521677) (lf 117654858416139) (lf 1071978764487606352) (lf 51129505521677)) (node (lf 14161633475) (lf 900819988146356278) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 137998105182220) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 675621313334919188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 7231889373497756303386) (lf 13221601413)) (node (lf 30239321546787) (lf 7822284264148849655836) (lf 30239321546787) (lf 30239321546787)) (node (lf 12249124504285802479628) (lf 1117019159478976570) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449960551) (lf 1130522265537675312) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731785) (lf 136347495235595) (lf 1044931881713664038) (lf 2214731785)) (node (lf 909359) (lf 900825483422728232) (lf 909359) (lf 909359)) (node (lf 9076798002144061571222) (lf 8486529204579442917448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7231844327605877866504) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 900825487650652224) (lf 999910180299456586) (lf 10134659209)) (node (lf 1581241) (lf 9150485875051465343020) (lf 1581241) (lf 1581241)) (node (lf 14832853205) (lf 131956428636266) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489035404) (lf 131956428636171) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 1008926175512969270) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219110) (lf 1130491477466808342) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 1071957876316946452) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 1071957876719599642) (lf 9740205138888510980100)) (node (lf 1035927981531652230) (lf 1008922875233206300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130856783569098) (lf 8412670166292385923136) (lf 130856783569098) (lf 130856783569098)) (node (lf 1657386792662171728) (lf 1130534361507938372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1812127763) (lf 100064886734902) (lf 999890383050244134) (lf 1812127763)) (node (lf 62125695639569) (lf 123159530078248) (lf 62125695639569) (lf 62125695639569)) (node (lf 136904298930391) (lf 981901274113589332) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315055288) (lf 101164197134344) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14564139169) (lf 1035933476472012864) (lf 127556502732868) (lf 14564139169)) (node (lf 4094009373) (lf 1026915280154820652) (lf 4094009373) (lf 4094009373)) (node (lf 122610245099727) (lf 138002266234954) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 7231889365801174908940) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 1117019160485757030) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1080963973644107830) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 137999044624410) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 828750302432985110) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244383) (lf 127555698081814) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 7895981168451274506268) (lf 12953329809) (lf 12953329809)) (node (lf 118760746287240) (lf 1117002666804314170) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 1130500274633703462) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 774698310208405636) (lf 864776894657298439) (lf 8781442900588476366880) (lf 774698310208405636)) (node (lf 33538393350187) (lf 1080987066341130268) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632900) (lf 1080987068757049408) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 138004683096174) (lf 974931) (lf 974931))) (node (node (lf 1220755) (lf 1116992771199516683) (lf 127555698294832) (lf 1220755)) (node (lf 12282388643) (lf 8043600165833586163756) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 123159664476246) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018081) (lf 999873890375827464) (lf 17249018081) (lf 17249018081))) (node (node (lf 711654513434574986) (lf 123159530528852) (lf 127557845057606) (lf 711654513434574986)) (node (lf 106115221553312) (lf 7896071254737473241142) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181475939) (lf 1130484879725854732) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 127552744636428) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1089541) (lf 3441003) (lf 8191327228716233981974) (lf 1089541)) (node (lf 15235080355) (lf 864776894657544220) (lf 15235080355) (lf 15235080355)) (node (lf 119860392116362) (lf 1080983764853276730) (lf 119860392116362) (lf 119860392116362)) (node (lf 16175177957) (lf 1130514568553513002) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 105562176487464) (lf 7969903254934091546656) (lf 1302663)) (node (lf 15906218125) (lf 900819985864507432) (lf 15906218125) (lf 15906218125)) (node (lf 52232775720983) (lf 1008923977697640520) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 828744803935240200) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 125351036928007) (lf 909834889216999492) (lf 10256632915856606773254)) (node (lf 828762948696850582) (lf 7822284272944942678060) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 1035947768177016922) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 7453151215494289850380) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 1026940568519524363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4899512387) (lf 8043735279319965663286) (lf 4899512387) (lf 4899512387)) (node (lf 1603345246266892356) (lf 1130485979774369812) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3506491) (lf 7453178241490100633620) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3252619) (lf 8191120065332397817882) (lf 1105927)) (node (lf 56628540153895) (lf 8412580074508629049372) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 7822320312737077985344) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 16845832262) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436088337) (lf 94567328596012) (lf 909828290939273254) (lf 5436088337)) (node (lf 11745452199) (lf 1026926274868150312) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 9150620998433449492552) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7231871349203642138632) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416458903) (lf 954868679756480523) (lf 15570763856) (lf 12416458903)) (node (lf 4094124075) (lf 8855392013067104190508) (lf 4094124075) (lf 4094124075)) (node (lf 14832803997) (lf 9150621013826612281444) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 693631313797922828) (lf 3326223) (lf 3326223))) (node (node (lf 270367) (lf 1035953265466703883) (lf 270367) (lf 270367)) (node (lf 1026937276696404162) (lf 8855419040162426601526) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608643239) (lf 137998776188950) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 972858889278636052) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490069641) (lf 3539325) (lf 909811792090808346) (lf 13490069641)) (node (lf 162730472685576) (lf 8855392004271011168284) (lf 162730472685576) (lf 162730472685576)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 138003608223814) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403094675) (lf 900819990092513334) (lf 999900283755282474) (lf 10403094675)) (node (lf 91882494649641645491159056) (lf 123159932780584) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16711885015) (lf 1035951073825439828) (lf 16711885015) (lf 16711885015)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 972878685320429716) (lf 105562445267008) (lf 999906875724660804) (lf 972878685320429716)) (node (lf 4362526767) (lf 1080958476085968940) (lf 4362526767) (lf 4362526767)) (node (lf 1008928926708908190) (lf 1130484879457419272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 828759097855049740) (lf 3293467) (lf 3293467))) (node (node (lf 35736342749213) (lf 131950724382826) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453701) (lf 963875879145439290) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915977) (lf 1130525562596212762) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424597) (lf 828753600967917590) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 828759098526138390) (lf 90117)) (node (lf 10805829789) (lf 85765799608348) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 105560230330426) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664621465828) (lf 1130500274231050272) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 352267) (lf 3473791) (lf 972862187813601306) (lf 352267)) (node (lf 58827831877675) (lf 963856089278496796) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 8855401031261475225664) (lf 14698586323) (lf 14698586323)) (node (lf 141303419314353) (lf 1130525565817438282) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161207443) (lf 123157517230134) (lf 127554757902378) (lf 14161207443)) (node (lf 132504104607889) (lf 126458870415400) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368585) (lf 8855464092651374805076) (lf 14564368585) (lf 14564368585)) (node (lf 2056429) (lf 7969876220142187741192) (lf 2056429) (lf 2056429))) (node (node (lf 50029725442067) (lf 1116998270033264704) (lf 8781623064364780814404) (lf 50029725442067)) (node (lf 483375) (lf 954863182198292534) (lf 483375) (lf 483375)) (node (lf 123710025179297) (lf 1130496974085505032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178785) (lf 101164465569804) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597573) (lf 3391845) (lf 8781532967083465801750) (lf 1597573)) (node (lf 2886000675) (lf 774704904928591900) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1117009263874179130) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1130514568285077542) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 954848892238331932) (lf 127555698163744) (lf 647185)) (node (lf 11068532859376786292748) (lf 9150611967044938924060) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112149942421) (lf 1035933474525855808) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 630578719320277000) (lf 2056439) (lf 2056439))) (node (node (lf 1286293) (lf 109960223064122) (lf 972874282441424944) (lf 1286293)) (node (lf 12349489300) (lf 864785690750566444) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625000986) (lf 9150611998930776129622) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1157561459784024256) (lf 8781623031379431981064) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1286173) (lf 1117009263874179083) (lf 999910174259544138) (lf 1286173)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 7181459491) (lf 1130496974353940492) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 127552744718348) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 6493974574551758274586) (lf 4630683653)) (node (lf 1876131) (lf 123155771768860) (lf 1876131) (lf 1876131)) (node (lf 5033730061) (lf 131956428636218) (lf 5033730061) (lf 5033730061)) (node (lf 7584211051) (lf 1130534359763107882) (lf 7584211051) (lf 7584211051))) (node (node (lf 1695919) (lf 125351036780555) (lf 1044953871543894048) (lf 1695919)) (node (lf 401455) (lf 109955995090984) (lf 401455) (lf 401455)) (node (lf 103367511432038939215151174) (lf 981894677043822664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 5903651732698609958920) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 7114014727) (lf 1071964475802632260) (lf 14429642899)) (node (lf 1107986125593821334) (lf 8486367059599694495788) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869909) (lf 9150666044325327929434) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1117012562409111563) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 9150539923744552026166) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 1130500273425743892) (lf 15906676933) (lf 15906676933)) (node (lf 3277119) (lf 720657309608706068) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 3473785) (lf 7969786158045244817434) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 7822320292945868685340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 8486403099391829803072) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 16846225592) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 1035922479140667403) (lf 1071957877524906022) (lf 10805715081)) (node (lf 35737416622121) (lf 963880277192015912) (lf 35737416622121) (lf 35737416622121)) (node (lf 1549287205854937160) (lf 8412679184486756958292) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 206716307161204) (lf 828759097586614280) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10805747849) (lf 123158187737095) (lf 127558248497246) (lf 10805747849)) (node (lf 3959775259) (lf 8412697176895033917484) (lf 3959775259) (lf 3959775259)) (node (lf 6376087583) (lf 137997837049864) (lf 6376087583) (lf 6376087583)) (node (lf 3326229) (lf 7453205258689818394636) (lf 3326229) (lf 3326229))) (node (node (lf 253975) (lf 1117018060974129252) (lf 253975) (lf 253975)) (node (lf 1026937276696404100) (lf 1117015865104990262) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365787996386) (lf 1130534358420930582) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375437) (lf 1071984264596013076) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3342681) (lf 1044931880639922198) (lf 155655)) (node (lf 15100813471) (lf 123155771621404) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852041) (lf 963880277192015930) (lf 48933703852041) (lf 48933703852041)) (node (lf 1117024664621449416) (lf 1130514567882424352) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1400971) (lf 100064618266635) (lf 828753601639006240) (lf 1400971)) (node (lf 90068884532267569981440010) (lf 8486484144393913319452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 8486484164185122619456) (lf 14430134467) (lf 14430134467)) (node (lf 1153054011731837104) (lf 138003608223824) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 1026920779927552054) (lf 127554757984298) (lf 1220629)) (node (lf 1080969475564880016) (lf 1117019159478976552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711950553) (lf 1117009263874359380) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 909801896486158344) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 123158725189704) (lf 127556905418822) (lf 85231410240267290920763402)) (node (lf 11732417493144888000542) (lf 1026920777309962294) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1013431976714764448) (lf 137997836664840) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326241) (lf 999900281742016524) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3539301) (lf 1071939182068809750) (lf 1204363)) (node (lf 6644129827) (lf 7084369465202851627036) (lf 6644129827) (lf 6644129827)) (node (lf 7181393995) (lf 1035945568885194810) (lf 7181393995) (lf 7181393995)) (node (lf 7315742765) (lf 127554489851942) (lf 7315742765) (lf 7315742765))) (node (node (lf 1187975) (lf 123155772432412) (lf 8781532972581023940640) (lf 1187975)) (node (lf 11879686315) (lf 864785690750451752) (lf 11879686315) (lf 11879686315)) (node (lf 990910679573217476) (lf 1116998268758081600) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056419) (lf 5903624711100845686792) (lf 2056419) (lf 2056419))) (node (node (lf 1745045) (lf 119855827861562) (lf 972874282441506864) (lf 1745045)) (node (lf 3691307031) (lf 123156845510700) (lf 3691307031) (lf 3691307031)) (node (lf 122610379350219) (lf 123159932911706) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 5903624713299868942348) (lf 3252619) (lf 3252619))) (node (node (lf 33537051025429) (lf 123159664746582) (lf 999917870841004112) (lf 33537051025429)) (node (lf 13624713411) (lf 7896107283534492270646) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130511268005314572) (lf 15504007363) (lf 15504007363)) (node (lf 3440941) (lf 8781623033578455236620) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 8781370839695903424538) (lf 13221568645)) (node (lf 1876101) (lf 1080949679992553500) (lf 1876101) (lf 1876101)) (node (lf 6241689613) (lf 1117018059967332410) (lf 6241689613) (lf 6241689613)) (node (lf 62129856897071) (lf 1130514568956166192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214731789) (lf 7113867275) (lf 828755801064947750) (lf 2214731789)) (node (lf 7449468971) (lf 7114014760) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881943) (lf 123158724952136) (lf 122610110881943) (lf 122610110881943)) (node (lf 974903) (lf 7453178234893030866952) (lf 974903) (lf 974903))) (node (node (lf 118209782145171) (lf 136347495383051) (lf 15570763846) (lf 118209782145171)) (node (lf 12953526455) (lf 1008916279237083180) (lf 12953526455) (lf 12953526455)) (node (lf 6241820701) (lf 1117018066946818148) (lf 6241820701) (lf 6241820701)) (node (lf 3260685) (lf 675616914617319436) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084564) (lf 126458870415371) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 963870382929657910) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 1130525562193559572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 1044931880505704468) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 972878684917268506) (lf 40134925950981)) (node (lf 819750800901554310) (lf 8855337961075482624028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 7896161332227578953792) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 1130514570298343492) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1116987273641295883) (lf 91264834388006) (lf 1204243)) (node (lf 62125695672361) (lf 1117002666804314152) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 1008926177526235220) (lf 136903762043093) (lf 136903762043093)) (node (lf 136904835801273) (lf 7969786148149640167432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139157) (lf 1026926274868150279) (lf 107757508804676) (lf 14564139157)) (node (lf 4094124061) (lf 9150566939844758159404) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 138000118751274) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 747674508655378444) (lf 3277079) (lf 3277079))) (node (node (lf 10805829783) (lf 126453166194790) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 1035927976967716918) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365787996326) (lf 1130500273828397082) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3178833) (lf 693636811356061718) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 101165136740374) (lf 286739)) (node (lf 15100813469) (lf 7084324429206577840156) (lf 15100813469) (lf 15100813469)) (node (lf 128106595131529) (lf 1035937872303685690) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801099) (lf 138004279853088) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 80999653353768227677749252) (lf 819740903416971292) (lf 792721500045443104) (lf 80999653353768227677749252)) (node (lf 94569476931722) (lf 1026943870812586012) (lf 94569476931722) (lf 94569476931722)) (node (lf 8043744303020015894674) (lf 1026943873228505152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 1130534362850115672) (lf 958547) (lf 958547))) (node (node (lf 10182981046450943836164) (lf 100064887128118) (lf 101166881570864) (lf 10182981046450943836164)) (node (lf 1499315) (lf 7084369473998944649260) (lf 1499315) (lf 1499315)) (node (lf 52233044189259) (lf 9150566962934502342742) (lf 52233044189259) (lf 52233044189259)) (node (lf 909407) (lf 127552476200968) (lf 909407) (lf 909407))) (node (node (lf 120407194837147) (lf 1117002667811340360) (lf 15569911878) (lf 120407194837147)) (node (lf 106115288670369) (lf 1116992771199549494) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214430691488) (lf 1130525561388253192) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3260711) (lf 882782498147827724) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3457383) (lf 999881586957221910) (lf 1597587)) (node (lf 1859747) (lf 1008906382558543900) (lf 1859747) (lf 1859747)) (node (lf 120410416439491) (lf 1026940568519524410) (lf 120410416439491) (lf 120410416439491)) (node (lf 893029) (lf 138001058709546) (lf 893029) (lf 893029))) (node (node (lf 1302667) (lf 1116978478823964700) (lf 127554086813728) (lf 1302667)) (node (lf 130303739125901) (lf 1116987273641295912) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679573102740) (lf 954873079279550536) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859763) (lf 666607517010395144) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 15033491514) (lf 8781623053369664536624) (lf 1237015)) (node (lf 135802102669479) (lf 1080958476085575724) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1026940568922259546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 828743704692031500) (lf 3350935) (lf 3350935))) (node (node (lf 33537050976269) (lf 1080981567373705302) (lf 130857453862992) (lf 33537050976269)) (node (lf 15235375299) (lf 8855337975369133785142) (lf 15235375299) (lf 15235375299)) (node (lf 1603345246266892386) (lf 1130522263121756172) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3309873) (lf 8781325800401094754324) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1220741) (lf 3359091) (lf 765696603746287642) (lf 1220741)) (node (lf 56627600613411) (lf 7896071240443822080028) (lf 56627600613411) (lf 56627600613411)) (node (lf 12249124504285399777292) (lf 131948912394298) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 61030076833871) (lf 1130525564072607792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 8781442903887011250214) (lf 3288473609)) (node (lf 11879702699) (lf 954868679756480552) (lf 11879702699) (lf 11879702699)) (node (lf 1108004270019068054) (lf 9150611991234194735176) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130791) (lf 720650711867850760) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376981) (lf 900825483422728203) (lf 127556906319946) (lf 12416376981)) (node (lf 16711688377) (lf 1008922876306948140) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 136354475212906) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 136354475335800) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 8412697182392592056374) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400238163494748198) (lf 1130494776001740822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 882786895523250196) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 882790194058133530) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 8412670146501176623132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965257) (lf 8486457142587358347328) (lf 7583965257) (lf 7583965257)) (node (lf 1657386792662171696) (lf 138002265882694) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3422773267) (lf 864791193073483830) (lf 127554489548838) (lf 3422773267)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272279) (lf 8855419056655101018196) (lf 15101272279) (lf 15101272279)) (node (lf 1121531562716496056) (lf 909828288926007304) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14564139145) (lf 1035933474257109003) (lf 1071964470836248644) (lf 14564139145)) (node (lf 4362559543) (lf 8855464070661142249516) (lf 4362559543) (lf 4362559543)) (node (lf 1008928926708973774) (lf 16845283408) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195163) (lf 765688907164893196) (lf 3195163) (lf 3195163))) (node (node (lf 14966579351) (lf 1117019159478976523) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 1116992771199942710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 1130514567479771162) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 720658408449245206) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 1071957876451164182) (lf 1106053)) (node (lf 15100813457) (lf 8043555121041219354652) (lf 15100813457) (lf 15100813457)) (node (lf 127556839309448) (lf 963886874261880890) (lf 127556839309448) (lf 127556839309448)) (node (lf 13355938164705535475754) (lf 101166210785318) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 774704907479523466) (lf 864776894657298443) (lf 101165807747104) (lf 774704907479523466)) (node (lf 26941055131661) (lf 1117015863360159772) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 1117015865776078912) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091))) (node (node (lf 14295408787) (lf 1116992772475125814) (lf 1071957878195994672) (lf 14295408787)) (node (lf 12282388627) (lf 1008906383632285740) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 1080987070233444438) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 127552476282888) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043492070650799079562) (lf 1026937269984591883) (lf 1071975465952673862) (lf 8043492070650799079562)) (node (lf 140750441873584) (lf 8043645207327418089526) (lf 140750441873584) (lf 140750441873584)) (node (lf 6778806339) (lf 1130485979237498892) (lf 6778806339) (lf 6778806339)) (node (lf 3424553) (lf 1071933684510670860) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3457387) (lf 1044953870872805398) (lf 872488965)) (node (lf 12013887651) (lf 900805692213379100) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 1117012562409111610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177901) (lf 138000118448170) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 105557411561483) (lf 972865486348484640) (lf 1433735)) (node (lf 1062946280693907596) (lf 963870381587218472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 8412679177889687191624) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 7231799291609604079624) (lf 958565) (lf 958565))) (node (node (lf 10256777031044682629126) (lf 125351036928011) (lf 107764488208452) (lf 10256777031044682629126)) (node (lf 1107986675685277862) (lf 7896071249239915102252) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 8855473103149164445786) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 666609716033650700) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663781805736230924) (lf 1035947770123173978) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734143692867) (lf 1008922876978036790) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638241507) (lf 1130488178797658132) (lf 15638241507) (lf 15638241507)) (node (lf 3522875) (lf 693635711844433940) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3375481) (lf 1044928582373425178) (lf 73735)) (node (lf 56628003266595) (lf 8486367050803601473564) (lf 56628003266595) (lf 56628003266595)) (node (lf 6376005711) (lf 7896107289032050409536) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 138002266783818) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436219409) (lf 864785695515344940) (lf 101166210482214) (lf 5436219409)) (node (lf 16040452267) (lf 105560230330408) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 1080973869248757832) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781943) (lf 747672309632122888) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563942551) (lf 963875882433953856) (lf 130854232637520) (lf 14563942551)) (node (lf 4094124059) (lf 9150539918246993887276) (lf 4094124059) (lf 4094124059)) (node (lf 1008927827197329564) (lf 1080989262411546724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178773) (lf 8781343810401557757964) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 125351439925259) (lf 6375612447) (lf 6375612447)) (node (lf 954873085387358340) (lf 9150566945342316298294) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726957799) (lf 1130514567211335702) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 127553281507348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900799099506311300) (lf 3359103) (lf 84667764621338) (lf 900799099506311300)) (node (lf 1333091880732508168) (lf 9150539909450900865052) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5839167571) (lf 1008923977160769600) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363561) (lf 16846225478) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 954863185889493046) (lf 127555698245674) (lf 12013707411)) (node (lf 132503030849709) (lf 1026940568519524392) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709622493385) (lf 123159530258516) (lf 123709622493385) (lf 123709622493385)) (node (lf 892989) (lf 127555697967112) (lf 892989) (lf 892989))) (node (node (lf 972878684649324680) (lf 1080969472745799744) (lf 127556502814788) (lf 972878684649324680)) (node (lf 532535) (lf 1116987273641803820) (lf 532535) (lf 532535)) (node (lf 1008928926440472734) (lf 1130485978969063432) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326235) (lf 792710504929165324) (lf 3326235) (lf 3326235))) (node (node (lf 10625612834976808796176) (lf 136347495776267) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166964805) (lf 981890277923356730) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 138004279803930) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473749) (lf 747680006213517334) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 792716002487304214) (lf 155653)) (node (lf 106113677910173) (lf 864776894657396764) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852101) (lf 1080969471201902650) (lf 48933703852101) (lf 48933703852101)) (node (lf 1080992019110461640) (lf 138001058627616) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 614411) (lf 85770966892555) (lf 1044953871141240858) (lf 614411)) (node (lf 90067113590792198824411146) (lf 8855401011470265925660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 9150548936441364922432) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731837160) (lf 138004280197194) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013756563) (lf 123157516566539) (lf 1071950177185087530) (lf 12013756563)) (node (lf 864788446912544912) (lf 131956428636200) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 9150611997831264501844) (lf 16711885013) (lf 16711885013)) (node (lf 2056413) (lf 8191237149027105013768) (lf 2056413) (lf 2056413))) (node (node (lf 50031738724379) (lf 954873081225707592) (lf 111056043720774) (lf 50031738724379)) (node (lf 483359) (lf 963870381587251254) (lf 483359) (lf 483359)) (node (lf 141302345490593) (lf 1130500272620437512) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 909828289194442764) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1204359) (lf 3424613) (lf 82468741365782) (lf 1204359)) (node (lf 3422871587) (lf 8855211860285916020764) (lf 3422871587) (lf 3422871587)) (node (lf 6107553867) (lf 981902372551442490) (lf 6107553867) (lf 6107553867)) (node (lf 7584194667) (lf 137999850012710) (lf 7584194667) (lf 7584194667))) (node (node (lf 647199) (lf 963856091224653852) (lf 882793492593016864) (lf 647199)) (node (lf 90673421238059478307651596) (lf 9150620974244193681436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510599237829) (lf 8855473088855513284672) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 630578719991365640) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 109960491499578) (lf 999895880608301104) (lf 14295474325)) (node (lf 1499191) (lf 900814488306401324) (lf 1499191) (lf 1499191)) (node (lf 12765570287955624935450) (lf 1080981565830152278) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3162371) (lf 1044957168468213768) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 981902375571374166) (lf 1071967769371213898) (lf 18143888236565)) (node (lf 4765294659) (lf 8855301946572114755638) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 792710508083281932) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 1071933684510752780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 828750302701420570) (lf 9463472261)) (node (lf 1417349) (lf 1026906483658801180) (lf 1417349) (lf 1417349)) (node (lf 7315529797) (lf 136354475212858) (lf 7315529797) (lf 7315529797)) (node (lf 62129856929871) (lf 101166881873968) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600842271574581133446) (lf 126452897726504) (lf 8781623044573571514400) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 119852807700520) (lf 7449485359) (lf 7449485359)) (node (lf 103367511405016791359471638) (lf 9150566955237920948296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 6272586614173472079880) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282224791) (lf 7114014731) (lf 12348686406) (lf 12282224791)) (node (lf 12953526455) (lf 864785693569187884) (lf 12953526455) (lf 12953526455)) (node (lf 761947) (lf 1035953273654001764) (lf 761947) (lf 761947)) (node (lf 3178765) (lf 5682272791614206427148) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 1117012563684425818) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692805) (lf 8043744286519220420662) (lf 46734143692805) (lf 46734143692805)) (node (lf 1062977070778040516) (lf 137998641971220) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3506553) (lf 882806692369694746) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 8043681221830785957916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 900825485704495168) (lf 6375989319) (lf 6375989319)) (node (lf 131957436039342) (lf 130854232694894) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879456905) (lf 94565113888779) (lf 882796791127900198) (lf 11879456905)) (node (lf 62125695688745) (lf 981894675969933352) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549304248486510664) (lf 963886875604074580) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 206716307144792) (lf 7231916385199915925512) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14563942549) (lf 123158188318784) (lf 1071978769453793374) (lf 14563942549)) (node (lf 11584825526706189451290) (lf 8486484153190006341676) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376054863) (lf 137998105485324) (lf 6376054863) (lf 6376054863)) (node (lf 3162391) (lf 720652911562194956) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 47833655337027) (lf 1026920777712959542) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 1130491477735243802) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 5903651740395191353366) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 8781442895090918227990) (lf 155659)) (node (lf 123708011454623) (lf 1026906483658653724) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101460473106039095304) (lf 981894675969933370) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 61030211084363) (lf 137999447359520) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1663115) (lf 9328607239) (lf 747685503771656224) (lf 1663115)) (node (lf 783720904639398026) (lf 981870487788011548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 981890278997311552) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 16846225488) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 46731190509587) (lf 1035927978913873974) (lf 1044953872214982698) (lf 46731190509587)) (node (lf 1080969475564863632) (lf 136347495776296) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885001) (lf 1008926177660452950) (lf 16711885001) (lf 16711885001)) (node (lf 140754267504860) (lf 74772159971336) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85232590831888008332066826) (lf 1026930672914726923) (lf 1071967769371164742) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 1035927976698921014) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191840) (lf 1130514566271811592) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 127555697999884) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3359079) (lf 7969903249436533407766) (lf 1335435)) (node (lf 1368227) (lf 7822239228152575868956) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 1080981565829988410) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 138004279902246) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302673) (lf 1035913683047514123) (lf 909815090625691680) (lf 1302673)) (node (lf 97318390292621) (lf 981879282806915112) (lf 97318390292621) (lf 97318390292621)) (node (lf 990910679573217428) (lf 9150666030031676768320) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056403) (lf 828743704423596040) (lf 2056403) (lf 2056403))) (node (node (lf 10537312389) (lf 119852807700491) (lf 127555160637488) (lf 10537312389)) (node (lf 7986405415) (lf 1026915279751823404) (lf 7986405415) (lf 7986405415)) (node (lf 122610379350171) (lf 1080987070501879898) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 6124985642184786214924) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 1035945571099918422) (lf 127557845057616) (lf 33537051025421)) (node (lf 14161584323) (lf 1008916279908171830) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 137998105100300) (lf 15504007331) (lf 15504007331)) (node (lf 3457325) (lf 1071984264059142156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 828753601236353050) (lf 10000375941)) (node (lf 125355869618308) (lf 1116978477548388380) (lf 125355869618308) (lf 125355869618308)) (node (lf 7315431437) (lf 126450951569466) (lf 7315431437) (lf 7315431437)) (node (lf 7584211023) (lf 96764875636784) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473613) (lf 9329000488) (lf 828759099599880230) (lf 3288473613)) (node (lf 385063) (lf 131948912001064) (lf 385063) (lf 385063)) (node (lf 1108007568621101266) (lf 1080987069293920328) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 7986798679) (lf 693629114774667272) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 136348770959418) (lf 130854232637510) (lf 7896026205551422750854)) (node (lf 136902151184567) (lf 900814490588217388) (lf 136902151184567) (lf 136902151184567)) (node (lf 761885) (lf 126458870448230) (lf 761885) (lf 761885)) (node (lf 3293453) (lf 675616915288408076) (lf 3293453) (lf 3293453))) (node (node (lf 990879889489084556) (lf 15033491562) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 8855401025763917086774) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 1130534358286712852) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 101165002440724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 999900282681540634) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 9150485866255372320796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 8043735284817523802176) (lf 16040714443) (lf 16040714443)) (node (lf 62129856946225) (lf 1130522266879852612) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 127554489466918) (lf 1543675923)) (node (lf 62126769446957) (lf 963886874261880872) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384981) (lf 8412697198885266473044) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315186392) (lf 8781442887394336833544) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12416458889) (lf 1026926277217255488) (lf 972885277557702724) (lf 12416458889)) (node (lf 4362575917) (lf 123156845903916) (lf 4362575917) (lf 4362575917)) (node (lf 123710025162959) (lf 138001863581764) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293463) (lf 747674509326467084) (lf 3293463) (lf 3293463))) (node (node (lf 14966595743) (lf 1080990361923141643) (lf 14966595743) (lf 14966595743)) (node (lf 56630687948871) (lf 8855473083357955145782) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 138001058578458) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211601) (lf 1044919786011836438) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 972878684648833046) (lf 548883)) (node (lf 106113677893777) (lf 7379472334386467536924) (lf 106113677893777) (lf 106113677893777)) (node (lf 128107668906121) (lf 109958276907066) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 1130534359092019232) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 85765799510027) (lf 792721500716531744) (lf 6346382602072256233604)) (node (lf 95668988559498) (lf 1035951070067343388) (lf 95668988559498) (lf 95668988559498)) (node (lf 1744981) (lf 1035951072483262528) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 138004280361054) (lf 958515) (lf 958515))) (node (node (lf 1243039678052057092) (lf 1080963973643681803) (lf 972878686393663536) (lf 1243039678052057092)) (node (lf 1466531) (lf 7379517379178834346028) (lf 1466531) (lf 1466531)) (node (lf 52233044189211) (lf 1026943874704900182) (lf 52233044189211) (lf 52233044189211)) (node (lf 210014640652382) (lf 909801896888844296) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407060603027) (lf 963886877550231636) (lf 130849266335814) (lf 120407060603027)) (node (lf 141300197695665) (lf 7379562420672666271798) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 138004279656456) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 76971183226892) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3359083) (lf 127553415806998) (lf 1597603)) (node (lf 11476983971) (lf 8412535038512355262492) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 1035947767908483130) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693613) (lf 1130511270018580522) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 100059182333963) (lf 1071944679626948640) (lf 1433739)) (node (lf 11879686285) (lf 100059450884136) (lf 11879686285) (lf 11879686285)) (node (lf 1761367) (lf 8855392028460266979400) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7969660047360073564168) (lf 1728691) (lf 1728691))) (node (node (lf 47830836371475) (lf 15032860683) (lf 1071984266475061296) (lf 47830836371475)) (node (lf 100617327796375) (lf 1116987273641410604) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 8855464095949909688410) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7231790286609372577804) (lf 3482023) (lf 3482023))) (node (node (lf 51129237020685) (lf 1117010364392734806) (lf 8781650096957661364312) (lf 51129237020685)) (node (lf 1017928978064244931) (lf 9150485880549023481910) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603340847750594628) (lf 1130525561656688652) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3359035) (lf 828747003763834900) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3391859) (lf 7453250302382673575962) (lf 13221666949)) (node (lf 30239724216359) (lf 8043645193033766928412) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 136347495776314) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 138004279984176) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957257) (lf 819749699509993516) (lf 882806693175001126) (lf 5435957257)) (node (lf 11879702695) (lf 963875879145439272) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621101206) (lf 1035937872572366920) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16712130775) (lf 720650712538939400) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563860629) (lf 900825487919087680) (lf 118759604551760) (lf 14563860629)) (node (lf 2039993) (lf 8412670155297269645356) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 1117024664016584816) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 693631313126834188) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 136354475212811) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 8486484158687564480566) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012120989734) (lf 1130496975025029142) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 882786896194338836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152083120300038) (lf 3473789) (lf 7453367395972985421850) (lf 9740205152083120300038)) (node (lf 26940786663433) (lf 8486457122796149047324) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416017) (lf 954868681233039424) (lf 5436416017) (lf 5436416017)) (node (lf 1657386792661942320) (lf 16844980294) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5570256915) (lf 864791188308672523) (lf 101166478835754) (lf 5570256915)) (node (lf 91882494582086001678942224) (lf 981902372551442472) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043081) (lf 9150566961834990714964) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058409375531192) (lf 101164197216264) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 828750302433935496) (lf 105562176831552) (lf 909834882237677636) (lf 828750302433935496)) (node (lf 4362559535) (lf 9150611975841031946284) (lf 4362559535) (lf 4362559535)) (node (lf 8265145767599913156766) (lf 138003608412254) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244315) (lf 7453250294686092181516) (lf 3244315) (lf 3244315))) (node (node (lf 999887088878043286) (lf 1117019160754192486) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98531217821735768159698950) (lf 900825483422728250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 137999044706330) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375445) (lf 7969714098252183502870) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 882787995034877974) (lf 1138821)) (node (lf 15101075617) (lf 1008900885000323100) (lf 15101075617) (lf 15101075617)) (node (lf 1044953874296242312) (lf 981901273039798330) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13355938164705535279146) (lf 138001058676774) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 774704907278172292) (lf 864776899690758172) (lf 101165807829024) (lf 774704907278172292)) (node (lf 59926672416811) (lf 8486529180390187106332) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974708232082422267924) (lf 1026926275271098432) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 811059) (lf 5682227753418909384712) (lf 811059) (lf 811059))) (node (node (lf 10537312403) (lf 105562176487482) (lf 882802288686039088) (lf 10537312403)) (node (lf 1515699) (lf 8412535047308448284716) (lf 1515699) (lf 1515699)) (node (lf 52232909840411) (lf 1117015867252473942) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952545) (lf 1071931485487497224) (lf 17248952545) (lf 17248952545))) (node (node (lf 981871590655615114) (lf 1035944469373550603) (lf 127558247759942) (lf 981871590655615114)) (node (lf 140750441873568) (lf 1008911881861595190) (lf 140750441873568) (lf 140750441873568)) (node (lf 6778806307) (lf 1130488178260787212) (lf 6778806307) (lf 6778806307)) (node (lf 3457321) (lf 1044946173620207628) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3506539) (lf 8781623039076013375510) (lf 1409359877)) (node (lf 15235113123) (lf 954848888547131420) (lf 15235113123) (lf 15235113123)) (node (lf 5436432453) (lf 125359358771258) (lf 5436432453) (lf 5436432453)) (node (lf 15906676909) (lf 1130522265135022122) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 105562444922920) (lf 999887084515360800) (lf 1695879)) (node (lf 1433647) (lf 981884780365135912) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 963880278534307912) (lf 47834326425623) (lf 47834326425623)) (node (lf 958549) (lf 675614715594063880) (lf 958549) (lf 958549))) (node (node (lf 10256777044239291965446) (lf 126452897726522) (lf 972885284000301124) (lf 10256777044239291965446)) (node (lf 1107986675685277846) (lf 8043645201829859950636) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 9150621008329054142554) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 7969660049559096819724) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 1035947767908483083) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704818755) (lf 8412670160794827784246) (lf 5704818755) (lf 5704818755)) (node (lf 15369789637) (lf 1130491477332590612) (lf 15369789637) (lf 15369789637)) (node (lf 3162431) (lf 8781343814799604269076) (lf 3162431) (lf 3162431)))) (node (node (node (lf 188423) (lf 3408249) (lf 8781415875692177211418) (lf 188423)) (node (lf 56628540137507) (lf 864776897476165660) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449747535) (lf 8043681241621995257920) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 16845832272) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731940489) (lf 864785690750451723) (lf 972878685722574886) (lf 9731940489)) (node (lf 16040452263) (lf 1080969471201902632) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 1117002666804592712) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577650871) (lf 747672310303211528) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 963875879145439243) (lf 999917876880851032) (lf 12416376969)) (node (lf 33539064422427) (lf 1008923975818592300) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826911) (lf 1117019159479009382) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 828750301761896460) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 125353654567012) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 1026943872557416502) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 137998776270870) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457353) (lf 972858889278717972) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 3383707) (lf 127553684160538) (lf 1138699)) (node (lf 162730942472200) (lf 8043744272225569259548) (lf 162730942472200) (lf 162730942472200)) (node (lf 6107603027) (lf 8412679173491640680512) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 138004682096710) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 1071957877793341482) (lf 14161191059)) (node (lf 132504104607919) (lf 1080983764853276712) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 1080987070099226708) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 1071957875511640072) (lf 761917) (lf 761917))) (node (node (lf 972878685320429704) (lf 1080969471201902603) (lf 1071964470836330564) (lf 972878685320429704)) (node (lf 532527) (lf 9150666019036560490540) (lf 532527) (lf 532527)) (node (lf 1004422578034032798) (lf 1130488177992351752) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375389) (lf 792710505600253964) (lf 3375389) (lf 3375389))) (node (node (lf 1297054836638056464) (lf 136348770959466) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 40136939708425) (lf 123158187737146) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 1130534358689366042) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490133) (lf 765694405394120726) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 792716003158392854) (lf 286725)) (node (lf 123705863954589) (lf 954848888546983964) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 1116998268757737530) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1130511269347491872) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155211) (lf 9060024331) (lf 8781623041275036631066) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 1008926173768138780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1008926176184057920) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 1130534361910591562) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14161240211) (lf 123157517262902) (lf 7969903260431649685546) (lf 14161240211)) (node (lf 1080969475564880044) (lf 136354475212840) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136904298930377) (lf 9150621005030519259220) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 1044942874816839688) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 954873077803057163) (lf 972888576092618822) (lf 50031738740763)) (node (lf 450607) (lf 981884780365168694) (lf 450607) (lf 450607)) (node (lf 123709890961569) (lf 138001058430984) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244321) (lf 101164465651724) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3457381) (lf 972859988790263830) (lf 1335431)) (node (lf 6644097059) (lf 9150359765465805717532) (lf 6644097059) (lf 6644097059)) (node (lf 6107521091) (lf 123159664312378) (lf 6107521091) (lf 6107521091)) (node (lf 7315742821) (lf 1130522264866586662) (lf 7315742821) (lf 7315742821))) (node (node (lf 81605370723245044590002182) (lf 963856091493089308) (lf 7453367399271520305184) (lf 81605370723245044590002182)) (node (lf 11068532865973856059404) (lf 1116978477548781596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311307415701) (lf 9150620994035402981440) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 7969624018563054534664) (lf 2023635) (lf 2023635))) (node (node (lf 1220741) (lf 116553870163979) (lf 127555160555568) (lf 1220741)) (node (lf 3691405351) (lf 954857684640153644) (lf 3691405351) (lf 3691405351)) (node (lf 12765561280206010400794) (lf 1117010363385987158) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 123159664713814) (lf 1044953874362466378) (lf 18143888236557)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130500272888872972) (lf 15369789635) (lf 15369789635)) (node (lf 3375405) (lf 8191327223218675843084) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 720660607472500762) (lf 10000343173)) (node (lf 1876141) (lf 1035913683047759900) (lf 1876141) (lf 1876141)) (node (lf 5436383245) (lf 125351439925306) (lf 5436383245) (lf 5436383245)) (node (lf 62129856929839) (lf 138001058758704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187857) (lf 126450682626059) (lf 8781650066171335786528) (lf 1187857)) (node (lf 3154468903) (lf 15032860712) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038389123694614) (lf 1026943873765376072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974951) (lf 828747002958528520) (lf 974951) (lf 974951))) (node (node (lf 14429708439) (lf 9329000506) (lf 118759604551750) (lf 14429708439)) (node (lf 1515703) (lf 8855301941074556616748) (lf 1515703) (lf 1515703)) (node (lf 6241869853) (lf 125359358820452) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 6493929530858903093260) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 125359359058020) (lf 121506840682637) (lf 121506840682637)) (node (lf 6778691653) (lf 1008923976489680950) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 1130514567077117972) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1044928581970771988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3539321) (lf 909828290133966874) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 1008916278163341340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 8855337980866691924032) (lf 7449731143) (lf 7449731143)) (node (lf 1080995317645164718) (lf 138004682702958) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 94567328989228) (lf 882796791798988838) (lf 11879587985)) (node (lf 62126769446959) (lf 123158724673576) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905775456473) (lf 792708305905909768) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416360585) (lf 123158187737099) (lf 130857454469230) (lf 12416360585)) (node (lf 4362575931) (lf 981879283881033772) (lf 4362575931) (lf 4362575931)) (node (lf 6376054815) (lf 137999045009434) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 8781370831999322030092) (lf 3211543) (lf 3211543))) (node (node (lf 778271) (lf 1117018061242564708) (lf 778271) (lf 778271)) (node (lf 47834058006599) (lf 8855464076158700388406) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071984270166999206) (lf 1130494776270176282) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3440973) (lf 6493947550754970746902) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3391835) (lf 882806692101259286) (lf 286731)) (node (lf 10805813393) (lf 6715389547731715719196) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906181) (lf 123158724673594) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084331) (lf 1130522264463933472) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1155085) (lf 105562176487435) (lf 828759099197227040) (lf 1155085)) (node (lf 783720904639398026) (lf 8855419025868775440412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 8855419045659984740416) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011597586608) (lf 138004682096720) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 46731190509573) (lf 1035927976698888203) (lf 8781623050071129653290) (lf 46731190509573)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843240136) (lf 8412697199984778100822) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 974959) (lf 972852292208869384) (lf 974959) (lf 974959))) (node (node (lf 85232590957989897477251082) (lf 1035937874518523976) (lf 118753162035270) (lf 85232590957989897477251082)) (node (lf 4362477601) (lf 100062672142390) (lf 4362477601) (lf 4362477601)) (node (lf 1153045214564941984) (lf 137997836746760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 1071957875780075532) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3408231) (lf 1044946174291296278) (lf 1597579)) (node (lf 1400995) (lf 7896026204447548293148) (lf 1400995) (lf 1400995)) (node (lf 58829979607107) (lf 1117010363385823290) (lf 58829979607107) (lf 58829979607107)) (node (lf 925805) (lf 1130534359494672422) (lf 925805) (lf 925805))) (node (node (lf 1433745) (lf 1116978478555529244) (lf 87966299504672) (lf 1433745)) (node (lf 11611234445) (lf 123156845396008) (lf 11611234445) (lf 11611234445)) (node (lf 972894631594852500) (lf 1008922878185996360) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056371) (lf 7231790284410349322248) (lf 2056371) (lf 2056371))) (node (node (lf 14295474325) (lf 119856096297018) (lf 8191327243009885143088) (lf 14295474325)) (node (lf 101717107957927) (lf 1035922479140782124) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1117015867520909402) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 6272559594774731063308) (lf 3285391) (lf 3285391))) (node (node (lf 18143888187405) (lf 1035945568885194763) (lf 1071975465952673872) (lf 18143888187405)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1130514566540247052) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 6493929535256949604372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155205) (lf 3457393) (lf 828755800259641370) (lf 1155205)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 12249124497688330010636) (lf 1080990361923141690) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584210991) (lf 138000521101360) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957261) (lf 131950724382760) (lf 792724799251415078) (lf 5435957261)) (node (lf 7449468967) (lf 136347495383080) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176150) (lf 1117015866312949832) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 7986798647) (lf 7969687068957837836296) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 900825483422728199) (lf 111063023091786) (lf 10805764245)) (node (lf 16711622839) (lf 8855337969871575646252) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1080990369439416422) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 8781325796003048243212) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 131956428824688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 1130488178931875862) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260741) (lf 101165002522644) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 127555698114586) (lf 9740061023700435124228)) (node (lf 1035927981061849222) (lf 8043735265026314502172) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040845519) (lf 1008922877649125440) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 1130525565414785092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 100064618299446) (lf 972868784883367974) (lf 1812111379)) (node (lf 62126769446953) (lf 981901273039798312) (lf 62126769446953) (lf 62126769446953)) (node (lf 123709622509769) (lf 8486484175180238897236) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315186360) (lf 882806691161735176) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14563942537) (lf 1026926274868150283) (lf 999906875724578884) (lf 14563942537)) (node (lf 4362575901) (lf 1117015864433901612) (lf 4362575901) (lf 4362575901)) (node (lf 123710025162911) (lf 16845283398) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326231) (lf 828755799320117260) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1080990363735162982) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 9150620988537844842550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 1130511268944838682) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 8781343815899115896854) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3162463) (lf 999900282413105174) (lf 548899)) (node (lf 123708011454621) (lf 7822194192156302082076) (lf 123708011454621) (lf 123708011454621)) (node (lf 127557845983428) (lf 1080973869248479290) (lf 127557845983428) (lf 127557845983428)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 702640716170477700) (lf 85771235573788) (lf 7969786161343779700768) (lf 702640716170477700)) (node (lf 1417261) (lf 123155772162076) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 123158188081216) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 1130534363252768862) (lf 974947) (lf 974947))) (node (node (lf 1243039678521843716) (lf 1080963975456096310) (lf 999900284157935664) (lf 1243039678521843716)) (node (lf 1466515) (lf 7822239236948668891180) (lf 1466515) (lf 1466515)) (node (lf 51133398212635) (lf 1035951073959657558) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018097) (lf 972852292208951304) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407194820755) (lf 123159530496084) (lf 999917870841004102) (lf 120407194820755)) (node (lf 141300197630113) (lf 7822284278442500816950) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040483) (lf 1130534357481406472) (lf 6913040483) (lf 6913040483)) (node (lf 3326247) (lf 972854491232124940) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 1071939182068891670) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 819740901202378780) (lf 12013854883) (lf 12013854883)) (node (lf 119860593516682) (lf 119853881704506) (lf 119860593516682) (lf 119860593516682)) (node (lf 892973) (lf 138000118366250) (lf 892973) (lf 892973))) (node (node (lf 1695883) (lf 3892641803) (lf 909815091028377632) (lf 1695883)) (node (lf 15906250925) (lf 864791188308672552) (lf 15906250925) (lf 15906250925)) (node (lf 52232775721031) (lf 9150539933640156676168) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126035161941164210) (lf 1044916486537379848) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47832447049751) (lf 15033524282) (lf 107764488126532) (lf 47832447049751)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 9150612001129799385178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 666609715362562060) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 123159933182042) (lf 1071984269159415896) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 7896161326730020814902) (lf 1613893) (lf 1613893)) (node (lf 1603345245797105732) (lf 1130534357749841932) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3391803) (lf 693635711173345300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3473779) (lf 7969759136447480545306) (lf 1613957)) (node (lf 56628003282983) (lf 1008911880116764700) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465227) (lf 1117024657037197370) (lf 5436465227) (lf 5436465227)) (node (lf 7449927759) (lf 1130534360165761072) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 94561892663307) (lf 101166210400294) (lf 3288604689)) (node (lf 16040468655) (lf 981890277923356712) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 8855473093253559795784) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 828753600028393480) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805764233) (lf 954868679756480519) (lf 122058139484240) (lf 10805764233)) (node (lf 16711688377) (lf 954857686116761644) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 8855473108646722584676) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 136354475368568) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 981884781439172662) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777123) (lf 1130500273559961622) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 81369229738004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490004101) (lf 3506557) (lf 882790194729222170) (lf 13490004101)) (node (lf 162730942472230) (lf 954848890023739420) (lf 162730942472230) (lf 162730942472230)) (node (lf 12396716465226540187664) (lf 8855392024062220468288) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792527724592) (lf 138003205521478) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10134659219) (lf 864791193341919286) (lf 101166478917674) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 123159664312360) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384969) (lf 1026943874570682452) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 972878683709308936) (lf 2056411) (lf 2056411))) (node (node (lf 972865490509791368) (lf 105560230330379) (lf 972885277557784644) (lf 972865490509791368)) (node (lf 532539) (lf 9150620983040286703660) (lf 532539) (lf 532539)) (node (lf 1008928926708973726) (lf 1130480481410842632) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3277083) (lf 765688907835981836) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 131948912394251) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 954868679756480570) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1130522264061280282) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391829) (lf 1044923084546768918) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 882787995705966614) (lf 1204357)) (node (lf 8265006124671624773776) (lf 8412490002516081475612) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127557845983368) (lf 123159530078266) (lf 127557845983368) (lf 127557845983368)) (node (lf 13355929156955920744490) (lf 1130511269750145062) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 139275) (lf 900805696441352220) (lf 972878685319921696) (lf 139275)) (node (lf 11068316686594672508940) (lf 1026906484061798428) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 102762974726246480931749908) (lf 8855464081656258527296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 5903588682303826657288) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 105557411708939) (lf 882802289357127728) (lf 117108525670547)) (node (lf 1466517) (lf 819749697295401004) (lf 1466517) (lf 1466517)) (node (lf 50033349713947) (lf 1026938369899003990) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 8191327221019652587528) (lf 17248952513) (lf 17248952513))) (node (node (lf 981870491076804746) (lf 116555346771979) (lf 1071978764487606342) (lf 981870491076804746)) (node (lf 140750441808032) (lf 8412580088802280210486) (lf 140750441808032) (lf 140750441808032)) (node (lf 7181492323) (lf 1130491476795719692) (lf 7181492323) (lf 7181492323)) (node (lf 3195179) (lf 972854491232206860) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 8781650060673777647638) (lf 4630585349)) (node (lf 1417379) (lf 963856087936090140) (lf 1417379) (lf 1417379)) (node (lf 6241787979) (lf 126458870415418) (lf 6241787979) (lf 6241787979)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 117656804573224) (lf 127554086895648) (lf 1433759)) (node (lf 3288719403) (lf 1026920777309929512) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 8855401035659521736776) (lf 52232641372183) (lf 52232641372183)) (node (lf 991351) (lf 675614716265152520) (lf 991351) (lf 991351))) (node (node (lf 84023517546408279781031942) (lf 126450682773515) (lf 999906881764573252) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 1008911881190506540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1080983764853407834) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 119853881704459) (lf 88521223397517) (lf 88521223397517)) (node (lf 5704851525) (lf 954863183674900534) (lf 5704851525) (lf 5704851525)) (node (lf 15906709733) (lf 1130494775867523092) (lf 15906709733) (lf 15906709733)) (node (lf 3211583) (lf 828750302298767380) (lf 3211583) (lf 3211583)))) (node (node (node (lf 319495) (lf 3424633) (lf 828759098794573850) (lf 319495)) (node (lf 88858040197222780681601030) (lf 8855301932278463594524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1008916280579260480) (lf 5302214727) (lf 5302214727)) (node (lf 131957436235982) (lf 138003608961118) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10805715085) (lf 864785695783780396) (lf 999900283486847014) (lf 10805715085)) (node (lf 1071953480082866342) (lf 1116998268757737512) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526426882121) (lf 9150666034429723279432) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 7969741112153366380552) (lf 2039929) (lf 2039929))) (node (node (lf 14563860617) (lf 981890277923356683) (lf 127557845844056) (lf 14563860617)) (node (lf 3959840811) (lf 8855401020266358947884) (lf 3959840811) (lf 3959840811)) (node (lf 6376087639) (lf 9150666050922397696102) (lf 6376087639) (lf 6376087639)) (node (lf 3227925) (lf 7231844329804901122060) (lf 3227925) (lf 3227925))) (node (node (lf 253979) (lf 1080989262411497483) (lf 253979) (lf 253979)) (node (lf 8412670170696942895236) (lf 1035951071812173878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 1130525562327777302) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 127553281589268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 3408255) (lf 1071941381092065306) (lf 106507)) (node (lf 1400875) (lf 1008923974744850460) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 8486466149786613104704) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363505) (lf 138002265931850) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 963870385144250422) (lf 93463857643562) (lf 10403111059)) (node (lf 132504104607917) (lf 1117012562409111592) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 1117015867118256212) (lf 15101272277) (lf 15101272277)) (node (lf 1711431637323710524) (lf 882780298453483528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 972878685320413320) (lf 1116998269764829248) (lf 8191327254005001420868) (lf 972878685320413320)) (node (lf 3959873583) (lf 864791188308705334) (lf 3959873583) (lf 3959873583)) (node (lf 123710025212121) (lf 1130491476527284232) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490077) (lf 8781442889593360089100) (lf 3490077) (lf 3490077))) (node (node (lf 10625612834976808796176) (lf 1117024657037197323) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 1026926274868150330) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 1130494776672829472) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359063) (lf 1044928582104989718) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p40465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21443ce5343a6ae0e049a1535989ae056c2665357a65e4cd49ab821d17c1497e053925f00e14d5e99793350e024cc29aac8450ea94d4e380816302ce0e729a8c153269f053c1ce5343928e4cbc99a83510dee1c046f6934307391cde39b87fca69b0b5492a53478e0a02fc05681e9268e0c129a5c6bf0dc54d2625c855d09a2163468c5347856a07429a2c87f101f21c4407534383d208440ce485f90c2217a9a0c757014d4cfe08583228fef21c43fb533d82460c8a99dc4f30b194cc61a8839ca65f0e34998932ea67319bc629533796620ddc5a25335a662300a999c05f24ce097c9688de8a6630e041bb8ba2a65f0dec5c7532d81120a4c1488031017e4942995c1e9253949960f79264a653022437b80f90382067a954c0df25511d763ae886b0e754c9e6f486151be515de2bb8d7ca64b1c04381846f0d1e1992991c2bf0582385a990c4651c414c7e06e92e6a63b02b405992589b774c746dd8d99034a36726ddc1af034e36ea98ecdbd1bca06a46cf531b8cc219a4335845505ed4c6670581d71bb51cbe397865780be1d543c980a70cae099a98bc287262b029c948879ea627115497d92aea623088c2e58266a61f21643c8530d82723752985c0d3019a35da984c7870e7b216439e52f580be09d497a53078c2a388a395c72b25794c162338e20a607017405392b5027d4c060b68d80a5ff1bdc25a84bf0afa38a297ec0db014d1ed643e87b4a5f71bdc97cc08d086d4bde06b80d31afd4bd601e806ea5e7388c2e58e72a5e321ac3a35263a4c60bd28f0cde70b9637c2429c6a10dfe478442952ef809e0252971d2e325cd4bb63c792eb90d61e7a959d2b30f214ba60288098a5cf021c0228094a5cb190c62652e38e0a055c0a881caa5c31c140228047039d4abe23184671ce51cce3ed8731814e1ccc3ac47278f1a1e5439387310e721f6495752df8ea6029a955d2ab058a1bdc9568de91c6e38ec6c184670cde34ec627818725bb029c3a787530e4e1cac39c87d5255f4abc03952db874a4b6605383f10ea64b5e42c87d4a5ab0abc14852d380be018471052d184420a52967c22304c14b3672492cb8b964b261d383f4a58f3924962c3a7097e0fd2961c03105294b0694e8e02a57f119c72452658112499295ec76902714aee07892b0a57301bc002813885ef0bdc05347b38f6611746c752b1a562029a95bc8590ed13296654865119494ad63b492b390b21d4a958c72f0ea91ece16292ab1b1e029c33782f78eae0bdc39887b2a55f00241f852ad8102020c6f452ab81b6034c6c752a9810e071492c52a790d21d92952c06f2547029c92fd25f0e711dde4228776a5430e340fd472f8e5e1dac09c525da4ba3a3a94fc1dd02714a760df9286a537058c191529990d21e3294bc86b0ee54a561178294a52721a43e8529190d61d42947c78303f94a360fd928b814e4a2692f8782a50f1bdc942c0890339496e92d81a7010e36da941c0ad06094a063b588450f2549fe09c806f0eca21a439c527d83f649ee08892798f0a49de435875ca4eb0364747520b811a482a939c7310f2949c60b68d96a4df21c441b526d8f2a029c3988756a4cb1bdc932526b8e921cac3af8110a4d3022493252678446097a932c0ff03410bce1799263814e49863d8925f90d21d3a92ec0db05e61ec4393874f014e116473e525b834606940d38dcd1b6e49660268094a4af119473e5255845a09aa427c6730e6b1cd442752538e0a1ab41e884aaa4a31bdc927c089034108e627586f0846f08dc11c86b6a49b17e437647378e6e2192925c149067d492610781d0a48f07dc1d046cd8d9a0fa4261524586260c8a921c6d706921bc2920c6d70e360d34378522b8e2e48aa91fc14909a548f61198036a477030c2bd523986aa0c8a91bc48109da48d62ac8125095948ce1a8812b064548c636a84f9245f1c6c916c3530de11fe643087f8901b21f4406522b8bea1bb2914c0e70609489e30086ec8fff1fd4181c87d0ffd0bf618182fd0189489627e87190dd9488e2e2870b0955488635e84db08f6126290fc01f00660f6a90ec7190de9486e38c871d0c1548663c688690f611ef643487bca42f0ffc789400180120014000845907fe12ec1f7813b242b1f5c909c8450ed5484605b80bd006d483e35d85b9241b1bfc412886110e508ce11882330d6d482e235843aa4131a1434782d708de0312903c1ed0ae9481638d86f4a4071b4c3795201875a0ebc18f86b6902f21a440b51ff815602e410f51fd8a0e1bd28fdc0bf043d47e603180e500f547de031841300f547d60738393061547ce3e891f190d21faa8f7c119047e00da8f6c2d70ccd135626a86a7099d47ae38087050b2515de6c6851d1b2515ce2bb80c10ae547a6245848d23cf092c1218036a3cb1514215862923c7148437f880d23c321f443651df85b60a42146c23505194776314842b0c39476e35c86e30b66476642e882390e2208a8ebc6ff0f5a214443a51d58d6a1a9c0f7833ca3a715142158526a3a303f408381ca90f721f443d51cf8d4e473638c834f2397142c37851c9820e066a8e3c6b10d4e17a42f182dd04d5471667e84dd1a35470e8e1836706de292a8e1ca5f06d630128e0c36f06e22d1a8dfca5f06da28928dec485090e00da323c6450c8e029a8ddcc7b09be317a8dccbc709be2eb2370c6b90dc1) (ReplayFast.packedGroup 6 0x4ae6a0393eb2542074c02d92b9000a500295cd40727d64a840e980b300b61bdc95c819f01d6500609c876b108a1d54a0052b983d201a4a0292b9280a0b240d181e903a6016c053874f281221a4a018783053607f470154058346074c02d9405280e5004a04d3eb254207a40e9805b0e9e1d4c43488590f061da409c80ed03fa367c9948dbca80f07a49eb5405834607a43828701011e0744a018297033a0c841ce54038192074c02d80930e8e21ac3a894018592029a9ffd39727d64a840f481f103a602b405f80b300b61bdc7088e3f01a2020c16493ff014e1d3c3a9886910b21d143c1876926c604e41c6838f01d600140768e53033e372c18281a326520a5c0498db4a7ff07c473c84591d154fae9f581f1064a10a471493971c7e06049bd80c1017e02e405986f704d63a5401a865308763a5c9fec6151d054fae21480bf01664fac9fb93fba52a385a9fbc42926424a849ce818126f6074c06080bf00b6020c16480a70ea621643ea93f71c46185471786690b8e4b1471053f9807600f46d093291b7d4fde214932125420304059805b0dee10ec71083a3075612fc1f783fd1c3d4fae06080b30dee4fac9f9c46108ca4fbe21b8e72a7d74fac3ea88590ea64e5c0f481d300b64fcc70080d127de39040428653014e4fd61688e42a7e74fac3ea88590ea607a40e9805b01060b249eb80a6a7e30e3c17c53eba7d64fbe9cb832503d2074c06080bf017202cc02d86f704d600c401a819f0876068c7058e3901a2020c16480a70e9e21a43c1837b03f54fae9cb8325254206049bd80bf0172016c9f5861504e2171c9628e36a7d70c949f592a0a7db0c9492ac0bf017249529f5c0bf0172016c13885c7258a39f49f1c6531cf54f3e1fe83f0a6bf171c13652a1a4ca07c46ef84291ba637849af8653818202fc2ee8668885307a40f8926503a6030405f805b0852194c6e88ddf01a20b349e692a1279e029c3a988590f224e4c6ea822304ce171c334935ea79702fc059926704be4b446ea52a1a4ca194c16681e91ba2034421486af0d46093c1a1805b0e020e7c6eb8275071e23d4950465383d201a49e586532573034497b8e028ca74f2c214818126f607a40f881d3018202fc02d92b904ea380c9dd8653108a4f7a95cc42903a60b343a0527f817e02cc933825f25a238023a0c05b0e8220743ca825f0026001c93f474180b61d043b692b8a7bb11a492b52b3a56609929e5c0bf015a4f2c18581e927ae10a40c0937b03e2074c060805b27ba194c42293e303d24f7c9f4ce130cfa38529f3c6f727cb0ddc5c353e383024dec05f80c103e202b49e5830b27ba02cc37b86150e264f8621b8e82a7bf1e243b581d30166016c37b813901d6067c0d181fca7bb4e4c71f93df1c814f2e0f493d7071a4f2c0f893931c7e39049ee93df8cfa4f6a9eed393018202fc33293db8e26390a9ecd3931c014f5e06893d581aa38329e5c42903024dec0f481f103a6030405f805b0ca621143b5878926c638447098713275238529b1c1d30166016c37b813903f603ac9e54429865610a2944c0a725120802214c1e924ca016c3808dd101a20b34214839f268e09d41c792a10702247a950d26503d237441c781f11bbe4f340e980bf014e1d3c43487b105f219ac9b14429a4ca4a846cd803b03e2377c9e682cd03d2374406881d300b602fc9e780a70ea221ac394874f10d21e0c39c874503024dec05680b30dee01bc1288429033e068c0fd809327a70e349e8c297060910a693280c101661bdc01980eb087600642148ddaa54349940f88ddf279a0b340f48dd101a2074c02d80bf279e029c3a788690f064ca49509368a79f020c03f8dd5275e366a9e6c4651bb14f2e0d1819ea78f118405353478656375a950c1a303d249940e98dd125424d1a329c2c70446020c3aa8793014e099c2e386530cd24f1a9e4c0d51be94f1e92b8e96a78b03c40ee808306c60cac0c5938927874adc3ba53c1a65e300a948c019014e4a4439453bf903a1e929dec67d0cc14eee71893b981164a529d5c22327720e2c1b187131bf64eac6fe53b98f821f1442c881d0f221d5c13380a70b8e11a492b93b785ae19a29d9d3b31bf94e4e1179392a76b1f541f753b386c6390a9d8c67d23e91f6e3e387daa75f021c1568290a75b11549828e2f27570b5c9d4c67d0cc94e9e43593a58ea2029a8f8c0a708ee47c43a753a385ae1a129d0c03d00b603440d28071273f1d74088539d81a203246ff932b1b414e6e07780ed1bce49946e9539986c638c29cbc08b26c94e560708304a727022c1558292a7234c240fd538f86c6062a9c5c05b01924e2a9c6c03b007a36649b48dc2a717024c038873d0e914e260788138a70f0d8c142538580ce4d329c1c08305094e069a5827726ff1e744315355a6aa029a9a5c6b92695067604487050dee0b5418280ad01c2067492880f903a14df61b682e907214dee9a1936b068e499435786a306791ede43887b6a6f3016c06881d703f604e49bbd2b70f0d4dd638286f70e02164c2b953498e0a1a8c38086ad26914dce3ea83f0a6e31e949b7c81d0e994db607082b506094dae9a183471bd94da604380e1056a4bba9b3c21d0b251cc639887f2a6cb08d416c8294a6c7499406081f10cca4d866ef935f8e26378a9aec2d504d54d6e37193578dfe2174438886e8f3b)) (q (ReplayFast.packedGroup 6 0x118c741525d80b60b34195820701a6486499980810852074c05f80b327ce4f7c389925d27664eae14b8290a433030405f86690cca171c335921904c94cce1668429018202fc05993f726661e3443487b10e2637f4332866b275637ac06982f8a757030405f86650852195e33e8dfa840f0cac166842903a6030402d8275040e37949fb8ded1bd60e4c9c993c911ea4eac6f4420784ea0cac16681d3018202fc02d8081040e380c9eb93d904460d8c1c587c10f86216442287910cae099c9f58e14840f09d419580bf27be0d8c9dd940507264d8c0c28a2b040e2e72a02d3931c65500e16080c1017e19a433285c70cd6098490cd21905f1500614a8e00a7ff21c442a86a0a7cf016c0e9927f0f2a20743b693888f470e341028375026610a435786a306560d0c9f393f70f261e8c98a536f81020b3405f80b300b60d8c0c28e3f052a0a449d78221052e36d412f80c90076024c9b78794a62b0ddc55a47a381020b340e980ad017e016c13a8e531d2a0c14185939326da19f414b8e3f1b6a3a5c745822306c6032422e931505091e4e040832b059a074c05680bf00b607b49c4876b108a1e4c3d1927f04ea380c9ec83052573088c95c53fb90b21da49c453f79bf207b46f253e7865604cc214855d03ea0ddc9efc20b171108161ba81330852030405f80b30dee1abc35186ad1bce37fc0f683431c520814322851d1c4610ec71084d7006a12fc14a8e1706c64eb61bd8b848c8b0dec9f3420586ea37fc0f68e29264202fc09986af0d460d0c2148de70102074c06080b300b61bdc3228e2f0cca19ac1028e17052a0a4401a82970876388c28e936305fe386406982c305ed4d8e37b877597360e045fd420586ea37fc0f68e29026610a46f386f70d461ab41b1820517f6157c26b8bf8840b02fc1ba8dff059203043228e2f0cca19ac0f68e29264208143ba8e1925df0e4c70e47758852379c04081d3015a02cc02d80d305ee0a5c14d92ef1b4119161ba8dff03da1c4c714437583a64f7c9d6936306ea03440fb80bf0166016c38082cd0c8a0a449fb80f127124de43b481a3034e21643ba87c1073e0e2c1b193691b454fde21480bf01660a4495681d3015a016c6f58dfb1bd20c24111867d1bea37f422e80a723c21d4c98782668c8b4eb40e993df26c604cc35786a306860dd421480c1017e1aac322937b1bd61dd417f86651bfa47842f6864317d919160e980d1059a07dc06080bf00b61bdc380808101e24e249bc876b0ed2211442c87750eaa1f041cf82ff014e0e2c3328363030a4e6c5eb864517b14eb69ef842906ea074c02d8de701e24e249d693790ed236840d181a510b236fc3e0931d055e385c16493f386c60e2a9efc4290656379c9ef81a51b7e0c8470e53df8852379c06881d3017e02cc9ce836327f54eb62148de701020dd406881d3017e02cc0d381fb273a1e241b188451c2e1d2c14882970076024a9cec0f101024a840c55323a54601d2950c77310d61e140fe437586f60e34068842903a6016c1ba87751bce02049c487650ed621a442287450e721d5495080a701a202b4059805b273a01bc01c803b1b424da404a8e19055e4c8a9cec4291bce02041c680d1015a02fc1718e1926d20c146d08297260b00ec9ef52a1818202fc35586a3260a38bc334838f1c324eb42f447758852074c06080ad017e02cc37b93630eea37ac9bd9393061637ec33e8dfd086e4c9a3bac1d326c6034402d808127121dac42287550f264a843ba536381a209d41608740a543016c0e993890ed621143b288690e8a4a849b1939ca7d7171c334539d81a202b405f805b060a0c2c14b93eb273a0b3c9cd867d272639029f5c081017e02cc1108007052a368c9efc1a701254e7604081d30f26030405f82670b8e19a432b939ba726390a9b1c05b03a64e243b588450f46020405680bf04460b1c18292b9852e4e1a950c0d103a602fc02d92a101024e243b2876b10d2211439c87550f264ae413a936d0eeb074c06080bf2776088c16380a704ce4afc2e386691cad0dd61c681f708521c140e683752542020438281f70852073402d81d325424e243b288690e721dac4228793257209d43b488590eea03c40d180bf03164d8c9dd827f27314d8e05f936ca57303440e980c1017e016c3a0806f05820b1c16780072776098c9d785c70cd2390a950c0d10852074c05f92a10e820b041638deb275e37a2950c429017e09d49b68dea86eb10a40d180d10266074c06080b300b61bdc6f3808101e24e243b58769108a21643aa8775031606341ba84371c450dd604081d30d5e1a8c1a1932f06ea10b4053442983a6030405f80b30dee07c40f4842925424fac95c939d1c5237fc9fc93f71c2e4cb414a8297006200d40cf843b0346388c0429363071e38649ef93af108a36843a58092a6c74fe49ce81fb26f21e249cd88451b7e1d2c99480931b414ae695081e903e2499406080b30dee4e5c9ff92bd27e64ae295ec7050d461c0435680831c6e12fc26b858f13514ae69ff939727d64a840f481f124ca074c02d92b91c020344a0080a70ea64d8c42c8005257950069cb87050d461c04356858f09ae38dc25f8383184d4d8e95081e9272e380406893eb03a602b405f80b300b61bdc3a7875310d221643a287830ed204e49b180eb071a0e3c0cf8e3103460c14a0482970125) (q (ReplayFast.packedGroup 6 0xd8c7035257885208149cb92ad03a6016c70a93b303da3a5c92b80a70eaa21143e18e07a7da0e2a3e0c205272e0b0c0c48429255a074c06080b300b61bdc3e08dfd1c2a4ecc0f581ed1bc63a5c0789257014e1d443a9886b10b21dcc3ea81910a3a3a1c21d8e7d07460eac25f83ef07fa39c23e0c05b085208140c4939705864ab40e987c12642185493680a70ea621643ea8ab5a4da0304059805b0dee1c4c3288ab503da382c21d8e0907460eac1f883fd1c0d2ad606080b300b61bdc741843b1cf20e8c1d58ab4a4db4974234926c8f834ab49b587c126433804982c1ed255f1c4c71f47c183a60d8c38987c10f3e21ac3a880a724ba49b623381ed1cf11f0614482e915951cc625f930283130e3c3988205018202fc332870103ee0e7c0c482c324da08b4102939708524ecc6fe81d3017e02e402d826b1cce0c94198838b1bc64fec3e0526d840a49542148205272e4ab40e9805b0c9a029c3aa88450f861d3c43487830dee0c941c5864326d632340c281fa83131c040fb8205018202fc3988665073e4e5c21486f724da0e3c6478c0519520a0c7218de90e2606240c283811c7e07cc9bc8dd4a4db08149cb80c1017e1cc433282c30e0207dc1cf842903a6016c1c792ad05ee3014654865527651cc638087030e621a2a716d2af1cfa117c743474d8e9e029a398c2050ca6398c1a39254865b0e3c1b18b22841b4e5c72042058852074c06080bf0166016c3828701041a08140f5832d0cca19ac93687311bce37fc7149321010203443a6839f1c320e3c17b82970522385c2c7836317f91d363988e2d06591cc605f832d040a07ac10680b300b61cc470880d10e9a4c14729838f28060884111936e8e9b1cc4196820d04ea394c3a68e94a6df0a5471f4731a4da030405f832d0cd2171c10281eb0852074c059805b0dee4dbc3988de501a249849b98295006a088421d878d010a37ca9b9d2ad1bd2088c3c6526188ca37c2398d36f24da030405f832d0cd2171c10281eb03a6016c040873124c24f543c684651c11498605f80b30442088ca00473181a202049b7926d018202fc19686650cd6074c02d930526e61cc4053838f24c20be29b9c0bf01661194724838f2806088411182951c6d4dbe06080bf065a199431f820503d609d49b9930501a21cc422d8e4e8e6310a419693c9010249b40e9805b0e624dba9e4cdeb27531d346fd5373a7d2380a9b7c0c1017e0cb4332866b260a39247279333880211da982c0c1017e19a435586a30e9a17a293fc363186149b6166832d05863864716c74d1c590cb6196837585a20b34717432d86ea08140f5820d017e02cc1968e2f1c2a3a5c93692951c8549b62148dfd0102074c02d9257014e1d44435879f0ee6030405680b30dee0d8c1118285052e496c0c7851d086e3a1a196c375041a10a43898e291bf20cb471f836324da119c73c526d865a38fc11184291bf202040e980c10166016c37b80a70ea21d4c43588590f3e1f5414586151d0610ec73c83a30756172c55ad3cf1cdd0cb605f80b325290c9e196832710a50dd610281eb27ad081610280bf01660dd494a8dd48f1b49b41304375840a08346ef93cd1ba60dd42148dcf0102074c06080bf00b60b1c3c68de30cd2171c55a82610f2a20743ab80a7243303546ee4ab584ea375c3a68de08f1b081410687131bbd083610284290d5e1a8c0f983431b9e374c10682751bae37849c98dd506c61d346f1878d04b219445c7478d840a07cc6e9820d04ea375c6f0874d0852373c9c98dd506c61e343d1c6ab0d4617b4626478d83e608146e9820d04ea375c6f0874d1bc610a46e793931baa020416681ed1ba203440e980c10166016c37b86150caa376c053843b0ea637746ec83a310b210049b9474d818202fc9d4420d840a07cc6e981ed1ba21abc3518343041a4cbc32283750852373c04082cd01a2074c060805b0e9a1e5440e8757014e10b497d8dda8e9b0b34323c37b04bd083610281f31ba60dd416680c1017e016c10682610b8e19a46f185cb1bb10dd605f80b30442088c14a8dd4841b016c10281f30852373c6e981ed1ba203441068081059a1abc351834303a6030405f87010f2a1e3440e88690eae1ec41ba9347073e0be499a866b0c8e19946f1437583e608140f68dd101a210a46e780811ba60b340e9805b0f2a20743ab80a70f2221643d0874d018202fc35586a306ea37541118363051619546f187938cd2199433e85e886eb10a40f98dcf010207b46e880d1017e02cc14893af052e4c146cd420d81020b340e980c1017e02cc37b93cb0f2a1e4440e88590eae1f04053838b06c6375414a80350876376c103c4571bb908160e980bf00b61abc351813306ea08143d182cd06560d0c1039333156a4dbc064820d03da1e4c93f8d9f0f224ebc42c8e010f824fca106c32b026610a40fa921901e20cac16680c1017e02cc02d93df06c60834132825f0b8e0884334829527b508360e986f70f2a20743b6813f0abe4d8c1068bd0a6df074c19582cd040e1d0292ec4671c11486621481f51cbe394c1c9936326de2dfa55ac375040a1e8c19581330d5e1a8c1a1820726660b3402d82e101a6486492e8793156a3a5a3c9c32b040e4ccc38081ed073e1e4a55ac081059a4f2471f836315694f260e980c1017e02cc37b8295052200d414b843b05e6) (ReplayFast.packedGroup 6 0x4ff606980c91b4d146e14c88528a2b503416e82d7057a030c05a85150a3614740f0940301021bdc9fe84372825506e111941784ea1e32a09c05b1ae239fc7258e2301aa116c1118275014e1e343a787510ea6171c434886b10b2197c3d8879f0f2219ac17a828b04be18ac14c859f064d503637b820527fa0b24a09851d03c2500c040805b26de39fc07880d508b6029c3a787510ea621a443588590fd61dcc3cf87d50316505c73f845b016e02f40588e7308024d7ca068284a83336bc15d832d85360cb2a09d4030dee4ff416482050a3a0784040805b1cfe035422d80a70e9e21a43f59413282f19943358e73282b116c06a9332a827020428e8e7f01aa078402d845b014e1d4c42c87d50ea221ac3cf87730e9e21a439c8065016e02c4739840126be0a14a06818b28230014038535f80b6088400b822307e24d7c711540d83460a5c04d80911b5d49660d180b1016e06940d38dc724b236baa01d4032819503e01480c4a81b0d8c2148e3ea817022c16d8295006a1bdc236843aa8070d8c9fec51d0dee08149ebce390853022c16d9294840b02342368436831310a40c480d5040a37d29c7c4b5027508160c480d5040a39d290cce97097e378a6d5ce8f0e263a2a329d3cb1d0d0816356865303da1a8c0f584d7031203541029397243238ec6d586f71d160d8c990c4bf184936ae3298189018207b406a80b30dee3a2c28e93208ca74f5c0c4c4290ca637c43298429040a4e5c95681d300b636ac0c481eb03da4e3c9b080a70ea221ac3b993ef9bb238dc07893ed86c606429f3c00900e14f8e38993fca7c3385492d8363052e4f4e0c8801305091d663ac80a6a7971c4c741539d8a8e0d8c30a851d0a3e0a241458d750e1e0dc49f3536f9bbe14746ed52a18e2639e26d5c0c10ca606240f680b30dee39e428e93ee831336ac0c481f30ca610a41029397255a074c70492a126dd4e3e16493971c6d4dbe6ec8e3701e24e3a0c4c6530312068c70481a726d236b29b0ce7908b639d26d5c6531b564c1673c87131cf936ae32993e30409194e9b78653031210a41029397255a074c05c805b279a029c3a8886b0ee64f2c9ce81eb03da4abc6d59305031603bc07893e11b714c16102939708524ecc1b19304a55f4ab4957819101e24d82957d3b306c64aba6d5c1a3085208149cb92ad26de074c02d8653279a029c9e5939d03da07ac3a8886b0ee606240c28dab27a64da49f687131b6d4f4e04781a927da1c4c6e64dab83a608142149397255a4dbc32993cd00b6029c9e5939d03da500c6d593d2a80708143298429272e4ab49b781d300b64f3405393cb273a00eca018403080205947445403885208149cb92ad26de074c02d8653279a497aa00d2af1c854f8635786a3269a0c8419e53cba6de194c1028429018202fc05c80b30dee4f8421d93cb075637ba9cec429040a4e5c956936f03a6016c32993cd014e1d4c42c87690e9e21a43c194032802390c9ce8e00a803500c2148205272e4ab49b781d300b6194c9e680a70ea221ac3cf877306c6062c00a801301e20a1414b9401080610047448ddd02aa03bc6e454099c0206946e05403a8060622a03c40100e1501602d813aa7a7030405680b30dee10dc04b8daf0a3a36d26d5c205272e194c9e6936f031210a495681d3015a02fc05c8055009a368c9e98daaa807068c1028429017e02e435786a3045a4da41358dbb0642051419e539da73a4abaa00c429040a4e5c956936f03a6016c32993cd014e1d5442287c30ea621643ea8189015a02fc05c83f127f7171c9fbc271060a0c941c6838aa7a7016c0538755108a1f0c3a988590faa1d44435879f07fa0e941f885c704da09c41108325050a4f4c1c553f5804209b29f6cddf1b9636d407881a903154f9e11582290c6e214a9f0c205272e10a49efd37b264e37f29edc61508614f661b093d586b6214a9cec429040a4e5c6f481d300b607cc6ea9389273a4f3e1b981faa79b0b249fa53cb8ea621643ea83a3006a016c1fe935f07e14f266f7803f07fa01c29b9c32504d54dbe329846708b23a3a329c0c101661bdc329845f08b24c8621b8e7e8ca7030405f86690b8e08143298429272e4ab40e980b300b61bdc7208e8d05921004053875310b21f5421b83f1074e3a1296ec6f70fde1fcc42c87c70faa1d641f880a707460e9c164843b1c7149b69568de91bea0b248f84e078e7a1fba0c4c189018202cc37b8e071c92117c21b8e4aa4af0dc44294e5585920d8c00a8017032210bc1454e07885208149cb92ad031238c416481d300b6029c72a875310b21da421481891bd608140e9805b0ca6395c3898e5303e6375c07893ed02711f063898e52831310a41029397255a074c06080bf0166016c37b87c10cd2194c2e382c3031207ac0f68e07014e1d4c42c87d524ae3a546f092c5097e3a141fa83a30875495e2148205272e4ab416181d300b6029c3a8886b0ee603046f88e791c6e37641b180f103221474709d2fb1ce5381e06080b30dee381c73c846127dd381e06080b30dee119422f93e083131f0410286530312384a55ac05b25b91f063e08205272e0b0c0c48429255a074c02d870124ae49b40538e070ea63794700839f10b20d8c60187d50c2a2ad2703c1ed031208149cb82c30f82495c21492ad03a6016c0538755108a1f0c38993f71c7e)))) (q (q (ReplayFast.packedGroup 6 0x77c02d80a70ea621643c887d50ea221ac3cf877306c6062435586a30bda172471192f304461e3413392e5127a2504142827506f6313c14b8e4b1cb630041c982fd1cfe382ca099259002a062a2e4c63f0d461aac2f683630592077c040851f0a2e18541458c4d051218dc0098223045608a42e4818b1ad2495a2e6c1830e021c0c3c985cd26663a1c23793f585ba199433485dd0d1d4cce17a82c90102077c02d80a70ea621643ea875110d61e7c3b9818303121bdc72a93f501860b742be84b528660fba2e6c79305ea0b2404081df00b6029c3a988590f221d44435879f06c6060c2ae93331c46392c111827505160a14967862b0b3e18642e68837906e21c4a20c87f0e294cce17a82c90102077c02d80a70ea621643ea875110d61e7c3b9874f10d21ec41b1827f0306062437b8e55288250f4a1f857d0af20b7c25a83ef07ea100c2e3865f0cd638947278e8904ea160c9f88e0c8f270bd4164808103be016c053874f10d21fac0c1879305aa4fd4743846f0cca19ac9998e7ea7eb019c17a82c90102077c02d80a70ea621643ea875110d61e7c3b983630306062437b8e55287e1004a0683ef0b8e10ac22084b527ea251c144857d052e02c423780991b6d1e4e0c186ab0d46510c743846f0f25510e17a82c90102077c02d80a70ea621643ea875110d61e7c3b9836303063954a20943f05ae3a3aa20c18900b61bdc20083ef085612d4145857d044611bc717543f8312016c37b943d0afa12d41fa85c70cd23a3aa1ec46f1d1d0bd60c186f705ea4ebe046936588d610da17ac183275e38b49b282d103be020402d80a70e9e1d4c43488590fd61f5417a93971c7238dca1dd3971c761004a06864908ed0bd69b28183286a4e4ca1d81df01023884168805b014e022c3a788690f62392413a942105a20bd43378e74a8770b4404081df00b6029c3a988590f221d3c43487392872388c9798e4b04ea0984003806ea873020402d80a70ea621643ea81890dee0e9ca1b93b9018615f425a83ef08023892a1bc3a70116016c053875310b21f540c486f70b9650341fa84b50afa030c14a8e4f0442505aa1ac2d10102077c02d80a70ea621643ea8e391c2e38dc2e5940d1c754d960c193af1d0e38b4721808b26ca38bc1ba81df0102016c053874f0ea621a442c87390faa4e6c72b82751cfa50c61d394312867100474754318116062402d86f707de01cc25a803b0afa36dc96ac0c325a94ebe23793af272e0b7433485dd1c814ebe9ce9423285a4ebaa17c2750e830cac3a0542da84e39cca15c4571ce9509e22f84591cfd508e16182cd1c314ebe9ce846f03be020402d80a70ea621643ea8791275e500e71b93d505b64faa9eac05b1c4238dc724808b05b60a5413a822104c14ebe37b818908de15f425a805b27ae0e9c1fa83ef0b8e100433482db1c754e762378ab58d561a8c3c9c2d70f250816078832b2605060e102940303062ad4737d39d0102077c1b18e9705964f5473c846700b6029c3a7875310d2216439c87d5275e508c7298e6f1d16509638087030cde1a2c3288c529cdf016c053875310b21f543a8886b0f3e0fc400b83a51d2a0a14737822d0b82015c14b824ca8474f5474b8e7908ce0b2c02d80a70e9e21a439c875310b21f549d780670ea221ac3cf82d51d16508ca0985c704da0884328828aa847023437b9424a75f3a5c73c846700b638a42e593e707e12ad610294031d2e060c73c8467011a020471f93651c520b3c2e593af03be2ad29d7d4031c7e034ca1182d31ca52ad604693651c524f5473c93af156a09d472953d59cf2100474553af811a0b4c94a4183a806060c9cec0d51d1519b67148e970d561a8c73c82658bda089e2e58c4c844b0b4c9d74183a8063a0c10294031d2e118c040805b03be0b44053875110d61dcc3cf8183272e38fc30a8363273a0a2c009818a83070814a018e9708c602040ef805b05a2029c3a8886b0f3e38a40c18e3f0c2a0d8c111828a8307500c71482051d2e118c04081df00b60b4405385170a3e35d40c18e5304ea509c3368e7908c602040ef82d1014e1d4c42c87910faa1aac35183a70b9617b43c683f504ca4b9411282270da24f52a13c08b05a2498ca10c297045e0a4a0c1c08b0ea221ac394874f10d21d14a01808100b60b4c9d78291052a36d414b82210076024c21381830031500e102940328420784040942b0e264f74164805b014e1d4c42c87d51cfa509c747542b81aa50a63898e8ea81f503c21d542780b6100404686f70abe0fbca12c3a308715086a01808d0dee50840618436a847034c06480d51c76393c9d78db0a8430814a018713011a1bdc7218295006a10e2a0fc1590675500e102851d25d31c4c743432782b2396a102c6f7040a0c9a28ac46d25f50c9e28a8e830a2e147c6ba94030102016c74580d508ae4ba406182bd05ae0b7416d8e531c5238fc13a822303be1e3405385c70ea21d4c32f886b10b219ac3cf879124c60a2c933829d0532185c19352e98a2a3a2c97493b91c7e077c28a941d1d05503622b805b074e5032a0ec6690b8e115c06a808100b60b2405387510ea621ac42c87730f3e1f5472a8e792827016ca06c40107e14ba628a8e831d16145405880b708ae0354a01808100b6077c94a8e3f0592029c3a8886b0f3e10ac21e8441051239bc6da829725d1) (q (ReplayFast.packedGroup 6 0x62437b86ab0d4617b49828e8f0b9626ec69c8c3506c61c4c3218e3f283e34ea734c2d71279173621885cd06ea4c1435586a30bda4ae40ef808100b6029c3a988590f22030c05b81830dee3a3c2e58c3506c60e043898e3f25a2099a2e6c0c303be10c40c180810312016c2368e7f1d16389473a83a7059a029c3a8875310d621643b987d50b9a4b141f883f51bba100c25a938d1d1117362e385cd0cc136fe43587de886310c422a845908ba2ad473e4431886239a455a83751b7d39c604582d3018936fe37b81890afa12d455a808103be016c053875310b21f54713875110d61f7c3cf87731cfa36fc97c8e729b7f060c0408dbf08824f6c6d682251c6d389e02d84011c4d39a60ef84310306020402d846f08d60dd4053875110d61f7c7348e211c4638bc1d38e989cd302040ef805b014e1d44435879f08d639c42008e689ce311bc2358e709cd339a47394e718102077c02d80a70ea221ac3b9874f10d21ce40c1944f27364e4ca1a44319ce210c455a9304a89f0d8ca08d4110321507e169941ea88f016c053874f10d21ce403980070f19507e045829106020312738c43100b639c4982538d82b6514295cce29255f1c4c7174e7183be1154040846d1ce6388416680a70ea221ac3cf8e69859a02c405b8081087a11047348dad044a014471b92b9013136fe0ef80811caa4e4c71b44319b7e2ad41ba840108b2060c04081810312016c37b86af0d46077c05387510ea621ac42c87730faa389c25a843101ce39c4046843b005200cc06282d3255e507c0a64e718ea621643ea875110d61f7c22c818301024e34a098e7125e6172c74cd3db28ad3a4e70b82251b4139c60c184010dee3a5c743939b096e0d8c749843d1d3230342078e70a71b0e9c3294431956a1d4c42c87d50ea221ac3ef874f10d21fac39c86f7252a4be42008459030602043c9941325e610c43208476a52b1c04382858f03061bdc93f939a9c4f0fbc1f983a3074e51149798e869b7f100422c82e10102016c0ef8e2706ea029c3a787510ea621a443588590e721dcc3ea9447096a4a549c6814f00e2002401e94131b9a172c6df538d817a060c0c0818900b61c1435786a3289e053419d815300e2072c9c652958102077c02d80a70ea221ac3b980c3016e060c0c09295255d511e3a988590faa1d3c4348739080211649ebc05b288d389e0ef84590102016ca2993d728b6029c1668e29097e12dc6e9815b1c4d516e23680c308021164a2cc74f0ea21d4c434886b10b21fac3b987d5289a504c2e386610cd611da9ebc46d03be100422c808100b64f5c02d87510ea621ac42c87730faa51341f7545388da077c22c808100b6514c9ebc0a705920b349eb94579c2e0894a2ac4411b41514e23680c3017a100422c81830312016c03486f70d5e1a8c3a8875310d621643b987d5289a0fbca0984b50b8e198433e8de1289e51440a6841f06760d2c606837718b9378674a84bf1bc1514605e86af0d46513c0a681610675513e0ef80c3016e020401880eb01ee0a540c8818d06c65022a26c1df0306020400a83a703220d8c9eb544b814e4ad409d5449814e1d3c3a9886910b21ce43ea944780e200241f7543385ba116433286690cd6171ca19543988ce1bdc0c4857d096a016ca1c83a3074e511497985c907e5511637b9443811a10eaa1cc4670dee06242be84b500b60fd42e58e24a8670fcc8f9d1f308ed509e3358649189d50963a988590faa1d3c43487eb080250342e58e1927f719bc23b4c4fa5ca313a955d2ab0102016ca1c8e4b1c4609d43379262a5570b141678e188533016c0348e311c2e09d42e592aa83070a6406a81831ce94f9e30a8b8e83070a6406480d51b62021c0698e4f26be0d8c06381890dee060c736843727cd39b603382d50189060e0c1846b1cd94f9e55a82659cfe3a3c30a8264a6bf36c41128e3aa667390c1128db69cdb0a6406a80c901a60344051818300b61c1437b86ad287a39fc7278e0d1b620e9c1128e3b06c61854114886b0fa639b41f883ef182a192425a8e8d18a615cc300858318aa3a2425d84dd1bba30840a784ac9cdb01b456542298ee61e7c11442658d561a8c1328e248533060c37b93af0531109620183fd1cd90a6614c94271ce6109414c5259871e300a6b4c07505eb4c24100429985ea0b240ef808100b6029c3a8886b0ee61e7c14c8d69045239ca6b4c29903060ea473e91e31ad239ca8f1c2dd0cd2177473d4d6985ea0b2404081df00b6029c3a8886b0f3e0d8c710822308560a2a6b2c05b0b8e1e3413a8e48840b077c0408204927b19942e6c67d1d190ea62378e7c85330bd4164808103be016c053875310b21f543a8886b0f3e1dcc1b181830aba062437b85cd045235c414c857d096a17241d483ee8b93100473f43a98f3e1dcc0408015002e0ea40c5828b050a151c1b8860f23c50a6617a82c90102077c02d80a70ea221ac3b9879f0b9a08a46b885c900ce18fc3a988590faa0d8c0c1855d018639fc200935f05160a1414b893d1c96509414c83f10752479249ec4010162030c033808103be016c0538755108a1f0c3a988590faa1d3c43487390f264feca09479380b64f9a114c3630592077c040851f0a2e18541458947051218dc009822b04520a5c387818b03460dc404888531aca013c04e45c98b9a18fc17a82c90102) (ReplayFast.packedGroup 6 0xa760ef82991a7218fc21881830102016c37b87010e060b0c053874f0ea221a443587390ee61e7c713868f1c260d8c61b8e690322101c00980f501e60a1414e8d65186a167c36385cf105a20bc43e8871104221542da86a1186617046b64e138862020402d82991a720b0c053875310b21e4470994029c4f020402d82991a720b0c053875110d61dcc70984310306197c71383630322004c6b2cd651c41389e14c8d391c26197c2e3808100b6029c3a988590f2210c49ea4e138862060c040805b016e030c0ef8e21059a09d4053874f0ea621a442c87b10f22384c2e386610cd6498c17c82970c8a0a4419292671c6d384e710805b259e4f5269cc4311c911f063218d388533077c7098299272e4f34040805b014e1d44435879f0ee61d3c43487eb0e72060c21887010e061a2c95c840125a24fec72142998862384c14c81830102016c1ba87c103be029a3e0c6a30d5617b438087030d1610040c486f70e9e1d4c43488590e721f5471384b50afa1f047378e898cde3a22737c05b1cde38ba3e0c7c11cad384e21882992556077c70952ab8e021c0c9fa4e138802020402d8e130592029c3a7875110d221ac39c877306c639a2737c27500e939a60c1808100b65042709c4312846384c14c84010102016c0538e6f28160b6c9f58e689cdf020402d80a70ea621643c8875110d61dcc3a788690f621ce40c18e1704ea511c03985c7000a001c32f819104be19ac1b982f89c2710c4718940b05b639ba14cc1df030610c414c93971c261c04381868b25724f34200808100b6029c3a787510ea621a443588590e721dcc3cf87d525564b461b181830102016c37b819118720014009807305d60a1295cc6f72732395c61b92af8c8630e2955c7010e061a2c37b8e311c8619bc69f87130ca238fca06846b1c71384e0ef8e12a52b394c25f8dd69c2711b406184010102016c94a82c91c254a562368299272e030c20084310102016c71882c31c250a660ef82989d131bdc69f86511a750a662188e8906ea0a6413f808100b6029c35186ab0bda1c04381868b0802060c94a92af255638a4717846b06c650949798c4ea55f1a8c35585ed0dee38649cc8e570b9630d294ac27f08620dd494a92af2557020402d80a70ea221ac3b9874f10d21ce40c1818104ea511c03985cb000a4ecc0c852958e26395a14cc431018602dc0c084011d120a641488295052e00d4040805b014e1d3c3a9886910b21ce43ea93bb252a11c49558e2f1d0e09d4a1852958dee10e214cc6a30d5617b438087030d160a647214e8983be3a228f1c36315893a2623680c31cdf1004218808100b6508c709d459014d10c621887df1cea1f7c6b9c45508be24f697d8e7e8fbf115422c84571c2510c60ef84311d1239d2218ce8908620b549cb81830102016c6b9893d279a029c3a8875310d621643ef87d523c64f6c73792fb257217241d3938d287d478e21882d51d1235cc49e94289ae73a2421893970102016c6b98e99279a029c3a8886b0fbe3a2474c8431272e060c04092d11cde11aca1e938d1cfd3a662378e8a9ae73a2421893970306016c6b98e89285135ce04086f708da39fc6b98e991c753a260ef8e8908624a548f1939703061bdc73e92fb1c6e0d8c61b92dd8c2a39ca94ace8908624e5c040805b08024a5496e93cd014e4f6e3a988590faa1d4443587df0ee610c49cb81830102062402d86f71cde15f425a92fb07de4ae400a93ec9cdf060c0408e971c7e39bc9c68e82a5bb10c416a939725ba4e6e200818900b61bdc2be84b528654b760c186f71c7e50741b1939b1d054a5696e8e8908620b549cb8067030606040c486f7252a039c062892f0e264eca94ac55d0e264a5296ec43105aa3a2433485c70cca19ac9cb8067030602040c4805b0dee4b7407380c5011a24bc7348383014d4b762ae84010306020402d87050e02163c96e539b925e10da96ec6f708ee26dc96e538d874e4f6a982c6f71861495e25f813a9a1b1ab435184d70e021c142c786f71baa12fc6864e8988624e5c744925703061bdc73e87131c6e0d8c61b86151cf211ac739525783be10c49cb8e89279a020402d80a70eaa21143e1875310b21f543a8886b0f3e1dcc92b80b105aa019c0c192d106c6064400a801328260a142e3829727ed4b469cb8e3f08d64ae63a988590faa1d3c43487eb272e4e6ca1d8e38a4af3a24040805b014e1d4443587730e9e21a439c84010306513c389939a9d1310c49cb81830102016c37b846f08da077c7448d6f1c6e39e47398e9986c60b2461b80a70c22185c388875110d61dcc3cf818f0322153400980f501e6495c1424e898102016c74480a7059210c49cb8e991c654ace382870103ee163c9594e89880211b474484309d3311b423780b108620b549cb808100b64ae474c80a7258a0e4c185867d05923902962c2c91c014ae60c1808100b61c1438081f70b1e3a6405392b38dee0e0c6184e9988621004744c2d528b139a63a988590faa1d444358773289a504a2e6d2b3014d10c62188455156a1bdc22a92f91c5910c62e684311cd2077c040805b156a0dd4053875310b21f5474794391ce939a60c186f70d561a8c05b80c308de11aca1e8e751c4a39fc2f685cb1a7230d430a83770c8650d46458d3b13770bfc14845cd8862173473492b90862173473484310306))) (q (ReplayFast.packedGroup 6 0x674079818900b61bdc06a8437075220bc4959397279a39a493281a1006203ac71b8dd90106029c9ae8753064a1caa495c0f3086e0ea4417819d06ea497a1d4c0c3016e03cc9bd83a908d64b74495525f81aa115406180b70312016c37b8e6924ca068401880eb052a38dc7108dd90106478e19592b09d131154079937b00b624f404180a70ea621643b48e6f0c2a388c6ef8dda9cdf016c6f18ddf1c5d24f622a80c3016e016c49e8e171baa021419580a7256a4c32734c0f31be110de06180bd016e0674079937b03121bdc21b9265034200c407c8295279a146c13685c71a7211ac6f08e138802035422a80c3016e016c0c1893d1b8e020c01e925e9a73067469c84368a37030c05b86f703120684018829501d64994079937b1a7211ac28d8de183c6378c6ed872f8c2a375228dd3cd01aa1154079937b00b61cbc42a8083014e1d4c42c87690a36016c2e58de31bbf0cac09c472f81aa115406180b700b6060c7438e23127a1cbc6ed4d39816e1bdc0c481a1006610e42384c259c2a4a746db472f8106088c195872e90ab390c2e58e16886f03cc6fe937b27264c9c2358300885f03cc1c1cdfd06031c4c6fc419d85ae03cc0c487050dee0e0c42a838301e610dc2178c2505ae1994079818900ce39b417e8df101ce0c040ce4c2587062ad2217c2d70cca35cc22c8401156a4e6c21744378112021c0468d9d088237ca217c0f3105e4e5c033866b1ae6062402d8e6d05fa039c180819d24d90e0e2178d7301e6062437b86a30d5a02dc22a846d08de20bc6ef84371bea3a6473f9265034202146ee84d701d612fc61283831a71377e079846f105e115405e80b71ae60b5c0c4805b0dee24ac6f88083059249940d080a71bb203ac3a988590ed204e4709832b1c4110de079846f105e11b422a80b7085e35cc16b81890dee1a8c3568437127a37cc7418083059249940d08ddb09ae03ac25f8c251a730e0498144379a724e5c079846f105e115405e80b71ae60b5c0c4805b0dee10dc93281a1006203ac13685c7281a060c3eb82c9108a38fc6ea876b24ad10de69c939701e611bc41784551ae60b5c6f482c9086d34e6079846f105e11b422a80b71ae60b5c0c486f71bbe388c49e8df31d060b340418d389bbf03cc237882f08aa02dc16b81890dee377c93281a100620a546f08e2785920b3470b4de1874e02142008d7305ae016c0c180a70b8e1d4c33088590cfa1f546f083ee9bbf03cc237882f08aa35cc16b8de7059a10de0c185c70cae1982217cd7305ae03cc0c487050dee10bc21b88559bea1f7e04492870342009407c8ddf018910de6b9842f01e6062438286f7086e1f7c6f88089250e068473680f91bbd1f7e6b9842f156910de16b8d73085e199433587df0592020c079805b0dee116455a939b105e029c42a874f10d21faca0a8df91d06022421b4d7381e6062406880c901aa38346d8929d1be910be079846f105e11b422a80bd016e1f7c164808300b6029c3a988590ed210bc6b98e1381e6062402d86f71be249940d08dd9006203ac09c832526b935ce079818900b61bdc42a8df31d0649940d08ddb01d6495a217c7df01060b24079846f105e115402d80a70ea221ac394846d016e359404180f326f6062402d86f71be2388473981a1044610bc07580f9003200f46e24d6581e611bc417846d08aa02dc0c486f710aa37cc7418e231a7349940d08ddb01d61cc619587308fbf0b5c07981890e0a1bdc69c8d65272e38ec6f487df01124a1c0d080f91ae639b46efc0e101ce07426b9c0f31bd249946ea86f7011206240d080f91b8200f49bd805b08da11bc49e8e3f125610bc20084bf00e235be1f78d6da5261ce26b2cab505ae02dc2368855127934e606480d526bd24ae07981890dee37c44958e36927b03cc0c486f71be638e4495d2c303412156079842b26f520be0f181e71bbe49946fc418380b60214399940c81e7060c07980d30192035441786f71c9e3a3c9af83630e2630dc74586151cfe11ac49e482f81e6035406480d3018e060c0c486f71c9e36c49af82d706c6021c49580c508de2b1407981830e0a1bdc380806d181a4c14284858881eb0e3c5fd40f381e639d407a80f31ae516d6322936288630e3c9b1429da57e395a07ac0f5053a03cc218818306c616d23e0c4b50af916d637b8c370e021c0c34592af1d1d03d607a939701e638ea14ec0f303be020402d829d01ea0b0c053875110d61e7c3b985b501e610c40c180810dee0d8c4978191031e004c07781a3050a0a5c14d8dc91b624aac02980b1012916d69cb8e3a81eb03d40798e748a374c1c71740f581e603d421881830d461aac2f686f70e021c0c712868b1d1e172c3e08d3a81eb146c14e80f303061bdc07a8e248a370a740798e251c760b3404582db052a0a440ef8221052e146a14ec4311c9e03ce3ef80f285330d8c1958b8681eb09d48f140f381ea0a749cb84310e021c0c079868b0532060c37b8e7d1c6e19bc1b18c38853b03d40c1829901e610c438087030d160a7228dc08100b6029c3a988590f22060c13a82f304be0c94322429d8d561a8c73e85ed1d1103d621882991c9103ce14c84310306020402d86f71a720a749cb92ab058611bc23681df1ade39cc73c8e37014e0d8c3a88c3710d6184430b87110ee61e7c0c8801301ea03cc21f851b0509) (q (ReplayFast.packedGroup 6 0xff4a238727001e0982180c46b085d0be6079818900b611b4a05944500660eac9288def1bd637c46f392ad007e0ff4069827500e61ce4434874f014e11646fa42f3860239cc17c82f3060203cc9bd93971cfa185471b42f3860239a493282f303c63762179c19d05f20c041ba8e69127a49941798d731c910bce17c8375033a0c0473492650d5e1a8c1a1843705e6191623185c988ae3a3a179d32d052e021437b8089031206840759287034624f4932805b014e1d3c3a9886910b21d143b485c905e64fe404982af1b410bce042805b052e03cc9bd827505e610ac32245c980b6375c6ef8e18886f39bc73e430185f20674079937b06024e5c69c9265127a0ea46f08d390dee02240c481a101f24f34716805b086e1cac71c8dc7010600f4053874f10d21ce42e480708e571bdc0448189034203ac93293cd01e64dec02d80850b9a029c3a988590ed21cac9c7857c8e574f3402d8085014e1d3c43487830e7203cc9bd86f7011206240d080f9250e068c3958d65088218546128647871e07ea21bcd390dee02240c481a101d6499471680f326f6016c21b8085014e1d4c42c87690b9a191c30a92190275191e02d92571c7d17363978de2886f016c71c8ddb1d06020c25f944a8753392c71886151cad0c0617c819d01e60dd41809265075220bc572851b0e550ea60ce82f906ea0c0437b80890312068407580310d46499449e86ad07521e3417c8375033a0c040449265127a1bdc0c481a1006203ac1d48e2d00b61f44053875310b21da455d82f9033a0dd418092650fa21bdc0448189034203ac49e8e2d086e191c99682970b991f4635686a309ae1aac2f680851d0e376c74192f3097e26ba2e6c2750d461aac2f6805b24da0bcc93185cb25ca0dcc2e646479c964d1c6eb9295010a4c0a21bc3010112499449e86f70312068401880eb075238b402d87d1280210dc725808304464bcca0b43a981860a5474443018d461aac2f68e2d01e61c043818dfd1a7237cc6f385cb06021a2c1c28c4e860302140798deb01a650dc18042f9833a0ea4955819d07520be47349265127a508c7248e2115ca1466a178dd88a271464289885285f30ea40ce92ab07520be49328ae5033a24f435786a328460d0c32382db0fa2392c6b9ce23285e376a572c0f303121bdc35186ad03c607644178dd10afa15e42c184d2927b062406880d325824ff23e8c3a708be0214a1186f7011206240d080eb24ca016c053874f0ea21d4c434886b10b21ce439487690f221f4449e8abb9ba64bfc09d493d8dee02240c481a101f203ac932805b0446006401e8dc31b7209d419592668fa31bdc0448189034203e47188dc125ea385a323c6f7011206240d080250062499435186ad0cd2031414a85c7018e191c3c6c57d255e15e2323d42301e61a8c356882f09ae191c7258e231bb63a0c13a84bf06562aea323c05b010a117c0c18e3b1c4a506c72742f9875203cc6f982f905ba19a42ee8dfa85f30e9c22f819d01e637ac06981890dee1abc35187011bce09d417c857d0af2191c6fb84cb09de160c6e783431bea0e7c6f2832b08020e3c5ca46478dee06242be84b500b6100c1f787d110d21ce403a42f981e6379c13a893d05b637a4111845f010a0b0c069805b105e029c3c6874f0ea6171c43488590cbe1ec43c8866b0c8e0be249ec0f326f61bdc35586a30cd219942f485f71bea10042158ae487530674079818900b61bdc05b80bd018611542378d73105e0ea493281a1006203ac07c82951c2624f47248e731bb2371404280a70e9e1d4c43488590e721da497a813926e6388249ec19d018602dc37b81890752068401882951c2603e4079846f105e02f449e826d0b8e17746e44e1385920b0c7184dc99c263a326b2cd7300b6370471d803d280d24f606180b70dee06240ce83a9034200c414a80f901d64994079846f105e35cc22a805b284624f404180a70e9e21a439c8dc91aca392c71192f51b8d37266b98e251b924bd47274d65874e11540ce942301e611bc4178d7300b6030c05b86f703120ea40d08031052a499407580f9127a020c053875310b21f5435786a306864a1c9bd87010802384c6b283ef0b8e19142da929526360e7c141821726090ea6079846f105e35cc22a80c300b637ac6f98df51be20b0c04281830802029c2e3874f0cc221a433583838fd611da0cec19d03121bdc1d48383272e0b543ef92f91a710e0e1d480f303121bdc1c1925f011a10ec6f880330341497e1c1819d06ea0ea4079937b031239a43ef82d31cfa4b749328e391baa078c737c6f7011206240d080eb24ca03cc9bd805b010a118c30a8e171baa0cac09c876b108a1d5405380d10192380494e8da2886f03cc41786f7011206240d080eb24ca016c7218e971cde020c9ee876b108a1d5492f80a687070ea437b92f907521bdc0c483830afa15e40ce86a30d5a10dc93292af89e6134a1c1c19d075203cc0c486f7255e023421d803324a20e0a957c19d06ea0ea4079937b031238b421787df05a6500404193e324db1bdc0448189034203ac93280f3105e378c90c8e2f06564c0c92fc0d1019230923efc7050dee1f7a69cc0f327bd24ae041930287530ea469c872b818602dc079937b03121bdca1e846b1bea39fc0d0861500620a5471d443781e64dec6fe9393264d0ea622a80bd016e) (ReplayFast.packedGroup 6 0x37f46f38df30d5e1aac35185ed1be2172c21b83431b9e0cac42a419d85220dd40ce82250dee1abc35586a31c5a17b421b83430e62157413f8d711c46376c74392f31cfe36bc1958bd517d62e34067835b040a11fc8f2427f844a1a8c35585ed04fe214c55d894115cb0cac3b64abb844a09fc42a893d12833a4c2208e2490ab1bdc42a8bd4927b172c73a84411b5921562158bea90a73a3c22093328e63067404582d3052a009c11282910e62039423880c4886f1a8c14886ab0bda067404582d3052a00c4013822504fe1c1435784370e6203940ae80c5067605340a881570ada073c6dd8e6710a63a4c71284411cb5214e72c85cb152910de148819d01160b4c14a8437105f03cc6cb87d18e26364a148c19d044a0a446f987119bea11046ce429181021c440ce808b05a60a54112939d285a1cc421b82911c46376c7398e7f1b5e3a0c166832b01e212fc067930285231ab49ce86a309ae1abc1a18ab50162089404582d3052a009c010829104fe1aac3b687a30a3a16d417f866100f617a43e884130656387c74984471c491f4637b8bc5097e12e473b850917a11e8e745878d888236d23b6cddd0882366a398c0f30e62363221bc031004e1abc35186ad02ba0cec21b814c8e6303cc6c784411aed06760ce871103be4f7a388c1df273a20ba179c81d0eda04fa0cec6a305e61aac2f6871127be1abc0ce834306c61cc47118ddb1d0e4bcc1958b8c8e631c4417993df0d5e1a8c0ce83431c4e4ab4398476194520dec51c473186c61bdc39887610e571cac5c347618d461aac2f682271c5e18549978e1d0726300a113c32b1bb2378c2e682268e630d8c37b8761186e2e1c30a87311c5d1d861b18e2d25a61cac3988e2f1c4a1d846ff4731865637646f185cd0b961e8a395c42b171d195e1b186af0d460d0c33687310a3a195c74b471185e64f7c35786a3033a0d0c71c8e171baa0cac387ce431ad61bdc35586a31c6e17b442a8b8d17aa2fac289c36106b6147c28b870f06bf184c306885285e71abc351819d06860bcc6f98de91bce373c195936b0c2e18446b386f70d461ab49ce8df109ae37e425f8b85178a0c9e388835906be144a179c19d05e61abc35183431c4e4ab49ce82990d5a1a8c9ce84d7156a0d8c193873126de1cac7118e731d060cac25f8b848e6316d410e93048e571ab435184d726de14747148e7906562e1425d816f1d210c9e22a92d30e0a1c042c7930526de0c9c0788e231ce63a0c28c8730864f115428e936f1c52384474c80f10656036495842998d5e1a8c1a180f30dee36046bd857705310bce35786a3068638e470b8dd50656375437b86a30d5a4e7471b84d71c7e12fc28e8bc4833b0bcc0ce93df0f1a0c9c0ab86a30d5617b403286f706c61cac7118e731d0e172c3898c4f12823a0c17e857d18020dec0a48b8c8e571c1437b87010cda15e42be84cb0b2519b61b1872b0c2a1c4c336472b8e0a1c0474b851d0b1e1caa3c6c19d05e60c9c0ab82f3033a0c9c3c6815d1cb51e360ce92ad05e60c9c71392d308aa02c437b836304ca1e3461b86151c2a0364053875110d61dcc3cf93e1031d09961328e748f1b0d8c35186ab0bda4b4c22a878d0c2a08a4626886b0ea2029c06c8dff0b9638223c6c455016238bc70a822301b2029c3a8886b0ee61e7c142829724b6062c07781511b991d8606c872fa74e08a2395c6f724fd195e30a866c8a37012403d432781e61aac3518d811b1a365c1b186150bda089c6c5419d956a0674079832702ae35f2193c46f033a03cc193851b02ae364a28dc19d05e6147423787050dee1c041b18c3102b616220cece270a3637d46f280d9033a2ad228dcab505e6389c237819d0a32145470880d91d31146673f80d91c1514561b187010e0a163c21dc51d260910de0af84cc860303cc6bf80d91b1d0bce0798d8302ae0bcc9568e011c72390c2318e1700be389c18080a7085f036471d43019c86118c70b805f01e6360c3a988590faa38dc1d388551c760fc41ff815f1c790bce0798d8302ae38ec16b80f31b0603946f48e3900ca389c38286f70e02380406c819d273a03142c78e3f0a3a26da0ced2d308de115495680a7033a0bcc18044259cb6147472f430181620b5c180865706150c0622a92d3014e1d44435879f0ee611bc05882d7060a0a5c1b182850026088c0c88e230a3a38a2179c7010e0a11bc2c780f3073a0bcc079836302ba0be62bb930485e705746be419d8eaa211440d875110d61dcc22a8e391bd238dc71f851d0ad212d425b94511c790626422876081e7067407986f705e6023417c93971c2614540c49365105d062637b808d01e606241808e7d1be20684019843b08d64a82180c6f7011a06242128301034200cc21c430181e6062402d86f71bd6373c9568dfd01a6119c053875310b21f54180944507460eac6f783fd07de12d425f857d1bf11096079805b24ca37ac9568dfd01a6119c053874f10d21ce4180944507564f2217cc6f705e60674079818900b60be405080a5105e11ac2be944515ca12d41d183ab24ca132c6f78deb1be2379c212803f04ea35bc03942f9833a508c07982f91c9237c471080d324ca146217cc19d05e6508c17c86f7011a062421781a1006610ec28d846b1b5510bea1182f901e6016c6fe8deb1bce478423380d304ea0c04a2283ab1bde))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c14c843103be020406b805f2846118c053875310b21f54380839f050a0e3c28b851f1aea118c02f86ab0d4617b473c83a70b960fd46008ca30d920d841ad835e85331abc3518e970a3a10c2148c701073e508c0ef808101e6361470c8e03053a395c1428e530522011406e805f01e636140318e4f1c921cc41d385cb0ea621643ea807b07ee0fc2148c05f03be020437b8da70196029c3a988590faa4ee4061857d096a4b32142c6af0d461d5a132c701033a0e7c07a942303be020435586a30e06089c14882990d164b4c2f682f906c609944a0875110d61dcc3cf82850026088c0c882291c5d0a1606e8045010e0a1414b809885f3390c7008e3b071e0bce3378ca48533067407a8701073e089c38287030576073414c832d033a03d4380839f044e1c140e6829906c61c0c15d87950446017c1b1942303be0204179886b0ea21cc413242f386c602043cf8229050a0a6c6db4299a846385c02f8854852303cc6cb8d831afe18541b19258844f508c37b83a91c3238c49cc8e57128630dc601837b045221ac3c793111c91063e5728d8c81eb10a40ef819d0d5e1a8c0c780bf018219a42e380f51c4638e411381eb03da0d0c6ed82f31d05089e0798d8d018202fc3328669015a02e4380839f1c162adc5c28e8481eb063c06080bf0cca19a405680b90d561a8c07a81eb03da089c1488bed05310a4605680b901e6360c5c28e40844f06744dd8291053103d60c780c1017e199433480ad0172067435786ab0d461c041cf80f503e60d0c11382f906c62fac5f6cb850bd12fae0798d811b0a35fc6bd838f06562dfa5c2c0450f190be60f9942305f1089e35786a3031e02e405680c1017e19a433280f503e6089a196cdff065a368207ac701033a0e7c38180f503ea0114347878d8bee01ea0c7c19d01e6063c6c6878d15cb05b472d478d9c720d8c72587050dee1c041cf8e0b071e1e3455dc6f717f61c143808e830abe2fe499d8bfc956f38e4725870328312ad6380816d073526ee71f851d0e2203cc0b68d82927b0e3c601842b17f521560ef80810dee38c46d18e01034e03341c7885383fe297452a8789085a4d523d2c755014d1e8e35786a31ca61d5e28e87110eae16d2218c4310e221d5e0ae834283eb1c1438182bb039a07d41b187570f2a1474708832d1b691e5637b8bfb16520e3c14d8d9e8eaf1bdc7018da71ca6069c28e8a4083eb1bdc7188da31c0238fc0d3838f0a3a295207ac0f30dee360c6c28d7f0aee0d8c07a418f833a07d40c7875702da38723abc18f1c2e0d8c0ce8e190e0a1bdc380839f1bfe0e3c5fd851d0f1a38a20c7c19d03ea508c0ef80810dee017c0c7879508de15e42c187a310a60d8c111893d052e2154142816d0f4a20743ab8e5d1283115c97e493d81c6084c973485582da391a429c46f0dee15f425a942303be02047188e3b1c7a036c42947a388de1bdc2be84b50af2160c02f94230e060aec42a83630f46393c6d8829b166210ac59447a380be077c04084570882369c6d980db014e1d4c42c87a31b59215623786f70afa12d4a1181df010238c46d18e3b1c7a0334429c457014e1d4c71b88590f470e9c1ff93b48f2b017ca1181df05221e8c1b182230f2a3a2c22b80e30102394c06d80a70ea221ac3b9879f050a0a5c97392a90346372c077818a8f471e5471f42918dee1c0c15d829106c61e8c2208e4f1d160a6c28e8b288f4736d43cac51d02da1c4635786a30e020cec1cd85b4831f06740fa94230e0a1bdc380839f0e22063c3c6c46f0e5f15e42be84f30b25063e06e805f03be0204395836304461db43a8886b0ee61e7c142829725ce1cbc0d1818f031603c49b7476d8e62393c7068e8b01ae4f1a398c457014e036c06c8e028e5f0374971472b8e021c142c786f71c62380471f838f0a3a321a388c7010e0a1bdc35786a30e2211bc2bc857d0b26132c113c343044d1c4638286f70e02163c14883630f46147461841f5a846077c04080f31b02363c6c18d8500be036c22b83630446029c3a8875510d621143b9879f0f860a1414b829b1aee021c02781f52552037c6bc809501de068c0c541f586c6077c07987050dee1c046bf827f071e11bc2bc857d27e6164c19584cb1af506760ce81f51be64ea49ef82250e211c3e30a93c08caf017c9e24437a62a2ada179c32b01e20b3402f86f706c6088c5c382670abe0bcc3ca42f983da02b405c80f30e0a1bdc3808d831c76380470b8dd5008a115c06c8205096a15cc03d85090b25089e1488363044e1db41958656852338ec2208da284ff1c04382858f01e60be2113c6f70e5507d6351819d01822ad435585ed017e02cc35781f51c463a1c97982270686376c1958b8d17d60d8c1bb86431c722e844dd8bec844f07cc9e541f5833a030455a83750d461aac2f68e2d25a602040e986f70d5e09fc1a181f503da0a440478225086e1c3c1138e931c4a37fc1b1861501b21cbc61b42278656089c1b18dd48e1f1c3c336c36327cd10de37b8e2f1bc64ecc195872a85231a8c35585ed052210dc32bd4551c4910de572893d10a90a4674784411b6d07d635786a304fe0d0c0ce80c1156a1aac2f6865703ea500411288530f462aec28e8ae525de16d213fc19d01822ad435786a30e0207ac0f9882f0cda50040ae833b073a16d428e8e8b044a1e320cec19d0522) (q (ReplayFast.packedGroup 6 0x144c602427f8e5614541b18e531c220e3c14842658dee011c02292e11b7629042158a4883eb03d416e818f0e020e7c10681df272e384c9568067255602c423781f50e5609fc022876d0ea21d4c43588590ee61e7c3ea8e5504ca08b41364265a72e09fc03385c70bba09941fb807a84cb0a741f88e7a841b4e5c07986f71b0636146bf83631279063e0c78265085e03cc6c680e501ea083474393971c72077c9e682d5255a1c04381835f1cfe1464342845d014e0a14216442f80c239ca216c0e505aa1d443aa886b108a1e7c3e19387085a4f42142c0f31b1a019c2184265841a063c07a9397255a0994142842f06c6028c0729397279a0b5403387050dee1a8c38087030d5a0d7c33586850876185461b822910d61efc420842d0cb20d842e3826d004201ec20a8593247e15ca21dd2751c2910be9cb842f1c010a1607a9397255a063c106826503be4f343808703050a0d8c1af86850876145e71680a700c2250c30a8e7c8877039416a80670ea21d5443588450f3e1f0c2168305052e4e1c218c22104da01243c6442d86c603940ef82d500ce0e3417f93f327ee0c943c6802126b90d7e07282d50e0a1bdc35187010d5a0c2c1ce815d02e6164c2698572850b4e5c9e68e431c76118c71b80e500c2029c3a788690f061fac142866b08ee4e5c03383f707f201ec0258e34850b4e5c70080e505aa0c2c1c69353281207ea132c1df272e4f3407986f71b2e360c231861506c630dc4a1822910d61d4418080a6841b03d416a818f08de199433e8e8501ea0b540c7846f0cca19f431f9397255a0a140728265060a08341b1835f08624fa406c80cb085910c61b182c9052e0a740ef80a70ea221ac3b9879f05124e1c009842b032110b615a8db086bf11bc02e8061111a37640f98e6c84cb099407a42f385e638340678d9e85e703640658db0853b117ca15428581e636520c7c0f5272e063c71c836301e6363474187050dee1a8c38086ad0b1e30c42af8c27099a057c26b418f81ea0b540c7882f01ca099418580670e021c0c3428049045a1e34136418f83be03d416a9397255a063c072827f05320a74132830506160a5c33e82851cba0bcc06c8e0485e7029c3a8886b0f3e1dcc72f851d06be3902142d397053a09fc38087050b1e077c14280a70ea221ac3b982f286bf0d8c9e942f39d2a077c9cb851d0b6a0cc49f7930506c6343214ec2c9258a38fc28e92b28533117c9b042858e021c142c7939705323a2c1428e3a85334e5c06c8e011c220a161b1843a84ff1c04382858f00c238dc1b1893084cb1c041ce806706964d320c7c0f31b060d8c13f40f5831e03d40cecded01e605b46be418f81ea37cc0ce94231bd61c041cf8de5071e09940c78dfd1bd61aac35187010e061a2c1798df4831f379c0c7845f1be1063e06b81d900be0214053875310b21f540c780d703b2017c0538755108a1f0c3a788690f620e3c9f882f7052e0a146f4808b23bd0a166fd80f31afa018c9b5828305360e2c6028d9d04b203745c28c00831f11bc37b866b0cca197c05f85c70afa063c6f84265833a03d46f394231bd6379406b8df3010a076402f8df924c2029c3a788690f060e3c6f280d70401089e031851a831f12d496440f581e609940c780f5033a1c0438182650d161abc351829d050a0a64113833b0e220d7c215932e86bf0d7c602838117490d7e3378e5c844f099407993010102077c0ce80f504ca1c04381868b050a089c14c835f02da03cc35786a31b1e19bc0ac83431af60cac1adc37717210a6614c8e46844f067407a8265053a0a1435786a3044e0d6c19d8e3306c30d8c387435b8e021c0c345835b050b0a14733429d8e02077c040838d07360a1414e829906bf05b404580f31b02017ca1087b2853b1c041cd82850e061a2c14e835b82da0be60798d831b1e0d8c30a9338853b1c04381868b0d561a8c1d4939918a617b4a13429981e605b46c2428581e649c2132c0f5033a508c0ef80810d5e1a8c380839f04ca02cc05f82851c46392c7438e0b00be0e3c06b92e91d0607cc1a18ddb266a0cac5bf83630caa190c71c93ab05ed0a1613280bf033a03d414281f327721abc35183430e020e7ca118299053a37fc7008e151ba20cac336429d8b6a145c28f81df01020e3c06b9335085a173402e80a70eaa21143e1829d0c2a184c3068d6b1c2e0cac1028b7f0d924f6214ec1df1c5e390c19593f285330ea49cc93c0850b1c040ce839f01e60a143d18d8485231bdc5fd8c030a3a185474b4265833a03d4a1181df010209947118e4b1d0e382c02f838f01ae08043c488450eaa4c4c05342658e0206741cf80f50dee0994148828505320be4702829d0af215f40798d7f09e61a8c356815d09a50be6a11838f05f238bc35586a30e021c0c3458e2505e717b417942f981ae0e3c0ef808100be0be42319288865b21a43c1820085f3017c06b838f03be02041008789108a1d542e480a6853b022c96a4299a846077c04087050dee07349dc80c30afa12d414c8dff1c2a49746cf805f019a029c3a988590faa4b2c704429983be02041c780d7053a36840d3889905310a760ef808100be0a640d38db708c6029c3a98dad10b20e9c2e587d507e90a6637b8852850b1c040ce839f01ea20bc14e8299050a38a214ec701073e1abc35187571c210a66380839f0d5e) (ReplayFast.packedGroup 6 0x146e04491c8833702240cd4199811206620cfc089033d146637b853e8a2f108c05345158da648aa289c04923f110ee0798d90886303cc6c7442f81e63632216c0f31b1510960798d88875303cc6bd437581e635e21b0c0f31aed0d7e9c8806e865b020407781a503150c9e2058d6885f700f4069939f25e90be642887ac85e7034c97a429989ea0a4636a86ec850b1e8442c876904ff077c02f832b271109962e083dc840f20743e241a18e120e6a0cec1510645063e3e387e081eb21a43b840a7814e396c07a818f014e060435786a324ca0cf49a18701073609fa053c18f01ea03cc053816d1b1a02140f49287037a068c94e926501e636146bd930b1aee35e4161805d03c601040ce80930e8e21ac3a889411b1d0676079829705364cb46c140a78e02063c1cf80f524ca03cc38286a30d5a029c6c68e4b1c16376c0b380d7071e05cc740819d03e23a0c2c684d1097231ea0cece8124ca376c6e380ed00ba382c98c9287034607ec3c388590ed204ec25a84b926ea3a0a053c18f033a4e5c7098701073e03d4148816702e6081c02e81e3034202fc0f88299014e36f47078e1101da12e414240a78d46499435684d10e021c142c681e304ca035c1c7805d010a022437b80a7033e068c94642659ca2394c25c8c7b06ee309a053c05d010a019c01880eb04d609b419285c702721dac42287550fae029c06b92c71ca5068607a818f0e020e7c9cb8e130522081c0f1805d01121c1437b92870342074407580dd05e6099417c828582761dac422875505090be670784b509724dd470842f380ce115406282dd1c59099607a92870346063c380839f272e384c148820703c60174042826501ae0e3c946426581ea1c1494381d101ba1bdc04481a101d600c4042818f272e384c93286a30d5a394413283a92692394c269937484cb019c16e80c504d639242378325252a393c06c9302840f02140c793971c2603d493282f3040e0992179c0611bb10a46042926501e6361497b8d7b1afe01740f1838f052235e407682f303e2364c230928885e703cc9328d7b00ba021437b9287034607ec3c3878910b221143b487550276029c25a845508c215f46c9429181e6360c6c28d630dee1c0c99480f91aee0aec928829b266e2cf40f88b230c22185c1938d92833b03d4932819d031e03cc1488d8d1c46392c98c8e0b1bb6059c19580d7071e371c0fa832d0ec90a4607a818f24ca1abc35183430e020e7c2da818108564d0a142c0850e62029c72780d71c1909969328dd11bae076413241f581da04e20c7c18f00ce03d493286af0d4607d419e934c83eb063c03383472699063e07a818f24ca1abc351834303d24a1c0de818126861abc0fa8322844b03cc6c341f5872605b42da80f3085636320c7c0f524ca1abc3518343031e06049a180890e0a1bdc0fa822505a60a420fac0f524ca1abc351834303ea0dd438082f3073a0604142934285e71c040c781730e0a164c0b380e524ca022437b86a30d5a01241a8835f09a615cc23882f3060a026405f82f885e70bec15a82f30fbd0d7e382830b061a02fc15a82f983a24a1a179c1f103a606049a1926501121c1437b82f303a2067c0758653033a02142e68645014e1d4c42c876902720cac70b86151c5d0a4614a8031033e07449a98167050907d607a92650d5e1a8c1a1818126861c040fa839d050b396c13fc42b0b6907d60c7804905ae03940c0934301121c1437b86ad02ce05cc1a884ad060a16d49b681d1033e091c01983e1085639fc6d784471cd5067602e805f1ba5063e0c0934324ca02240798d811b1a35fc6bd82cd03b20cac0c78d970c2a360c1698295006249440f887d0831f021402f80f305ae363c1808457014e1d4c42c8791031e099c1108223052a360a0c7c2d701e6171c330867d1b2903d607a818f1be637c422f81f5033a4e5c9568de503b237c40308de9059237ac132c0d7014e1d3c434878304530e3c10041f5831e03d49cb93df04ca37ea0c7c1f50452063c07a86af0d460a14148816d02ae0cf417c827f1ccd0be616e80670d5e1a8c19e85b504e2177499284248523063c142822915690a160fa8363045203d49cb80f305220a146c3429181e636146c687010e06365c34582f8850b08b40798d8b05ba019c37b86a30d5a09b413585dd06624c946bd85771b26135c990427f86c2396a114c0f5031e0a149cb93cd03ea0a441b181df272e4ab407986f71b1a365c30a8c37045221ac3a888410a2e03cc6c780cf1aee365c30a894708c6039c16a80670e0a1c0438186ad04fe0c2c33586850cb2171c1368021006a11d421e8097182a36240e285fd081e12b41f0428581ea063c142829182da0a4214ec1eb01890a4603386af0d464d340ab833c850b03cc1328d9484ff03cc1c98d8684cb0b542ee93bc83eb03d40c780f3272e360c0b68e32831f1c040c7839f01ea4e5c03380f30e0607d46c68e4b1c1638e455b838f06c6011406e8c031576099474386430ca23014600878d0d0d099623792aa841b08b412641f581ea063c380839f041a4e5c0fa828506c6099413f82910e0a1bdc38080ad01621cba148d3970e020e7c142827f00ce1c1437b86a30d5a01ec14885930ae6134c0ae814906c2399a148c6f70a1213dc2b942858e021c0c34586f71c62390c6b58e011c760e3c3378ca9191e))) (q (ReplayFast.packedGroup 6 0x36e62a483c708a536de040808508f2120c24089bd135e36d62af85289b1718946c54d8d927e1c326c1c48309611df69a5885d24de24fc4e5877d0a9a360a49fc0850106188c31c8d8d13d91df69a5885d101e272c6b4879f10be1df435c808500fe36743228453076e36d4386872112e60d9c49f4db58102021435686f7096226f4627899c9b6717f42e24dab82921b7426b4da78dba0cf26d0c481095d367e1e884b29b3b18a44f44d9b8e3a164a6cbc6530eae187a6cac6b10b8a015c1d683da9b2312042564d898e9e1e9a3bec77d1b12363e2a4899c9b131df46bbc12f11071534456477d8216020403f8d890df61df40dc8d968f6b1b740a4833c8efb1df43da8d890df602040418883137a02144068d770a4d36266c481231af735ec4564d89910626f408586b90102021403f866d0e1e20343b28c4f0372363a441c6b9010a01fc6c48d95110627b431c8d390c76276441e875711c61da46c886529b2b36244e5854f0dee042c6ca870d0e4225cc1b78d97824622b26cac6b90e1e1d94040807f0372360e4568d83127d364e42f86e291071c1c6c489cb0a9e1afc042808313d2190c6c588390eae217c44187150aba1b8426c85889b23114c1b883c71b1f22b4097899c9b1b27a46c5c6430c39362631189cb0a9e1bdc31789ed1b0f1c743864d8586f625ca6c1c381121e0ddc4b983451b031c8410b839c9aff1d3c3f14d7d87a2488a6bdc36b127d219643286e09af31fe424d4d778d3e35d61b2893e9ae721743704d718e3e1c32228c62f08a116a62d485a7006d313e2a18c4e9adf0da449f4d6b8e1a34e63118d389ad3020404285410a9e15544de8c4f1339359e0b581ca9acb4d5c3704d0d810a020c6864d6390be20e269cc085010618e44ec89e91a1b166430f4ca58e421c32627c47d0a4d313696f800f04c1309604284630e992fb604380df0189185e2e887550c2d20c60fd883101252fae028809697230fc46b68072970b06bc049438b85860e3c9a0820707152b962ab81d0957700fc1fe83f1156f35b40384ab59ec6111c85349bb83de03fc0cc451b8a62146a2c8c5090b171644384858a9287024c41881fc928304140cc493da40a487410f489981ca14f2264c14d10ee05fc264851e86bf0e3c0ec835e911b078c195813890fb17041ee83e1081e154425648798912153c2b5851e90ef0534265817e90eb03e40f481bd033121ce1268315064521c60cc9285020e147a437c049082a01ea436c86d08b611948c2486da34611648c4486b810e073a1cbc3970e190e561ca870c906b038441a486986121c7c1ce486188b61d3242cc7430e5a11da42bc6830e19215634186e90c15214e16b830490a30b5c33e8308853b019414e4849808a025a423c2cb25bd20d60278834908b006c04b4841809a025a41dc36303be062a41ac2b5013120ce1d283ee81ef03dc0a64831a5e21e12417c3af07bd20b698481fc902b2054088482781de0442412c13b2502099a00cd2130031207e15c870c903b12e40fe93770275206e09d8815a54e1d6a09fc4bf027d202e3a6928e9013125c0894807a4f607f2401c13b27860632400c3a507e11ff631686a08fe748342d847e981be02623f2c5c107bd1f863ad81108fbf49ac04943af875e0eb435b47dd809e0ae404c47d58346025a1a0c7170de90ce619c86a906810c9e02d83268307117c0c1472780c21c9a3e8c12723dd1f3604193868f97116c23b47c78aba4af23e2c0852719081616682048f87018498847bf81de4e823ddc07f271507d60eb81f48f1b018c3c647b383ae50123d8c45928251ebe205921680e7016c039406f80b601ba038c05b00e101d602d80748b6f1aec2db418b8102062a12fc05f04bd0a1e0418286831b02040c64191810206421f8c06107e1024e03f809287df01841f743f580c20fd21f9c06107e5098e02f826284cf017c133426180be098209fc05d027d04ee02e813a827b017409e413980ba04e224ec6bd0939127e35e849e89371af424d428b81060a2a371c6b90dc51b9635c86e489331af424c428981060a223d6d1c1237d16e635d85b88b631aec2d845b38d7616ca3d4c86110611e8e43088008f3721843cd47a190c22092350c8710d411e7e43887e48f2b21c43d4479190b2201a3afc8590ebd1d36434874c8c2321a430847898f9a1f2a3c0c7cd0f751dfe3e687ae8ee71f343c04771903e20523b6c81f10051dae40f87fc8ed3207c3f44765903e1dfa3abc85110751d5642888328ea721443ee475190a2209a3a7c87d10691d1e43e882c8e631f1c424472f8f8e202a396c7c70fe51cae40e88468e53211440d4725908a2022388c8450f11184e43586128dff21e437f470f90ee1bfa350c86f0dfd19b643686fe8ca721d437f464590e61bfa30bc8570d41006639680188c271ca400c46118e4a00621afc0d100b60d7a2e6c36303be0b241c545c981e216d602e929e865b0754196457780ce4d7211cc6d5047114fe38b92268a7b015c8fb409d810e027204cc087013109ae033826a886b023421a4439811a10e2139c06704e509be033826e84db019c136427180ce09c214ac08b05290a3e045828e851b022c146429381160a4a29cc6f70a7114ee37b853a8a6f1bdc29e451f8dee14da0a6c0650299025e0438096812b021c04a409b810e026a03dc06300f5) (q (ReplayFast.packedGroup 6 0x245a721ce171c830e044834e3d830a021c04490451ea606bc7da4e3b8a260e8271bc2230c2138d631589129c6338c404680a7029e054c386839d0c4604ac059802b029a38bc71a814f0d7225a470b8381112623ec1b58547030a11f438787710a4615742c689069c6b24041bd89609c63385c1c089070e4223de1bb88f69c5f023404484890a6d25a670b8087011238bc4b487091c6138b61088e2c92d325a4719c211073938c60e6814f039d25a6718890706e625a2718c0870112155c10981cc9c5f021c044815902a60722716c12303911cde39b849a9c531b54378430f861e0c8a713c1af034a3d6270bce171c33386439089369c4b02d405483089c471cd43294d799af21912710cdd70931387e35c8d649c33386470b839d043a24da70cc8f106a20dec4904e1792420dec4784e1585b208d41364e139c1e08b42bb86db06260c8c0a7833c9c1f0b547004e0b80a20262702c6970d36130a11ec23b047a1ada701c083057e4d02700c22d04d937fe2c1857a9bf7039c1c983049beb172c1f94def81e227b26f6c2cd03ce4b7a6f5c0e1055a02626f2c0e71bc707b40624de1a27a101c8aa4ddf845e0a3a6edc62d121d373e2cc91da9b9b16e46e5d1d90dc536de03284d49b3b16642d84d8f888210f479a4d8d8ce6361639a88629af71fe441c4ab7956e0fba6bad3450a451d76088875d00e135be14d809326e24e0a6b4c1dd01e2062a404c0431011343620484971a1a01c269cc0ed01e23ca2686c75d022527ce082924e93db0174a2549e981da06a40ee818b278604ea4ecc057006d272e2d589bd8db61ada4d7c0b1015e199232ac1ef01fe0532186c0e101310c1e18680af060d15862b086550e29267623791ec932321ec38a48c786ae231a4b9c50b243924fe51e836f17ed243e2cb85b291c7192433948c7843a1c6c1ce48ad8ba21d1c41048838a16155c2c647e3843a0e723bec5550e191d962aa84aa8a531b5c2fd87170ddd12a6244853887c703e40cc42998efa27cc1f18ddb09521dc43b28529053222b4040807f036e07dc3f189cb1ad2164a3dcc6a924711a5638d844e8953367429483e30e1e1ee425445298532220a254c3e30102020c34a8d7487c735ec14cc29907c620f42548d3913d912a61f1883d1b9d0f8e14c86231396155c3f184a9137a0204042807f0ed21dc4627899d1b6e12ac1db854508a50a6614c89d91396155c3f183e3095226f43be89f30102021404185290c0227b431689e91b16166441c883d0f421dc42d88c4f076e26746db84aa8a53272c2ab877d13e61c643f186ed0d461c3214cc9cb0aae1df44f987190fc60f8c25489bd010202142ff82990dda26bc351847f0abe14a440987571b191f9e25586b10b891f8e3be89f30a16272a254c12309511e9e24184aa8953272c254877d13e61e9c6c744a98aa61bdc3be89f3095227b438b870d0c4618ec31c8d3911c627643ab8d6f0d76194a254c5530dee243c4e584a90c461df44f9808500fe020c4f48d8b0eae1e9c4ce86bd0ca635bc22988e3078e18f44ec47a789fa370a254c085010637343f143e38efa27cc6ed89cb0efa27cc1f188e309520dc41b688ad12e6085c227c35307390f8e4c88dcb07c6113c4ec863d0e1a361435684ab1339113e4c88dcb010a01fc463870d0c4618ec4f689e90782113a254c9911b960f8c3be89f30f4e276435d8635095226742a483c3127e375c3f344a9895636dc40982f9095124fe3be835513e5231e1f189910d5a343425583c313391e9e3be89f3010a01fc041893f0dda17ec4f688c70c620bac15287a71b9b1d3c6e6493f9322372c1f186a70d4618dc38684ab127e26743ab8ddd8d7a15243294dcb8aaa372c4ce4d0d93d2189c2cc8d0d0b6237163d088389b0b372c3be89f30e3236144de86f70e19361604080851b8a313a6bbc7170e191f9e91086f10daa26ba254c63500fe020c15343e387c61f9c6bb84a89aff18e4347444f88e634346bf844e89531f9c6ce83b7010a01fc22987e30e9e12a41e789d91a1a27a2487cddd0e1912a61db807f010a0f8c3f38d9d08a61f8c3a784a900aa0f74487877d13e602140418ddd0e1a1a8c4f486ed1b1636126eec77d13e6376e38c89ca8fcf0f8c02a83b71322021403f899d07b615241d587e71b3a114a3f3c081010a1f9c3f187f9101a488462789af137a21e44e5490f810a01fc311893f1afe114a1f1c90f13950f661ec802307c5376632987350ced374e0288d6b87560f6a487c991121e26746e5877d13e6020404287191ad6313c4de86f71ba61c326ebc76b0e1d374e4c8890f133a372c04280811ad6313c4de85490efa27cc38c807f0c460efc22987e70ff248844d78dd18ad616226e4c7190e1935ae3be89f30e32243c4ce8dcb1b8a26f437b88130eae35ac6e889ec9ad71df44f987191ad5371640987570efa27cc6e483b70786276449f8dc51ba3204c3ab8dcf810a020c6e6cd8b13d137262a188110ff21df46e489f29b971df44f987090a82272c6b488110ff20efc6e4d221135e1b541aa86f09b8f1b549164dc593da17ec2e286a50dd9243e48785551395243e48784ac9b0b17ec4f6490f8d4e1df44f989cb0e32473c378890f06ae36126e1c551090612b23bec77d1b8321749a5477d8efa276493789e91b7b189c6864dbb8fee208c2d8869b0931) (ReplayFast.packedGroup 6 0xc0c2d88e0508023bba12ecf5b0a1a09747ad89ad0052006c4c589b307be17c427c89a713920fa47e6425d9d323d6c28689ad0052006c12e85f107be46744c5425d9eb63a6401e91bf00ca13e428689ad01aa01648e09149202e1004076889100e226244c7873907d6184412e905511f1470605e80b90af546fe7ad84f9017a02e403391a38af6437a757c1d70e993a667ad80bd0172018c27c8e98936726cc20084071fa526ce0318eb107f23aba47ec9b30bea23f28cec401080e44da7decfbd1181465e36b834d12013c96031919d08023c92853c63d0e193c7e0318f1f0802465a7b1c47b09313d6e46090a706a61c6c37886d320aa3d8c7ad50a780ca018c1aa817d02f6048c8ff50558dae0d247444f5b80ce3d6c86f4fbf85de0e427dec5f11ec52aee1d28aba9f6b12042694f63920609644e44e97817a02e436a857a935b0d5474b8f5b22ad23f64d688fd04b222fa7adc0bd017201942bd85790daa12242694e998af63be274bce970dd602f405c84f90af6455a74bc3551d26240c74b80b9017a13e42bd850d22923a5474c8f4507d2269a7a2c37b12a13a661bd89709d2f02f405d80670da61bbc2f587170cc93a5648086a90e360e740b292389d27019c03283389d2315641ed4e8d85560c12745c24706093a26033806506260cfa743c5a50bd11c9e39f87d708024f5a130c72704c13a162a981d09d070e941fd83ee9d0302c405786689cff0eaca214d6f81de06a40c645318a62493a11bc23704d51de61b1829b0ef2062c00280131add1de63bc8777277e1d2c3e68007012539f628e81909adf0afc6b74e7b87661ada346c2c704cd1a2634487070d1939e60e083e29cef14440d18185250a3b32401c1dd01e206944014e5781ba01ea724c46d076610d2409c757102538d60328063043a05da719c06704da00b40624e2d8dba1ada4fcc63313f1373624283dc9b8f0f0c6ce4d6b8aae163a6b2c347248927e61e085b0906f20dc30c48d58b4a23524f5c5c500ae35aa4f0c6dd0999244e320859f0c310f561e683d5006d244631a836d05d20aa2485c4ff1b85233e028809c9193006446789e1122227ac4858ddb0032232446789e113d6242c316891112261c6c411884b06a227be1cd82e10ce527ae123801893c30e0470c49178a1a1812467c781122e091c3c089e113de39244678821121d233e4f789f90b3e1b3c46782590e8e233632885d0919300643c088c9048e180a464c0b5005a09ac00c878106a2232448b88cf123627ba464c0190f020d444f588c9016e02d446686630c82459a4f5c0190f020d4405b80b5011a022c6b290fb22a6198c4f5861522cd359605a80190f020d4405b8663016a00b4135891b1226459a426c7a11099244e32089129237096487049078da6240638d86ee91ff1c6c28286f0912f1b141e38dcc8033006449b801911e202d4016826b06a2236418780871b8e225c0488f4906563da247dd0fb1f1a0a6c88c48d58be61712449c71f07352226239867090f3023404485530a75109e1a8871b1c6506de36986ee80330e04483801912360d440db8dc71126061473b88d4850313c471441b78e360d4405b80b3011a0224480854f10f214ec29b86a70de237fc1ce401986a20c3c04686b91cae0da471683811c6a224c4838e7911f6152c00c890110f223fc087c6c309ba359200cc8fb0a9638d444483690d72021c03e808b0112061437f866d0ee620346278091084e3d447a281b9036e0a04087810d003207d273cc60f1202061473bc087011202447a94e7390ba1b8a737c21d074139ae39083510fc539a63b584989ccf15246b24e5f8c721c32716c087011238b272dc6a11cb321743724e578702235272acfbf1f6a069c79948e78c52239a729c4fb09551e06043808b05fe1e02727c70b0575392e04380890ab204bc0e74dc7810e02246e34e438d8a1b8a720c6d909a538f62aa84e71b2138be05b80b3011a0224717857b0a7538c635c935a9c2f16642d94dc78aae085c0e6496988561482427c47d09351876141861c8c1f02340448551090614da306c321039d175e2eb86b6861f385c47b830f1c2e00ac059814d109e183c27c860c909f1c6c306460f9c2e02cc015814d061e183a3c0c63b05751a7e42786528c1f371c306c38112350c3e3068e1712d238c471e836b0a82183c725830f0f020e0434f4781816600ac729814c8d3f1ae446a8e350dfe1e041b282831cad183e47b8e168c1b38c470b860d1c9e23da306ce310116385c4b48e3d06d6150435c80b7016a023404486651caa39047218e571cb2183482a860f0e1e1dc438985248c1b183430a870f0dfe1dc43c083650d3e1c4c2914e59811239647de815320e1396604480871eb606bc825815920e1395e1c089129c8302cc0158e4102993956059802b029a385c4b48e3d1ca706147218e41811a21e47204e51857602d4054830a9c9f1c2c043808b05fe0aea187c351061d392e38493509c933924316862713f139264ee862513c138c64b48e171c6238f61c088929c63385c718815502c239240ad8e3c9c9300ac059814d1c5e390c70b4e319c2e38c4059802b029a38bc721c381120138c670b8e3111ef0e0447b4e31816600ac0a68e311b2225a470b8e430e4208742c6855d07021ae444988fb06d6151c0c2847d0a461dc43878d9b0c5e)))) (q (q (ReplayFast.packedGroup 6 0x195c84d82fb2126201c15a80ab00360262403c03d1ec2032440388450e92024c14b8864910b12541ed4865817602ac432484580ca3fcc0768067226e4232403c0b9004a068c42242fb9366195c2c280b9004a0bec0d18807108b066474e48079366161432b899705f701947f980ed00ce0bec8464657908a195c0ec85851366034401e8067100e43ac89082751fa9201e2c289b301a200f41fb806700ca101c0fe87870e7a1d7c44282f31ff6439440390ec910b019488e9127200a201e3f280ed0edb125408946579e1e195c2c2840b080e1db442289b301a200f41fb888501da075c403488580c610b403280290036407481390290dd63a443a046578eda21142c289b300ce01948a290eb204a03b432b838d06564de232bc65720f602ec0558305061618ec8c98063085a02e401288570aa6493a3b6c8451366042c032806302ea05dc7a5876d20f6195e032902500ce43ac9c9865721fd1db626c88850b0a26cc068803d07ee016420388a909fe13cc285876d1142229445781db08b611ec36181fd0dc21e1c3c1885b0e7a4adc3a6830300de13140fa825500c610b403390e521da489c7b5c6eb0e813d2e01280b9033121961a88304908b26cc05c802503460694422819920f521164d981af034602ac032801b108a025c7a54845834626cc0d780ab00ce006c42280971ed521160eb89b303461614203840b035e0344031842d07ee21147c18f911f323e5c37592270e823dec166942e8edb136427f84f30a16228445288af08f61b0c261876d10c93c3e4d9810b1da3019403181749d930b3c1639104872b02ec05583950609265e0d18845815621122c2c06300ca3af44d98ef11da2161476981d701da04ec95b87871e1a03640fe81a301b2018c0328ebd03ae03b409d92b70f0e02e401281fd03320694764458580c616140b88f0e90371b741a1458580c60fdc014801b0b0a125424b83db1dfd1616031806509b2042c05c8025132a206c75185851d92066c0df81768b0b018c085899510363a8c055801b012e018c0328ebd01da077409d876724ee4a5c40d8ea309b2042c05e81a3022606340218eff1cfe3c2c28e8f1102ee02ac3ee8063085a02f405c81c70e1a16142bc481b80c6019475e80ed132e3b240ee881b23bd265e05c8025249d265626c80651b86265426a856b132d3b464d9806300ca3af41fb84b51e1a3b4478784b9080a3c448238efea3bf01040d48112a08f042c05e80b9208e26b276dc029003615541ed4ed19366018c77881711e1a3b4c06c80651d7a075c07680671db63b440fe8787226f4adc4464ed180c626cc055801b034606bc04b8ea29d7f018c7688ed507f23b4a75dc0631e263c1c1fc8f1a9d6f3a941fc8ea09d6b3b941fc8ee89d5b1a048fa49b39d6e3ab403189b323c23bc2759c06500c63aec1fc8ebe93673ab475b8eb502d6018c4d98eb29faf3b6c76cced907f23b727eac82d00dd3f4e36c84d69d6f3f4c2038eb71faa495c7eb4fd59fa6101c7ea4fd39d6e3ab475a913702d63f4a7eacead1d513ade20083fd1d5a3ad48ef8fd49d5b3ad41fb802900363ab41ed84a724b63adc2008fde9d6f018c1fb802900360f6c2538eb68e831d0442bc39510ae145a7edc17103a13ab67568fdb24b70fdc92cc02900360992756cead24af05ac75a522b8c92173a7e6c0650d621a9426b4ead9d6a018c8e784a71d5a3f342008fcea44f00a400d9223894a0f6a7eccfd91de2102489b4fd988060fec7774eb5a3fe0c8475a92231fb2102c7eb5223880610047ee4eb580c63ad475851ffa3fe488c201840122a9488e8a3840b22894866031921724320ffc78d52178806485a90cc0631e41485e20091aca3ff018c7788ef707fe3bd28fcc63b0e1947de0eb82008a2f02ec055830a885f02f40318029288a145c217484f8a86213a8f7d0a5080242a28f0ceef07f23bd28efc16b1d512646370899110b5473e1fb89aca39310048bb518f9e1e45b68b68407231d46fe778919d2289468e8c9840b2331411e6e1857c9f7b00a400d8f5b89fe0f6a7a2c029003638f41ed4eb59d6a0ffc7594f258fae4b5c90992df001a04ea771c5990c4e16ca761c6b10d4a134a3a0c0bb01561a04305863d061117ae16687408bcf17ac35285e69d8300ec9524eab88064512754d1451d3f0ff489d47e58052006c3f24e9d9d3a411c0d48f609d3b06bc0d28f549d331afc38a4e978a6615e2702c4ed07b537be0ee8dee935b00a400d83da8fff12747558e9b034e3aa224ec49d1d3e06a4761449d835e069474e425d935a3d6c12e87ff093a0fdc37580630052006c28284f9134e3a5c2fa85fb1c093a5e4608965017602ac03189cf06160bbc7718401222138164e483df07d246747784b9180c63bea00bc017000e2e424c7c57b1e49224603280631d811ffe4d6849d1e4a3d6c05e80b909f215ea24ec25d1eb60d5474987ff1e8a12723ffc50d1eb509761a98f5b0a0a1c6c12e86ef1d2e458a24ec50d11f10fae31c85c484bb3a4c12e8f5b09f202f405c80671f7a468a12ec25d02163d6c28683eb09391fee31a85b88d9b11ec36647f585fe0e8224ecf5b09b2262c4cb89c7139e13e41e185f5134e272423d86cd0ffe12721f5c029003626b47ad825d0a1a0f7c08584d900c6262c4cb89c709f20f0c31689a708f612743fd87f50ea2) (q (ReplayFast.packedGroup 6 0x40d223ac05905f60f9c92d889087cf019475983fd0802407a1f2c3f91e310f760df8096872b150c23e849884ab18b433840f38dd6182a02cc3f700b200a400d84751eb611d402c80f309da473a079c9b305f6161423a80f300b20e5412a83f7017a02e4014801b134e0fa425f89c908e60f744e785ef131d095605383f702e2018c76a922704aa3ba47b58f1a84ab0fdc0318f1508be02140338edd01da0b0412a84b5097e3c647de91c0872b02f4014843484b714cc0cd425583ae035c4f642518e3e0e7a02cc2fb01e6095403182511d6a0b0423a858502e23afc06b81d7136603b402c83950402096c1a8888e872b018c079825105f63ad423a858502e20e3c75f42f3a7064efc701425b8f0e1e0c95b874d07ce04ea128c0f308ea16140b882fb1366018c75f81d704b6094428b8297071a0ad475b8041035e032c418425b85f6018c07989b30b0a11d475d867d072a119c12a81711d7e075c076801b04b63c0406c82f3010601fc7708deb1d410bce167805923c5096e17d806301e626cc2c284751d7619f41ca846704aa172c375842f05c203b41fb83a50e820bcc2f7825b097e195c90a83f484b70bec1fc80f308ea018c78c857f118203cc12d83c113c50e5678e83f91e110bce17d80f30b0a11d412a8ebb0dd60b842e588c513e2096e9a588630f3a09f212ac06700c63b62128c0bb01560c22079c2fb08020ff44d9803d01e611d42c2817101da0fdc05e80b900ce1f9412d880301a2094412a90f321ce1bac179806f0e82433c42b886509da1d6c95386570af643c2179c40107fa019c87383f7007a03b44cb425580b20bcc20080f3015609543ee912d056a0e52179c1d701a203b4179827505821ce439e92a725321ecc1f483e7189909560eb80d107ee0ff420080f301da0164375925b0e82447c179827505821ce439e888725be4a9c1f387b284a30fdc1fe8401007a03cc076806704a23e4c7b68fa310ca1bac0c4873f0e820bcc7be425188020ff41fb806704a243cc92c90e684a306bc03f80d1007a03b402c885500de20540eb80d1007a03b40fa87b304aa09441f283e7252121560d7803d01da4e7a401c3f707fa10048f79259217d096e4d982fb0b0a11d43f283fd02e20fdc014801b04b6488c8f7425b88ea0fdc91384750b0a0bec1fe840122f61bac03390e703ae03444d9803d01da0fdc05e80590052200c2a985592886143c8ba84b5010a117c1d387b313da1d9c3b786130fb6096c1fa480385f60ff420089b30156006c04b8f93035e22a23f2c40107fa05c41fb80bd017200a401287e50a9e3b6c2ab857f0336510c854917920ee45d425f851d10051f9628584ff07ee0ff420080f310aa1f948e7917b07ee1d023f2d12d0fca447a42ac4ff08020ff41fb885510af019c13a90f30fca439a42ac4ff08020ff41fb8855135a45ea42ac0d3007a01bc39d92770e7213cc20083fd02e203b41fb806700b2219444388bf21ce42a41f382c11d5d11d64d980ed0b0a0bec08583f700ce01940318475080600f41fe840110aa486487791771db605dc42b88a12255215e07980bb10ad222e6db89a690ab26cc23a82fb08020ff4201810b07ee48648bb88550fca019426a80bd0172222a42ac2fb08ea100420183fd22ee48644d9810b07ee02f405c89a7097e46ac2ba8dc30fc911d617d89b30216018c23a83ff07f612ec7808855134e0fdc05e80b900ca00a400d84d507b6222e6e1857890ab0bec23a83fb07fe018c78080671dba48644d984bb0b0a042c1fb80bb1db6215445287190b26222c71a834f12b623f445f866b05de47d477448a582163d144da485587ee0bec23a83fb07fe018c7809219136612ec08584e1132a2154445ce3d0fc9215608580b9015601940318025003626940bb8213114a066c73b8ecd13d2025c752476d90be4d2a23ac9b30216019403181770b0a0bec4d983f700c6486478b83f908b23c0c44584751db62e44756885501da018c02c813925621d9c03f800324ee1db47534ead80c610ec05d80db1dd6215e756885690ab0fdc03182fb1e2e0fe478184751db626cc08580bd0172079442a8f1e9723018c033832b1dbd11d603189b30b0a03b417d8f1708b211d2445c06700c63b7c05d82c1059e3bac9d88f2288eb018c05c80ab1116087c5c880671dbe0164166832b03c611d49584b9180fe020475381bf1d9d222e03380631dbe01641c98eeb0582036c19581e325620d2c4454855935a370c6c8857c8b0b018c2c283f71dea0bec1fc8eef24b22e422c2c2fb080226cc031822507ee019c00d80270b0a47fc75490db22b20bcc88987e50b82129412682b710aa1c322c2c73b0b0a26cc17d840100ca404c07683f724ee00f405c8029004a006c1ed876d092a3e1c08991df034606648344e91a2ca454430a90f8915f01940bd465783ca12fc09d458585f6100474f42fb8cae16144d98065202203b417d88af228a035474885832292079422d80652022019c86b805906720b34195888b25613a4632b80652022019c86b832b0672240a457c9b300ca195c0318845821605ea32bc8450cae22bc2c249978e7649dc3b6c0ab0052006c04b83db03461db2457d25b23452286179873b24ee21963f28495022921160b882fa8caf0bec2c281710cad201e8b884072325195e8b6840b081245aa17dc5851366) (ReplayFast.packedGroup 6 0x4b0e1758672a583122c35b52bf8c86495a95ed2770fa54aee1a4924486af14341ab9204a5730bbc55652b58fd201440e752b387aa1712957c34f0de5359e0b88d66a55b190c3658714a5571a84a2052a988d610d2950c3bf24414a7e43187550ba136ce31c8db29f273e4c94ec2dd04d533ae2a48ceaa53318dc3148b1ea52b0efc1ca47e983961fa40e7481b8292206a947c47d23a50086010803507b533ae2a28cea937b16944de528d8aba44125b6c6290c6e2db2267c14f099d34765dd84e117593386670928d1a3933866708cff09be32ba946c4dd09c232e268ecccf09b63472943c46b24cd4a062cf86410c3549fe05c85791f9949ee3218830a4eb02ac01b486b811221aa107c20f03a203740bb52718d8a1b0c5cc526d818602c4184526b822649e40fe5267875610d2930c6431d312de63148b78a4bf017495d525ba4b6497669f862b16d1496e312863116cd2dee314863716f52c863158625164145462ac81250a0612ca7c5d151227e110c7c552598c7235da92bcd8d269548ae3248670a44f157c38a52038a8a2f428bcc50d24052de6317863716f120461d584388f47130c3d188109e3345e48c883fd1e31488e5ed837b1921486636d85ad0d6d485e2af8d1c953734bc2a38a9aa41b151464351ff8a8a34a28fed1d90dc1364e6c9901ca3c718e42d285ef0b89478636c86b6a1f3189c87c51df8a9a2a6a8e7c54d14ad47062a68a928f5320e43d485d0a3471544241805700a612c2812c6392049200e31d8802a2eb33ac2a38a709b97189c6e58d9ca2db18d43504e6988f620a61e18dc71cd220a28b2c47b1a2544de2a59136a29308440e85005a00a4be289bc543150d441632886c70e2936ee1e38dbaa1ff1c5c30086f4a1f318ac5a050f388da1a12878c5970d82476a877d3a30d1d433e9db868ea17f1b6c19f429189f20a42710c6bd1c4142362fa86eea0ef1b043715047809e027273dc3b11cf5409638b85fb0d09407e2f785e70d1222fc9c24d1589ba3452802c0c30162401280ec59f0ca218625b8c6330c6e2dc2802c3051f2d3fee3b484529fe715242a68a709fab013c04b4fbd8a9a29ea7d1c54d14a13e662fb85e69cb336ec72c4f9788da1a2a7c9c6d90bc53e0e26e8a7e9efb137468c4f7b8b32189c7b6d20d0b653dae0a784d49eb71b4c2f64f4b8db217b27a2c4df1a31264e02c899292a301644a84e77806200cc14a80c32885220605f80c11101365e2cf86c127fe39ca406c49f0d231dac414461f901a1a44349861f1026149a406c66d1b2e203473b43b387660eac2e24881852a00d4a21476d8eda2202791c48d006d3c862708cca9e3f13846664f1d83de03fc0cd4f1588da19926c9c6bf1b2620e2784c5f10b4a3c22787c6c70c921c52784c6d30bc53bae65486491945335e321865119ad113e104844e9dc3143420b4d4f8c8619446a74a9d891a1ada26bc14309ad28365068a9d123628d26f0cde11ded3b7e3138c929dbb1c742c740f781ee05f276dcc431bb630fa6e7c6271b9d18862cf86510c4130b61bb8c2c9db30ddc6254ed587864882462c8c519b5200e17f88029d9f1a846e04ecd86960ce275fc5991d6d3aee35f8e309d6f1afc8ed489f80b2227a75acd631b15261602c89849d5b1aec7564eb38c4a189c5504eaf8ca230fa756c6270b32365a753c2db0cc91de6161877890fb015c43e49438196250a43bc1f310ed20760ed881c864f035419349b5808626d2452c0d511493a96236843487cf11941f34e7d8d8e48aa393c0d50e4d37b602f8dec9ca703440fe418381aa060a4c8c6271321131636184c49bff078473e4dc78c4e371a441c213110537d62338df49bfb07b46ff4b8580822e126dac47f1b6937ce38e868e8f9b0b243e647cb81b21f2a3e3c1330f8d1f1622f87c48f870b2c3e147bb80761eea6f4c5551ca5228602b88a08fcb07c43f2425b83e2096a3fac71f0fe923fe1ab88fe9227189448941f580ba07d26f3c71923f9356e04080851be637c40418de9272e379ca058dfd0d561a8c6ad4ea18dee067c01992850182510c053453183e214c2140c7190501395e0918d649c6b011472b451b83e2146a146c2d905190ace1598e3501320084011828f1d2f030c21a40178b96005a73bc69b0a4d38d605780b1051e00d421a4db788de0b6c0624d5b8b9617b414c4c4d845a09aa4c6c50709fa26341e38986972313a4255476589f6120c3b249f189ee13524f4c635121d278e16a8270936b125c08a49b3a892000c0088ab6935b08b413749a58d6a0cfa4cbc73900e103de07b817e84c311b416d8662802f005c130468d84461a3249fc93f06ce0dac528499586ce0dac5294991878e36724c7c62f0c5218cc6ad44c589ba11ec262495b8aaa12b247ec0e70b15201e2008806918b19243218cd4917f1b6c2d285e2915b039418547af915a3c6c3d78f20915b485c8d148a9878e341a426c84d0ce514c60838530914b102c23b484981ba2122450c2ab0b822246117824c911f120c29c486583e20f8a42bc6b7075e21562d6803690631afc4c848038e3e1a2a3f2c46b1d2d1f7638b83550ddd1d0638e91f88cc300f4069806e8cbf197c06186608b0b165c6ed8649115911d616a826c87cf020403084b703c21ccc74142fb8c66476a02cc05905f611d41fb840100ca00a400d83e704ca))) (q (ReplayFast.packedGroup 6 0x2e7268dd2950aae346c9d18c9a9a37155c2a08d1b0d722ff459f83690c6e3b3a98dc0570b894c4e4a8805906f623e2941c0bf25054b367408852a53302c41824293845e0a4a94ac21124ff1c7c9984d139a2610ac6934eaf875600da5b0cb6d16c23aba93acc0f09c2307a5b0c6b90dca396c42e87f706d22d4c5a5929516c13abe6188eaf26523102906caf104b233e28e8c0ed02750c061808211048e013c38f809901c20e7a7cbc46110d93bde30a82869acf00d401886f7249e03043f6d445014d0eb61d894428603021c1d683010ab204bc25884b30d6a120c24284870646479c6b380b9249d187633d84a127190ea65c9939d25990dd677b911504ea4372180c3ad1c6a18e4335861d1b0e0c041908224860310941098375008610c42ab81a30602072c932842d075211641fc80ed08ee044493b87ec9c5b02b498d461d8c3a091c716804f0486021c3f4927501313ba625f8dee9c5b013c30e8247075a478c71a80870c72026405580ad0162037c0708e810af21a2c38491e7023a47440e580ff1a363ba426a920d17f9364e26c84d519c1346e72b936a89af1a9435884d71a352e9e1bd8b888c3b091c1d691e30b4e3e5c24786f70c3a33849b18b93274e364c9b94b93862638b230ec48f1726395c5d393770aba4d24211937526962174937861d16463004601859f0c56186230ed34b10ba49bc1c09299174618745894b93891e395c5c993791b2715749a4842306f60ddc94c8b8f1b262e327cbc2470c720eb48f18f96a41b36ac1c08b9ca2cb031416f8e5713593e5e0118033013202b406f80e11d02493c34587090246072a774c50f02ed374e774911f07fa448268dd21124fe00da3f4c5530fd1215e8ae871322c11fa624881950fd24aa429b47e98aa64d2429c8435032a484238ad31322ca33d232ec5cb157512867cb92f8875b18e49cd85ef075a1c741239394875b014404393a9052e12849de805107b6374c25093a9052e4e6c2f7863900a238d4043802900660eb43d7901f1c16196c05680df01c21a3c05387090cba33842bd9349249e1fa41908d1b18bd197636c84d310ae133418e831f062621da250d3a9052e4e6c2d285ef0c720144043865d0ab20f3c25384a11c1602ac05680b101c21a24347863f0e02499c3f48181270600dc9c881950d6e26f436c936b241a4db438a53bd879e382c0558243023d4ed68f3939127694ea69d48247273617bc71a87af16954ea69cd85ef0c720144043865d079e12841238e0b015603843478701272226f49b58b3ea70700c4118924f10ae4e0c9d453bb8db64e2435b53b797262e9a32ed39b0b4a17bc28786d9276e0ad407083050cba0b542f253b7a736143c36c85a50bde090c72b86890cba09ac2f453958d1e43bc9ca53b5823a0c8a9d9c37717014ec601e8070a75b18dc15453ab83ae27b221bcac1086d4dde9b99376a753120c9a453a7a6c64e8e1bb8c44a74331e41bb8c22983b30741bb8c6ca7370144123830d27354e7636e8a9ca7371704123868900a23a0404c5399823a00da9c8c315062e00da9c7c6b91cb54e2618c9388a71b19ec053870ca71707cc0be4d978d72365a9c1c57309064e0a9c4c31b006d2b061bd838115814e1e16e826ca10b44341b19084a70715cc2a98537032615ec2378688974f301c1c08ba6a6f715749a4537990620ddc757537790624dd69bb838126e94dde5d1865117414dd6601865118014dce9a5885b06ee0dec43d8b8f220a2e32757ceaf18814dc6389915aa6df3bec88c827521c14db61c08bfc823f15648de8037023e12b26c3c5571b0d080e0e881cf0406493a9b5c37b06ee2e22925c6dd249536ae6d5850ea6cb0ddc9d65363993631bc2708c5ea6c3084c2c5535f89c2302a68dd115071e427a666ccfd1a36136c666535d81aa26ce03089b2838f1c8c0e3870c97270dec1bb8b92a6b72e5c9aac38117ed4d4e1bd8be2924701644a8837712451c565cc8715173537262ab8dc8a6a303ec07e86b6a49b1afc926534d83da15ea9a4c5530a3d39361a7833a9bb339346ec534785ae0c2a733c6b909ba399a9a2c62f1c611db63b68e98a6871c742ab9320a67707dc2c95339a672138426e8cbca67332cc26f8ce4a66f316426f8c6aa66b19540bb53338b3227e2997c65503954ca621591a8a64f166430c53258c8636343724d9b8a12366a990c2130b254bf632192fca5c74b8c154524d8d921b2c5e74d899b120a926bac6d30e32141c92647158d92157c23f8d750e294c6e058857ca63315142a48cf4a62b403c3759020a62711f423f8ce8a623152467b530d8ab212b2985c59f0c354c1e36c86b710ab16ac42a5219a43200da982c0350499215e36c88569c2f189c70b47e18c221f828f0c48b0b564782980c48b1395476639b86e485e70afc179435f84ea0d7a70bc6e123b2385a97fc8231c2d4bf631382ef109a385a97bc37b17a14bd62a28af88a7f143429f52f3811a503a978c7a11bb54bbe3008356a11b1c5c36b834921194ba6029820c89eb13d437952e78b32186a972c2a725c71dfc41552e18b3e1b3c32092dd84b2174296ac46b0ae94b4e627881390261862249c03509252dc63148b709ef71aec7bd46918d2216e2968c2dd046d4b3e058857aa59b122c8f352cb85da0bac56952c985de2cda963c2ed05d62b5a962c3512679) (q (ReplayFast.packedGroup 6 0x4a229cac5d90d6d03ce2e080f2a71b0e9c22f83f0a70700ec0385379810602047a8537788ba119c7ca53758e32164a9b6c0d903f94d7611a82d904d54d4e106934986260d14029832288931124154427185ba09c2950c719254113d636a84f4a6874e4401b81190645476623d84dd23b11ed618987b4a5df04ac28184aea51b04bc922522b825e370a869c649121e208c4f7c84b13dd434661e838117b917462e892569f9b0c4c19d4f0f849e0cea767c48d09a5244e1a292448c37151c2e7c36b0d4110fe35c836b0a9a3b3a12ec6430d7e1ae42cf934b0eda222c42e886303ce49bc3aa87351226186c2e7922b00c209741ac843f1d9d0e7e321839f05c2495a128c2ff04a1396e35c854d06de396a776c0571d5d1ed61a387b48ceb137433a86e49d9b172c8a54e8983d20662741c0db0c2a0b2c22b8081274a4bac1b182889a1b119474149d388b212ec74149cf88be0e9c1f749cd81de07540c649c983b6394a4e3c0ff04b5269e01e8d0c827f079409f488f8aa2223a2eac2590ba9262e19590dc92cb49cc13348ef86ee23ba499c06700ca3b32481c59705f523062818dc28e6f0ff48bd45e787a236ca217cd850dc5095e25c84bb233d02e646080b913a6415412b896506f6240a12bc2570172274c02c92ef13150d0e39b86e0817301644c58257017217f44e38633068643c44e440bd8c761c7c17f8686817324cc1a189c90d821b8c42d887b134e273421780bd017215e424485e71726240a4e6c059131601944f849a79f9a4a344e649338686272436086e310b621ec05e80bb00ca269c4e686690ca2441482084bf23410d0e1a182568ceb21743fb8f62868701644c585f70cea019c03286db13961acc1a1487f8db63a2212bc257017a02ec33245d185c20e6a230c87f1046376a12bc25700ce019449983811d9a240a12ec6490d821894489859f0c3648ac92b84610ba2088c12e488b85d618c492b46759206179e1c0893284bb036c1794257939e2594177825700ce179c02c898b0be6271c31685f913a6495c32189cc84af273c4b282ef015602ec18589c921a2434c12b825d13a6182436083f70dc6218c42d873510f619d2375c3d10f4d19d603280631e1e1924894900d1dda19d40f184bf08ca4d7212ec2ef21a2019412e855d0c9244a488d900d097e1bac44550d39392273c4b282ef015602ec18580670c92434a868c067226a449c2e590d0a64f18e41e888d4889f1c6c22745858d8e1612393c4590e4d4a8636a92a09f2f15747cb52e78c4e4c9a8bac62725cd44de89b91749b3b189c6ce48838e32220a5c2c0cb170912a62a784a88f4f15443d351cd8dae4732958c05d25611f8e39087e2871707641c54f2580ba3c9299ec1d723a12ade203803f00e11ece393840124261ecc00a8005156d37be0408deea66f012491e516d8d7645b2989c6bb0d414b062a28644a54313c437652498a924a82908c05507b5469e0a683170645459627f895aa19f0b5c6f25005a19e1a12790cf2119f53f6e9c4939c9b0f1a9c35481089a3b037404c4d1b8b4e0f3c2e24779819a1de25b0cc630ca2319254ec6b30d4a0cf24f0c47d093d272e36d85e8924734745f14029848e00a243cd2171a5d1f9624583b48cf71b74960461d84964ed208fc313139500a601484d91a3618e430e812f095a1ab46c3811f00b2262a30ec02909b24a5430e934326c6395c9a9461d805213649a18029252a4d8c1bb927485430a0c150460da66e13742708c5a895315ac25444d780f605da014c63900521c7494a8d870dee401431c80a71b0d0c06092890a805300a494a84d7023f346c097886b0c1a121418081d107ae090c9da8171023d183624284b1090e479a242c3cf090a12c226bc95100b20dec72b88f885bf1b6454e4029a52a00a472b93b6839b152467f40298602346c26b80290486092c94a892305be183418b831f10d6073c0e681d08c1b048c01483011a3621e426b824b04864a5449182df10d6073c0e881cd243e3ea48d38443230107360f481cd0aba20c431f868885bf18e44f585a7242100a601492950bde346c18082df062e0c7c189886b039e07449bb931303d215740e642df82460c0468d88790c7200a494a85ef271a21ac0e781d103d2395c121824b26ee157498981cd00661fa46758b60839b493c8f3848f269100a62f784d71a360c0431c824b04860a4c908802900660734357831f063a1c340e781d10cf61f940f48857249e143c21989e105bd07361808d1b252a092c1219211076200cc01485bb011a17bc26b863910f2183437b84330e1a19ec30e855d0fca4ddc0e683a92699187629c81930526187405791648c3b14e40c98fda8c1b187497c80c108d61832908c439086a4db49084eaf811a3aba7edc0c513c3048c924460d90ae493c306487982463f6c99e42df90f2122425489e1032626b416f80c4a5330dec1bb8b1089af346c94a83010c7236ac94c80a70e1a1a0c26b867f203d135e941937525f6365405393731b56135c01985a7249e4d242ae857b17264dda9bac123039d135e125824323ce0f6c3f485c50af2135a97dc0a9016a0c1226bc2430a26092c26b850f0f5e395c9b58c5ea53318e494c92faa6e702ac05d8304a6db04740ca81cea5f710d42d389eaa53318e434192fb0e1936ae061929893c336ac4f05329a6da) (ReplayFast.packedGroup 6 0x199e2e386669a73513479682051e4e0b340e981ef1e52020479d81eb1e5603640f98f3f00be4f6c74d8401286219ac22c92df25ae030405f8d38a7b7081479393db02be051aa0ec3f91065051e79d82051e4e07ac0f98f3f1e7a162c1ff84b7028e32e29edcf3b08b2081479381ef1e5202040e9944d1e5a017c0f58f2b01b20b3496f92d703e63cfc06080bf07ee50c4335945d1e7a12dc69cc3f31bea171ca0e42059e761164a268f2d03a6081479580d927b612fc79f81f11e5234e4166832b289d517620a8f40a7b73cec1028f2b08b203643d98e9b27b65022102cf3b08b25134796940f03d207b474d8f291e7e035425f8204a7b73cec22c944d1e5a12ec9ed8f2b281e07a474d8f2901aa08129edc4bb1e760ffc22c944d1e5a017c0e980d928ba1dbc95b87db0e5a1cbc3c383ef1bea3c1c27184e526da0804008862f0a920dbc96f82c127b55176a268f2d06564ecaa2dcf171d35516606b80d328af3caca078e9aa8ab12ec79b54538ede1f6c1f95433a86609b2a28c4671e6d513e04092b0a89b02fca25cd65189951261558308a88f0c941355441897604e479e81d702e23caaa1fc46b1e7d50f60f19426a8770ddc6085439874a036422c80610fde1cb496b83f10b8e38547978083059607643ac5437874e0fc2398c5c71e760b64797808305aa3cc416e8f4300ba0af406180bf01b611743378759274a1cc494b86590c2a1c4c79c8f3f0afa14442998f291a720d8c0c8482583c60174195800f25be4c0c987801304cd003e006800f1049081e1c7874d0f064d041038325066217347938f2925624f3c075942aa86b12d425f9414a86717747a0543188b647c2a17c08d1e723d0479d8d8f1e6d50b62e386670cfa3d02a11c06301ca03129fecf3f27fa12dca118f3ca857068c0cc53fd9e7e4ff49499421018e0fbc00880091e6601c4198873d1bda3cb2a14c1d905861d32a13c08305924b7aa12c1591e65508e0b08f32a8433cec22c8f36a83f3ccc1988f2c93b30ebc4ec540783c61cca6c7d41901b2018422b80851b1e3cc411a940703b24b7a332c46f0cc9363e44c8d8ea83b199c7a15407a80e075c78b8f26a80f08d4030808508ae03643a687eb074e4b5c1f885c7280e036479e8f071b1e19ac3378413124a3d0ca0dc0af0162199a11ac2bd057e0b041628f2f1e5a08d47a1541987fe5022a0bc15b1e7950560a68f26a3eb47d4799541387263cca43ec40107fe3a6c0b78f3c90874ffc796822d01b6210c96b872b08ce018443e85c71c2a3cbc70181e31e4e09bca08c3311e6521f643e87b09d1b0b4c746540f82da3ccaa05cf3b27ff172c23380db0cde005c74d8f3302e63cf478383ff0fde4b5c1f883f307460e9c25b93fea8133cf4a03c1731e65005e06d82cf04ea100400b54058cde036c22c940523e60fc2a02c3a32551500e0ef8f2890fb0e9c79c83a51e6a0e8c7a087131e7e4e8c297887ca803385479753ff9e724aa479f53fd9e664fe60ae81611d36100c79e51c983b247229b5c0d1239305647954f538e263cfa78bc15d1e65175e2ed85d69e073c5c8e48f029e2f0fe41fe8f169cab3d4c72a4ba197422e7c1c08bfe97430dec1bb8b8a8e8b2e841bd8744a5334a64589838116454ca69b59328a79f03440fd53b383ae12ec09e4f0788b20ffc23b4e6781da4ac2703c0d5081611dc70380709b3727b47928b8d802a0fba296c1f10a5a4a122bcc5791c5e031251dc37b2765285631b82a693570dbc1b38a3a933306c4488497986ee2b0a3a5c36d06de28523a2c3771719062e07887490e8a1d2c95b80f50e2217249e7818a92c310041fc8f06924b012c03d48df8a564e8a455c377124922762ab82131b350be644e88de854b0be415248a78d86399a451c99909ba26aa254c60f1146022426e88a7095222aa490c47b09ba126a44ec89d12f2258449082831ea30234043808b011202447ba8f51085606144a3477d8e3a1df29fbc3d1172126de2aa84fb1b3d23de2a289b6902713ec4ad4521885618a4409852089eb0d5427a48f191ee23c29fac6f70a9e1c329f9c6a90d66178a7aec2831299148e23f85229d3b3a747ae53f18a9e14da9f7c1a703f94fb696b83f0a77f1f6c9df4515816e02d433285150cd14fae321888aa7d318ec6bb53e78c52153435053e3a3fa36729f0ca570a8e321a9efc54d14854f762a28d2aa7b71ae434f53d985fe2d529ebc62d0ce537462778dd0a7ab1e0400c52078a66481a6b6cd6d139d4f4e0f191d0a7a3165c3f953cd81aa2ada9e5d0cf0d094f2671a8176a5bb1b3c96e468784e2278c34343b3876610d2294c3490a510a869a88036813b0da4150404d809a02727edcfdb006d433e23790ce9cb30efc2a486331cb1425606a80d121294f1e02d80d3057e1e9291fc6dd247d49ae07681d724d54f062a78557033534760228d1ca77b1fb41d580a69b8f371c27091fc92d311fc4b44f53a7824ef47a953c58cfa098207ec0f901fa14e29e1c55909612e462408b90a78306bc7a9505b8106020482d4ba198020e045d0401788ce005a9dfc1d901b21d627e0c2db05293ede35e854b0d4130b66168c829ebb3cdc7e081a71f6d3d4e7ae81a51ea54ef60d49044885f10bc33b53b581e204ea9d4c46b0a6639fa9d3c75f022d4e8e2358e7e846b08d42ee826ca73b1b7c305539b8586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94a308f37281e21f474d800f026f1f6c3a18074801f3cdc43e81911e86003c79f813708de01cc7948033139e04fe09f8f38804b06447a1818f1e5a003c79f8025005603fc795940f219e3a6c13a8f3081ff0fd41459461026e03fc793943301d64eaa0c8c13701fe3c9c0c78f2d28c250cc0c88f3687eb04dc0c78f2d1e6e03fc793943328c20fd40c88f4287eb04dc0c78f2d01fe3c9ca1980eb05b63cbc0f1832b125506462e58824826f518479b80ff1e4e12ec79e84b5031e3cb40078f3f00e63ca4075819103ae04dc795940f0b060fd474d82731e863ce42e583a71e761ec43eb921328823cca0c8c0ff1e4e12d40c78f2d0656064407f8f27286603ac958800f1e7e01cc7948025005603cc0428f3908d614cc71680c48323003c79f80731e5203cc0618191010a3ce42ebc5330af9064607f81911e4d063e2eb800f1e7e0b6479782dd1e86020ca1982d51e62516407f8f2700ba078c3ac818f0e62030c07580f30f8227b2398c0731e523cdc28885330f8a3ce22ebc0731e52041c019801f004a00ac0188d9904d609b49dd85d91e810fd62378dfc84e711ac903426f88d604fe2999442801f518479b80eb01fe3c9c137813f256e003c79681e5097e0174a199303284e3cbc16c828a84df003c796832501fe3c9c0f2855d00e63ca4083803104de09ac7e98730801f03fc793832b1e6e09cc7a185cb01fe3c9c0f284bf286603aca30800f260509ce1398f3101fe3c9c0f28f37097e50cc07582d728c227b4145c0310106517a139c0ff1e4e079479b84bf286603aca2c940b1e8627b401880831f823cba12fc4651dd101ce0398f2d01fe3c9c0ee80811e6e50cc07594611e76116419592b08303503479c4073806201cc0c0945908ea3cc20c0c18100e609cc018828b04bd09ce79b80ff004a00ac01880f308aa119c2328f431e7e0b7413980c506360424248848d1c5901cea3085c71e8217740398f371e86119c12fc0ff1e4e02040ee819181d650cc95840739e6e3d0c23380ff1e4e0774040805d286603ac019803101e60c942eb8f3128b209ac9ae93a50eb2030c79792970fb60d8c0c8851128863ce41d38dff07ea1f0479f400780e6001c12f45d785aa00c4a23428b864a09ba07fcf370bae03fc7a182d71e620b74796828b28b2500c799815d1d364fe40ac80751e561cfc1c7871104010a2e13a945a81ff0a2c2eb93951e620b54796805f01fe3ca4a018081286651449d28f171e664dac74d428b81fe3ca42eb93951e620b4c797836305aa3cb41119403018650cc075803325d64a5c14581910c2a1444a218f38a72b502c79680310202040c6cc8f411e660cc413785df2729502ea058f36a80703fca0145d781fe3ca4075803128ba515c3bb85d708de11b4a318f3e8baf517408181011b3251942eb8f40a8cb19a4a2e54639e7237fc1b1945ea8af518407f8f2903be515c796805f010250cca1087a4a8bb5174a30c6671e75517e14a8f2ea8bb3d0ca288f371e66515c79685cb00be03fc79480812866077c96f873d25ae05749fc81471d35515ea08803104d550cea1982d11e85506620094191d3550ce10282bd006250caa1cc1db286150060f1805d0cce50e4a2b87390e7a4a4c9538139002a3cdc22c87b1284e171ca0054578cce513e03884011e6d50e60f18009000a04e43b78e0f0fb6171c3d88f36a7db117416892dea5b7017c79780830e721d348facf331a73078c8e48f269353119c2e583f0870b3cdc1fb83850b963cb4a1c87298c921f2a1c2c1db03ee157479b83a508b20fdc33380f307e21f5c96b87290fde1f2c7a084151e7a162c25b85690c9e14441c283e713523ca493484d48cbb3cd479b83a508b2018404683f70cce03cc2358d391e86197479591f500c603947368e711e5a3cbc2e581d927da509a8fac08d1a723d0c79b8f351d3647d42e392daa3eb11643338aba8cbb3cdc22c8f350cce03cca0780e71d3639b432e8f2c9a7311ac79b8f3501e60b5ca11841b0cfa34e48fa8f2a9a7319f4079846b05ae508c74d84590cce34e42e38aba9a731164030866704c23cbc04181d9059234e24cec0d100e11e4e0f384670596020c4ce879325b7172ca27479381060b2c23380610cce1d643ed874d0e7210043c9499d80c2199c3ac87db0e9a1ce420085c70f271e4c3d843858cce0184a0788991e563cd40ed83f925b50a2616a8309052e11ac4ce8f39281a1f4c97582ab1e5e0b2c30a8183070a0a2277bc2cb1ded26762e3899d289f383c796499d8b8e172c4ce8f429e4b3c941f7544d8976366a9edc0f3057a0b14a118f3081e703cc79b4d39a5be1cf455b466781aa0364a2b4205859a3cb2079cf3b289a3cb402f81d3018202fc22c82051e4e07bc0f981eb1e523cfc79582cd0102036496f92d727b63a6c20094310cd634e407984b71e7a513c7a1866707e20e947a0840f1e69513e79d93db1d361004a268f2d00be081479381eb1e56036422c81ef1e5202040e982cd25be1cf496b85cb028f01c400483f081e7513479682051e4e0b340e981ef1e52020479d81eb1e5603640f98f3f00be4f6c74d8401286219ac22c92df25ae051c07985cb289e3d0a079c3f1074a3ccc7a080f31e69513e79d82051e4e07ac79580d903de3ca404081d3289a3cb402f82cd03e63cfc9ed8e9b080250c433580c1017e) (q (ReplayFast.packedGroup 6 0x8b47964147800e031c09b8e9b002e3c9c0f180250bd63cb2012c00f004903ce057826a8037001c05781371d3609d41358f2c801f006c0078f2c804f160c139400f801e020479480851e72020c7978007016236647a08e151e66176436d832f0d6e14d41d6400f802e3c9c0f18007018e02bc09b8e9b00b64b7c96b8f3b001e3cd47008f370b8e00e2007c007015602a40078d991e660cbc199822d13b1006e19280171e4e078c00380c7026e3a6c02d85eb04ea3d047988f3b000b006c3a692b10e720014a27401b800e3cec00b8f27018e04dc74d8083001a3cbc09c88a124263cd439f8ab6802f006c0a48017004e3cb200bcf3701e64a4c003801701ce3cac79d801b096a031c09b8e9b001e100422c8df5139e0fcc7a18f390b8e3d049e28f2f058e26cc0ed91c90e6103ce00d8007026e3a6c00b80f31e5a0fd436c87391e76031c05580a9001e366455b8f35270a08b419a89d881e71ce400380171e76006c25a80c7026e3a6c7a08f3302c23cf42058ab71e6a228479782c71e6e116469c89b2802f04dc00b8006804f006c0a48025800e02bc626401b801e03cc0a6941f00363cc479b800f01e6053400380c7016204dc74d82751e7603a4200821b00ea1ce42bd93fc8037001c79b800f01e60534a108325016202bc00d8f2d004a172ca168f42804b001c06381371d36039c79581d900b62aec79a8f411142051c797401b801e03cca08814c802f509407440079e6e3cec00d80251e5a0b0409b8e9b04ea51640798017000e100422c8f43004e3cbc04582db018a019479381e3110e016c9914027804a3cb40418459026e3a6c200801b058209d4a2c805b23ea4c8a012c01b026e3a6c01382bd05ba0b647a18f2f1e7611743378f370802210c01285c70cb21c4c30a8f3f280a3ce2012c1371d36006ca2c8027057a0b747a182d91e5e3cec79b845d010626b40128f2b1e6605c40c8413f863a2762013cf3b1e82006c09b8e9b01e6366479b8e010b8e17742ef85d91e860b147998c4d06620cbc79387130d6e078c79f81831e7211ac29792f280373cc40c08f37046a03cc79d801b1e72009c797808b1ce239b479680651e4e04dc74d81e3059a060a013cf37046a04dc74d8f3b00363ce409f80271e5904fe79b8235026e3a6c79d801b1e7250343e98dbf03023d04079813f1cda3d0c04482cb0c2a1f147948183030e251a013c2c723ea060a00dcf371e76116409b8e9b0802199c0c082351e82016c00780f3011a39b4796801b004e081c79783851e663d0c69c942725ae4c3c1f987c3096a0c941959414840f03cc28b8e70804f0604079808d1cda3cb479b8235004e3d0c16b80c500ca3c9c1038ea71e5d081e22c81371d36199c02d8f331a720cac0a3d427261e1a32013c459026e3a6c2008667046a016c1678f3307263cac0ec80271e5e4b6ca1392d7028d009e169944880370604079808d1cda3cb479b82351e8219f4799820705fe0bf4013801b00ca0934793832b203e0d1448642079e8219f47a18f3b0d021a0c6cc870d026e3a6c7468f2f0f263cfc22c8667046a237c55d8f3483033cdc11a8f41026e3a6c061845503020e141858f431e7619ac1038f3908d63cfc3c98e8d1e5d081e09b8e9b0802199c8f9940c8303197422a8235026e3a6c1448f2d28263cac0688f3b040e3d0c237846d03023cfc79c92d7010a37b2103c1371d360b3c79982ab1e5e34e43c98183040d060609b8e9b08da060479d42898cba0bfc7a08e0f0bba3d0c1448f3a8f7b17041ec4289826e3a6c1448f3f0f263cbc145935c8cbb08d40618f4110a20c247a18f3b1b5619742e68f2c8cbb04dc74d82cf1e660e4c79581d903063ce42358f528b9b383c9c285ef26a50e1633e9346846b08d47968f410b9a19f41c245cd9e6e08d479685c70b96197c7a143859e86172c79b42358b8e383a09bc1371e8108a616292de840f50fc79c41379e6e04dc79882351e2e3c9c79d940f1e56199ca04807388b2075c1ff84bb00e600446cd407387fe01ca09bd40f1e5650bc09b8f43040e3cca09bcf3b281e3cac07981371e6e363c79c420791323cd4a078f2b285e0e140b982291e6e3cec79e8405096a1174333940f1e563c5c79381d71b1e0e94792820709a90e1644c8f351e76503c7958f37070a363c79f865d1e7108a644c8f351e2e3c9c0b98f3d28aa3cec79e8405281e3cac22e86671e2e3c9c0eb8cb90b163cdc6c783a51e4a081e79c846b27b504de23682d7284501ce0eb84bb1e4900e622c83f91001001e79b8f2d0582018433384550162003c07993ff1e8611b42378f391e7e02141d3941900724d043a692df24e61ce496b8f4107de50d425b83251e7a001c4378e9a8073076c0f28f2b1e4e503c0398e9b026e273a012cf33004a3cc41148f3a804b0b2404181d901a20c94033805b001e03cc7998207045a173401c80710f7a3cd402b80248073019c0078039007e3cd4012ceaf004917361c785cc8f7b0ff479b45cd801e03cc39c873f0f7a1c442e693cf28563ca21fac3f513c51cc643b8f3e87eb3cec145cf3304530c9419894011e4d064679e8403135a0cc479384bb03c6366a0c7c1d9045104fe16e85dd1c6503fe16e85dd1c0101ce25b9416804b3ce422f8f36801f00cc79b80731e52003c22a846508be04fc79f400f9e76003c07f8f2a801f) (ReplayFast.packedGroup 6 0x1cfc3af87490eb6016c1919245037e3e1c03f80c91e4e024c14b806f128e444c89d9393270a0ee487b8e3721b527ce922830f00ca3f3c83480ef010200f402d8323062e08c40d181110eb627cc06380c901a63e1c889804f056a003c9c9803721b643dc1d18e3693e73f3c01e81a320d203bc08881890e7e0c8c038806b1d52251e1188057049a17048ac475d9dea3f3c80980ed0eb9073e4e79144822f0c8c18b8117039e251c7e78f87008208c435981a301da2e1484e81d10196075c2a9806f24fa27cc889838d25052e16044804900c6068c12683d5042236cc03783072225073e08b8f87064608c47e781c9039e055c3858709202601240d1824d042201bc8899229060e17f487741179f0e068c7e78b85022e07240ab9012970b3e1c7e781a3022e251e80981570cc33a1478441178a26444c037c0ed019a0104088875b0ebe4a9c3a48093053643dc146888d21b501ae9228323062e0fdc11f824500d612541238fcf022e3bd40af9155092e01ba08bc323048a491418b83f7047e01ac24a8247228a0ff4037c3d9227501ae7e7829707ee251c77a803d00d6045c08a81a301da03bc80989bb20d101ae14b83f7128e3bd401e875f03121d2439f806f213a01ac7c380c90126068c0d48e8920d101ae14b83f7128e3bd415782b521ee444c035866080df062439f875f0e920a5c1fb89471dea00f40688b8500de3e1c15782b521ee01ac88949479c6a3cec7c3909d170a06bc02093a70e9101ae02c806b04ea456486d827122b6451420183fd08ce455489d8eaf229e18544a381df03ce078c83491572026132c32a494781a6016c15f8f2d128e062400981149ec3020c15f92de9ea71c2c38393209e87020c03f8f729e8303440648f608b6f0db431a82e90b6d219629888650a5a12b279fc1f108d64944019944496eb18cc31b8b7493f3165c4fc4f3d8d7618b42e7484f909e217279dc0e3044d3ce63148d089e6f189c75d44d38dba134a0acc1590b193cd612092b29e67180c84244d38512134a3b0c76106ee0e04515446388c64c0a427c7f7109d3b7e637854b14ad302e359831b2565179676f8c9685930b3416490ca847b1acc35486af0d6a08f49cb8fc10bc9147e28f8536898711fc2af84c292d30ddc60547a388fe1e8c4b44f31823604a401b4ec183aa3b026ddc6331b75233636388cc9e5f1b643d4481b807e206a039c0d900e53c1e06c8f06813b18ac04e49698a8a25a2796c083278d1fa601887e88ef3077c3bc4e598a0639626fec71b1bf916ae1a785aa9e571164a0e44998db21262794c0d321293c9e06493829a1b12dc68649cd834a27320f4c1bd03d13c5e03f93789e1307bc9344f0380c64cda087c6bd021d0e2e06b838a8fd3007c3f44f0181be2faa1eec0df07b90a2e299828a9dd3014c91e4ec181964fba753c1dd2769269635389a49b3f367c781840307fe0fec7804d9fa31e367c20484051e19367e8b5840b1dfd08a60958228925718cc35044eb8a06367a11cc4eb125608e274dc6d509d61bb2368c6d107d2165c12c85d29d1b17ec8cb4e718da63c2474382dd189939b62fc89069cb304a41e984ae85231c5c14845d58da20fa42ea4d798d7a35e2719c3cb0955384e27f92349b1b363437146eb89f61baa6ddc5491b7537fe3188eba9bfb1b4c9164df58c92165c96e472b86de191232cc72b0cb137b627984d49bc709648764dbf89c239626ccc5f922f108d638f82349b2318949924d61a1fa3e3c14d911a9abb35746af86511ac1357632186491ab9363e03f805b01923b0269cc6270c6a2d125b1c34726862ade0939244919b167c4664a1186e202442a691d70551178e17585e293c74f2c347494781064c5a267c4cf0b1924ae2408d9102a6134a1d4c31307512436091817e914309642c24887a5d2491243ec651261521861a784f91c510d0e23d86c306851ece22c87b28cff075c0fe46798cfe19e438642718bba09c2426c84d14260d9c508484d86da0da451c484386e20dbc59f483186e20dac59a451f8332067c0f8851e8f23015441740a581be026a051c4e3100a1e44949878707de029405181fc8fa71f4c39d83ef014601c2412c497022d206e20489c9261226723e6d36d24f22022142c223050a1f32103c283040d2006189811f24311fb638b8238833703e40cd47c5a16e110c7b241e981f207a40cd47c38922123c8f347c1a7221fb435b47a989ee134a3c9c5ed0c7e20c2398d36517311a0e31b863316c5199e2368e7e8cbb47f42dc45eb8062007c12645e38c62192442689e88b6f4b8c2d945ab8a1a1b5c37945358dc64dfc13c4517878e16da24cc5ab0bc50fd6189881a872743ec1b1906e870b0c4c2d283a8866b0c4c1a2839b073a384c19d433384361642198c36f06ce2902197c08d08d6378a16cc70707350b4e36d833c851707c496a42898d4e1ad419e4273a03a167c3d4423585fe0e6a114c4ed1b21081e3129280840b0f4425786b11b6506461c08c1e830f0edc2dc418189ba11ec1e385490931051e1b6916c826f116c0f3874c804b035c114401b8e12074200bc0d910c1003e16a938512260c12003c0511d5d00160028205000a04dc74d82c31e623cec1459384800b508400b8f27000e031c09b8e9b00b6078c0078f311e760094796832b000a3d02007c00f026e3a6c0a382750036))) (q (ReplayFast.packedGroup 6 0x12220fac0d9207a443c8cd91a903b2017404184590e6650da0c5c0732251024e2c893f10af9003e0fb82ab2062420c07681a5001e3e7c264912b071e035c0fd87870f0a4adc94b81f510760c949ae9108801f069406580410642062c049838f052e003c89542f7961e2acc1768ade84370bdc10d903502ba4562264c2b5001d0c860d280ef0196010493e421b84361324190444588de15f2190c21b1aca0c841fb821b05ee11144d685350c234fcc19145798cde0a1a29ac9ad0b8e08b413582bd08b201840b6815d1fee40bc268c085277e50da190c22d07560c8474b826a89930b74a254445a05205748a5443388ba4fea17bc21b08220fdc11682f706424d749c2826b135a0b7421990b302da452a219c5c700ba132422c844509a212ec1f992d727a63f1c2198fca89a3430c0b6915e888b11643b792b70fb6111425d83f289933f7c8d691b309764f4c2339452888b0174898910d0867036ca1e42f78822111419080d903ae0174116935d270a09ac05782bd05ba10cc2649199221a46dc22c8083071e19bc17b82970536382c7d444c981b2075c02e807322064684041838f08ba4a2c8fb444583ae086c208822d1fbe46b48c980ed09760c849ae938504d6442c89682bd05ba020c06b89ed08ce46ca190cd6504370464222821b02ce0c8409982d386260cf210dc445009216ac0b38063045a3bb4169832103ae017419284110d521b6c10d8e1504da4e1c05a80bf057a1a241ea820d052e048c42483e322b23c5c21984c908b201cc799838a89934684881918b1d0641f2219c433224d0c860a8832120311116169816308220fdc116824f00d2018c9ae938504d626b40a891c7057a0b740b383991b323cbc2229041206a40a48058fff08ba036433780610913076404191f0888b452c21983b90976457a219d12d00e644c21dcc38f15aa3214938853485a7058c0b390a28437383c0a882d282b3153c38c848905021b542b5815909a103a610d80e8850f47146aa422384460b1c143435f80e6418a155c1e303be07647f242a183521d82146c08b1b6d0a1625c8ea683df2eb45ef83e9178d073e222843d0c31045e2708b4a81e703cc03d411180c6011c15040e78a9a152453140cda2ce3b34870406f8a923ef2035c041019a0a6c088405f9f9e01bc07389bb20d201949228323061e08c418b806b22264da49c993851f0e43dc86d80410352088c02f8117074600dc02b913b074a45120c9c0bf015a07ac4349282822f03bc04087e0822303bc0d487de80d73f3c03780e7137641a407780810586077c03581931f0e01040d480cd0ef243dc1468ddf21b60b6c02f915b02221d6c3a68467228901ae03780e71f9e01ac4dd906903be0b8407781171dea055c84e8399034a035c1c78a3924fa0d8c02090f7055e3e1a08bc0ef007a034c3df8071213a1cec93b8111035207247c340e780de045c07381c981be3f52073cfcf1f0e010408b901301da01bc073829706460c5c74490690352072488980cd0fbd072608b806f01ce0c8c18b8e8920d2491414b901305564e1487b828521b5039e7e78f870082045c80980ed00de072488980e7001e436c446876724ee073c08841c99f9e3e1c020901303920a346ef90db017e0cac0f79069035203b440a85c883df01bc4a0832283933e1c7e7811700de43dc0e481cf835241a474481050645072614d80cd1f9e010480980ed0fbd064e037804f06be025208bcfcf202642740379245022e3e1c0e79155077205d208bc041035e0722037cfcf03464914037909d0326404c08b8f87008207260658610822f064c08b806f077205e20c9c06f0326070e33081c8832701bc84e81d90646045c35a86a9248a0d7c71a815f032641a40e587090aae0e7468e82af056a43dc8898363071e2ff20c9c3f700c63c240f78655038612d48a284cd00c215ac29985710af2453c15e8085139e117c96b8d1d25be0ad406b9112822f0c8c18b823100de427492281a31f9e3bd401e80d103b2045c308901313e60c3c784855303a2013c1af9391010e070c784887722ae19548a28465096a427477a80d1032613247768433227603141fe82bd136518460ec80ed022249f43ad838f254e444c446938521b5045e7e78ef5007a019402c861080df045c037435f9f9e397405780e101be0374889909d1dea00f43a481a3248a0c8c35a86a9046e0d7c86d474981be42747e780dd1dea00f40709113018e1d7480989bb20d203bc0d281d50e911d7606f909d1f9e037477a803d01c2444c06380ad03ae3f3c0768323128241a40d28749871e49f2308cef5034601bc3ae80d121390ee606e886f22b109fe0d18848839f212426c81331089045e7e781a3248a0c8c0ab901302de03b48aa81cf1f0e045c020829702221d6c3af92a70e92024c05091d1097645120e7c16f22aa055c80980ed00ba038c11383f7062e08c402481a300c6021c0df803720d20e8c68e82af21ee073c89d8eed229e451425d89cf242a3a9a0e7c081008626d43ad80f50c220ee411190da80df3bd40378fcf007a0c8c18b8231248a068c03289f30caa06fc0ad84b51f0e45547558f270e721cec9499277104a44ec77681cf229d01be7e78ef5007a49140d1901301da01bc08890690eb64a9c07a83b904fe436a1dcd35d107643da037cfcf007a068c07681110312) (q (ReplayFast.packedGroup 6 0x12640b1806b0266086c024822d08ea26b470a826d270e02d405f80c30512134c8ad818b22c2036c192816701260aac07c924f0a66431c039919e8557036c09982ab0a6a178422c914c8bc3017495892df01e24adc83f93b3209514d6041808120b9024e0b38133153a0c9403183b503f600dc07580f90556024c958857b0bc1062e0c5913288e30e8c19285c708e2047c32c8534833702248ea875d03351a2606c90928cf702243ae819e8c23514c09d45e18106020482c402580ba119c25d8833004a42a21afd06106be410a266c21b0932105a264c7db1a1912660b4800e87e7119c1f9400f801e1f7a244c2e905de2df220ac6bb0d7a34121dcc57526b90d8e041807f010a3dd216ec63b1be50ae627d825f8aaa12ca12bc06b026615d20b9d1bd096105761d28688801f086c007815d02e6105a007cd65001d071e33d8fda801f05741168049063a17742ec85f70bf2177c0b6806b0266086c127806900c64e14135925509a202d406182bd0af206543ae857d0b22071c007825f0572062c12b80db05ba0ee485a42dd80e611646f7904a8317062c84c42b9850e19bc1b184bb0972449212fc25f097612e48c8425f84be1d9c93b82b901da26d488f83b921510ae67e483b91f85097e9e98ea71f75071e399924e801f17742ef815d24aa08b413580c300c601240358133016a15e418e85d90eba15f40b682bd015e4e14268935d0bee17e420a85c7049e003c0e390c5210e44cc8cd91b501ae07d6040825e838f105409983f725f207d43379123225e12fc1b1415d809205742f983230d6a08b410685dd00d604cc10d824f00f23664437878d02f235949ae938504d602fc06182bd1e5e4bbc15c82bb038e0874108857b1282017c16e8857050e19bc3899116838f04cc0bc86af038e212216ed14d22364584838845901b612ec6f741c78426071a15cc1330c460b6415c82dd1742017c1b184890cde4edc35f91db0b3232a4629837317e11226244911486c730b4398866f276e4e0456042dd80be450c2238f8e82bb08b43e0406b845a0124031806b06c605440ae84c906460404189826b061e4d0c05f82dd093205321b1c06b045a13342f08475135a38541369387017e1f840b181671cae0f8c80d83991ffe3fb430883631802192460247e18bc21f7e6b289ac8c233fdc1c7900a8bc301ac2f087df02da058c30847df845a086c0358575270a09ac15e935d0bc2171c1fb8ff703b2402c82080d7204240a47ff83a501061a26030846725b1178616e85e105423132266c06b045a13340b481730d121f061918d65253a4fca344c22d08ea4e1c34445758db60a82266c06b0436105a264c9ad05a705446b2406b80d626b46b2822d00d609b415e93871c2a11d41fb816302a2059c8088ff100c213241699037200e3ff423380d7010607649cd44c9871e400a169c45900c203640ec82010f061e2c3a6872d01060a6423b8649200101ae03584cd068e177c16942a1868e0b4a035c4cd009217cc106822d0bba17642fc80790f1a177c2e3886f0436018c9c2826b016a02fc06182bd0af20654035816302ce0464091831f0fa206641d184c90eba0a842ba475d8dee1d72264c3f70f8101ae0318049045a086c13580b5099a0af405f85dd270a17642e3806b0aba1f943ef84c90b224ca23efc07910de0fdc024806327220c741d181790fbe084c99447df92821f063ef87c10fc11f962ae822d04d6030c05f80b5270a0d4426883232686068410886b512820ed429c92f88fc31c4c80647df8e2640da3e0c0db0fc240ac81e8fef07ce408a035c063009208b410d826b016a06542668579018602fc9c285dd0bf201e43c6886f00d60d441cd84d10646068439082110af61ad44a085390ae906568de92ee80d7018c024822d099a09ac05a8579018602fc2ec821b0fbe01ac0ca816d054315f42c84195845a09ac06180b506464d0c35a92f9076901ae116826b018602fc05a804926ba4e1426685dd0bb2177c2e383f700c61bdc0ca852b0d6e1f0418e8941074621240358f471fce0a847d7406b8fca1f847a68feb1ffa01ac7d847e59f663d3c7f7806b20011f8606d845d08661fbc96b83f120211f7e0318049045a133413580b50af2030c05f93850bba17642fc80790f1a177c43785750dee065410f8179063a1d7635b852b892214aa2bccf2f09163c8a2bac575207240cc8048579207d0656116826b016a01249c284cd0bba17642fc80790f1a177c4378063032a05b426482130d6a3cbc8099003203615e480a41958aa61bdc0bc81cb063a065435b852b891e00da266c22d009217cc10685d900f2177c437821b00c6055c0a8815d1aca0c8c9ae938504d60c3c35a81012722134405f80c3029a1f94266875d10924be4295853303951efe8e191371aa23dec6a4475d9c9e0aec38385932651047e1d8811e8e931c0c9cb82ba8e6700cc08387c08437104c10d400fa176003c7ee466189ba2bda32cc76f256e1f6c3c383f11c1236b46f881a726d914d62e4813d1bee12e46fc44d186a20e62264c16d2535122688884bb200507ee22c845d08ae46320fac1f5218a42e484b90b11fea1174042943701b60184a0341f583ea11740fd902d204e0214a1b8061277d07ee22e80d900ba075c0fd9123230e440470186150cb107ee02e81fb09a2441a0fdc05d01b2) (ReplayFast.packedGroup 6 0x25442fb897508ea1afc190806326de4dcc123841f12da136470b44af92a212bc2fe896d096211d2261c71d0d1512c63608902895f0c842578067019912be23a80650642019c19c88f30c7e1b044a884af0bfa22e44b6825920ee165c94f44af80ca0c84033833911e6246c45c44a58aaa162223ac95112fe0c843008de70171117631392fe877313747b143b58256242a190c347046f23cc1c0891c83a70da41b58a26817b02f411b9233062e1ad41dc812b06a2074c2588057006e121443941d383a602f40ca84ed09b204ac91986b522ca0fc435488ff0d660d44922870b0a8215642a884a50b8a15cc5b8924d0642387c43c916286430da41b58381141d07be22e8f1b0e6e464a0e9c0bd032a13b428184d9025648cc35a916507e21aa447f83170d660d4492283b9064215dc1da8eed09621c242a8839d043221442f6838103de074a1dac3b902560d4492292330d6a1aa447f81950a060c842bb8237062e1acc1da860b0c0e19f42f643b58b820ed48f3432183420e6c258871f0b82182a0e9d24d03a621e45e78bdb0f462fca0e9c6e517a2216c18184c3178d02f6919831706a2091c0ca850307e21aa447f847509924e4c15a84d3017a3a241c940bd8256132415a84d3048e0d4491986b50d5223fc0ca8503046e11d425780bd062e0ee4122898f0a26491424c89ad09da13648b283f1071a05d40a689bb073a074c3848173076e14046ae8fe31f5a422419090c88a031ae4372885d104616e48e085cf1419134e0958559229113261a892330d6a1aa447f81950a0608dc095824708ea12bc05e9245093226b418b83b9048a45941f884d104223cec9b781a102e60edc776851f25ea263c26444af82560d4492292330d5223fc0ca8503048e11d425744c99602483c1b58a0a895f126411a865e89331acc35486af0d6a17a496893f288eb08d43054237832a140c91986a911fe1acc35786b502560d4492280b5003208dc46482470f0211c630585e8832b48cc35986a90d5e1ad40958351248a48d425784ad0e161c242388195011602d4187801908ea08dc464817b113217a2238c063115d065609592330d6a12bc02b84ad06a248d418b8dc3033e0fc435488ff0772065401b83cf08e21262251c05710e51266384860b07364e4c1c9447587423c0415d447180ae08d412643f186a21f8c1f844678782197222ec80712c23c4a1f8c3b907e20edc095835124660c5c05c92451c32015c01b83cf187a18cc35488ff188a16e43a8886326950fc61a892330d6a04ac05c92451c322e2435488ff188a065460786c5095e13641f88247187a0f04319865c87e30d4405c812b24661ad49228b890d5223fc6228e19032a303c1f88173095e4f0c52184d90a821b14595863706e2387a1f8c24b048a015c0278c3d16564f0c1e08a4301223e020cace5926860f2c0ca43b9862a48ca1d8c5ff07a2140437687070e121f9a1afc55909650aae071816f124a12ca135c6a50d4e14046be42578c5e2222102c5030409086e9a884a31dd1062e1c08b1a82bb2d7426e8b5280f736746e292e6808f011c03d4111822206a40d38fc2822300140d28f6481e7069c3bc409d99c2457a049c77f013901ae78f8cfc804b248c1bd9362801f08b4024800f01e601ec0578e01004a15d202ed18123320fe48d640258092003c11682d301e5003e00782bd1c02095c626400f80d604cc00783b91c29003e266800f02c6024c2ae859100d604cc0b383f7009208b403180250bbe17cc2fb85d90bba04ac091831f0aea4e1413580b50eba4dc41cc805d0f7e4534337911080bb116c0f284bf03160e0a012c06b0126079400781670932058c10d83f7045a11d44d6826d270e0c9405f83f1004a116c02e84bf070604f406d80d90ede425c264909080bb017406d868880bb116c0f2805d055641fc1af90530cde020ca184025a2b6444c8a2846903ca12fc1c1813d013e035c3b792b721761f6c0124093801e059c24c816300d60fdc1168093022211d44d68e1504da05741d8911301ae42721f8c12307c50ec60f1914522aa119c25d83839b360044792415d83c6059c0b1815d0317036c06c908e82bb058c05f83f70246117419282ab00ba21241f18f1706be1d343378382822313340078049045a018c2ef85d90232048c18f867b012618fc02483f7043601ac0078163093213342e385df0bb208b4091831f1092057422e81330316075c08880d902ce018c1d8832504d602d405f80c30af21d742be8f8a8763017415583ad0eb24ac43ed801507e241e42208f54875b01fc0428f568557020492f4111801e08b402484cd0be6048c424831f041a17642ef849902c601ac1fb8063011a04443e8875d1d421d249d792f908e24e120c5c06303162ad4046857902221d748f585731c21044604686b7076204420c5c441087a3d7a0aec15d1c1a42a485e86b703161f120aec1d702ba3e549bb8fa11f3e36c425d86110d6e03c428d8f5882bb075c03f80cb02ba45dc8b584672899057603f844302ba464473a91850d6e062e297846b0759024e2668499001e058c035821b07ee024c2ef85d90bba048c18f884903163a3c8d891af232a43048be8fa50d6e12ec0eb83a50196110c79291a508aa14bc1d6418b83160aac0399183088e3eaa155d173088e3e6a0c5d0ab088e3d9a049c00f02ce)))) (q (q (ReplayFast.packedGroup 6 0x204e2a685451519201e2a68a9687a70f4c1e588070e66204a5aec6b90c8a38c43d086970d861b142d88bc895532d745018371155129166d98a4506e22cb26d9c36906d6287a599cdb3148a0dbc5ff4a4b9666292c1b48a2496670dac1b88b329b670d9c1b58a5895e3152457849f793ee36f44ef430d856a0c320d6c1ad08a52fb62a68bec9b631c849b349858a9a26126d6c54d0a8a2822523c549148d36862a6854914ed26162a489849afb15246be4a9999fa152c54c4d9b977a13745e44d859a0613746904d258c5234926c1c5a51f2632e26bec54d14f12f7e3998bde9a2b0f4c02984b297bf140c25685031c66201a53ac54914e90c5e68a8cf6862b1acc18a8317165f0f546d94a758a9a29ca523c54d14e9233e4678bdf14b128865238a2106d62cba523c37106d2291a500cb85140a0db45004d79968628841b68a5a96870dbc1b88b429ae70f8c1914d3986d22ff23f4c7e90e911e362a48bba80cf019c3c68322962334e41b68367162134e65bf8369162528ce2a68a3299a715247d148c182562302660cd3921f2327265dc5490a9a28b2503c549140d32e636c8e86995f328c3158b4298a7037c15d4c4d8aaa08a2608c3d7079e00da605c559025e121425684870e912d3e5a7837114d5301629b8dc2980318dc3148b4c97e315342a28a8e97db15145444bdf86e22d025e7c55d26c12e565ca8cdb0c562d3a5cac6250c622d325c2c37106de2aaa5b1c3510f7d2d761b5836914012c8e26f84e119c52c6e38f839b073a082417e4b0f82ca05ac1ce4acd8c5e3ce2560c04f00a6074255ac4810b4a2e4a559c1491bd92a7639984aa94c718dc5a34a4f8c7a329251fc54919f128ee2a48cfc93e71ccc4f94a1180661f92503c54d140d2836121824b0e664bba400c63d100119863308af089df13bc20f49f3900e45924f6c637167110761e8915082cf05ac0b3841c93c70d2c0a2833893b331ec26e8c6e936b3e0c53849b39faa0aea4d5c0bd0a1d264e12187e492c30d1c0bd48cf86da0dbc50f4421919e3474210484d909a25841b583711645262e01a80230499223e447846b0a6d26261ce93530aa3053c19c45378906154428fc51f01f214da4c2c54514dd25fe05692ce899b0dbc51f441b899a106a4bdc36d165525d6974832292e324940bb496d99761374658496186de21324a8c71d0e161a124a3d3e7258229ba0cfc0f9033d24ce1bb8acc92470d14946491d8c6e284248dc10b1ac9242e2a785929207152c2a18a8891ff09a44e548f98a561f42479c36f1f6d122e24587de911b15342a28a6489cf22e444644cf8aba12042aa8e3d09ce133a33dc67b195d23be3198eba91b70da48b648b991721b141c08c111b9e305245ccbaf0d7e373c5d848af9982157c65c45318e3a14c2453c7211cdd22861a88d80913f084c2b5858a91331b1432c488d976a0e0460c487f947621fc5ca48898aae084c57281cb1c6a3c240bb487f94760e045fa47f38d761fca43cc34710dd21de410874f22e921c60958da090df04ac9224869847e00da344c9ab0d122fd242bc0af23f5087e27f821e908b211442ac855088210f47c04855a272111c7c248459f0e453c221913a894704bc1af895b00ae37321fec3fd17ea0db4592431d863a128a41dc30722311ac635885ec8a631564709812509fe084c2c68531039520963618e308437038404d405980b2086a0b9c05902e50a3602c828c833701640cd475d80b21d72295c0590a55071e02c81c68af301642bc40bd80b202f240ac0591dd1201e02c8f309003016479a47e780b2302a3f2c05916c51f8e02c89e2870b01641c247c380b21f0a197c059065d1f8602c88548fbf016498347d180b22002003c059000d1f1602c89d8827f016409f47c180b24eea2d4c0590b511efe02c93428f470164757461d80b218721d4c05907511e3602c93908f0301649c443d580b20f523bcc0591bc91dbe02c8bec85fb016417e475980b248223a5c0590fa11d2602c91e68e6f01648f440c580b2031201bc059006d1cce02c91bc8e271d2c5278371166d1a9e31488a68d130d9c1b58a4e8303060462d467b8a96299a32ec8710a7519666dd8d728bd318d43138b4c81273b8c049882a80f710ac03d45df81b64a42249c03109250ff61b48367166d0fc61b48e30825b32dc1e38cd2817704ac6e1406780b204b49cc40658dc2361412b405980ce01641a9806481730ff4873406580b2019405c406388f635e202cc063132602e402c806300ce08744c285df01750166031806700b20fc449988f887e3019c1c083f08bc31c7c72f40638172018c2efc35100cd018e28480628bbb0ff485740658a16018e033806500c608740be457785de4f5a29ac5511b0514be38e8e5e8a3711641f74501825e0d7a1a1c6291c61019e1a1834700cd134e3628e30899318f46e444af8c5e3aea1dcc54b077111d631993d086873a4c033c06706f623ba190c1db03f908de4c5901481773b44085805900ca018c0be812309b213cc44f89890a960d0a055c6d30de1019e4a8823712e213244bf86c108ea12bc301897b117202ec055830b0642019c12388db0c620bac88890cd0b963632264c4af08ea22e411b897112f641542ff88f3114225b2257c475064202ec055806700c622e4185936e846f0c8443f823688eb22e4257897100ce) (q (ReplayFast.packedGroup 6 0x2b940e58d1d02ee3c24279889e87730dec02182050842135c6268cd30771135e102804306662134210c71d09e6084c2ab8123113a16342b5888887fb18a44a343d3989a2f22199c37b06650e2644e80288667091c1e9833307720e2466943d3848e0f4c19986c51ce6208c49f899116650f4e12383898086081427982f90666390c42e8823071231dc4c88c9e8713216c43d8bcf25590e1e2a6854514a90cce1028c4d008508160218205066621341c38b6d1fe6134a1c3cb6d09a615041144333840a010c91b83bd06660e1c1c44333840a010c91b83bd0d8a0cca1decc9906ce25ea1dcc6c5068508161bd824704090cce3718c6f10ba18a4199438986e6307a1c3c6290a92134a199c6b90a921a82194c21302462b940e5865507a64f22182c36f06da36cc26e8a188557084c2ab812315ca0aac0e542f98e82048c44e8888841f15540958213265e083a0e8c55509fe04ac7258213094607440e582b90557347499a420b8c1e23da021c37b008506ae60484df1835060667384df1969059e3148e5a82530354038410d964625b2032c55509fe060425984130355010e36280650252010c086820b0dc621743fb8167048e2d1c6cb82ab05f23edc924871285f331dc59c93eb15a50aae52f8e331409073e2a18a5482cf1b1437188630eaa21743fb850902ce091c5a38d97039e17cc66984211c6237dc26e892103663ea20e7cb47039e3edc3d68b8525c22d0a0b3ca5314a2297c502816709ba17cc1238a13060e0bac898420b89fe0ed42aa812b048e256c242848705f21d220e7cc7718e64b84569410d8d8a073c0948043035a1834370885d00ca04348f183b726aa0ff43fb83b9070228e2086c6c50c1a1b84431875510ba0434123820b167618ac6cb420b8d8a1b8442d830310c61d54275854b0416387c38983291af1082e3158caf06522cda0d6c6390e3a14242fe82471be606b487783051bf60ccc4858e2c839f010c31c812909fe04ac4ad86ad0ef906b631c871d0a1217f46f990ef25064bec6d59229284603da0d5c55509fe06041558592821b28144668a5a80871a9c63e81ad18e2019452c854b0d8a1374370885d0fee2484431873502521ae47068ad90356327c3128c7118fa152c3fb8921021a0ee4021926f09ba25ac4b783bd1c2e190c6c88389070e159433882f12522168c0e741ab94b21d04644880f27ce06ac94741ad8252019427f812b0aaa12b425983b50d8a0edc23c86b90dc6372c42e8a591b763224407879f27ce18a421581ad23a5060627f895b02fe05ec243820b029904a609480650d8a135c0c044eb98b231cc70c8ad289af473c3148de5048e21320c0c06509ae3b7c3628129030217946f241818d8a46ec370818110b9135e362812900ca04ac2f391bb09ae13aa2f3d3e10a6a0edc6e58c9289d718a46f244d799261b8442e882326661a22094c20500ca04a476f86c5048e18a426b4129840a019436288c1048e04a49f08b4709af213471842058d4e324a0b3ca0514be4b8452d41298bfa0f4410293270bce04a40b3811b135a16a48708c9504b222f21fec38117f10196362806513b20ff427586290a9238c21e9c1230aae084c0e885090d31083e2ab821309fe0d7c107897085730ae411f83d287fb019436286df0dc6276427584d70052091c1fe8c8316764fac56a43fd90ba1fdc92483fc8d3305dc1238d1c89d70f5c9aa44d78aae01de1098509024607440e58655041e05dc123807701310f5e2ab8213024a13fc27581cb06be19541eb820f09ad060630687f703021a624ecc6c50dc6276442e4e17a4f6327a4ecc45d17411a9e3628dce80cb27640328c6f18f61a9c1238c999a722cfa4ecc06513b11a666388c7d249231820c0c7f71046326434c818099334ccc62c49d98d8a276463786591925317e22e885c80cb1b1403291bb1ce645441db88231b3a317a032c06518161b14092806506be0edc9f18c9298bf107464940658a061b1436f8c5f1c2e00a464c864300c9385e64986c51c2d1d0637b854f0e8138de1b98c209c674fac50948cd84b2233270cc59f04b20fa42e94e138bfa00a25a3c62b0c4a2d1a103cb3918ee31cc1038bf69c23197c8b04e0d919e33047db8a58865311ec36283289b670dbc1b68a169b2f38246d943298b3e365c1f485d306521312701c54d258228c2514c36f06ce28a2507c36f06da283a278c637166110ce06d843282b313c40ac45cd85fe17324cac0d913291ece06887b284bb189412e4cb98be632e2605ce4b181509ae2ff826a875b02041d644158d7210526e3c6bb0c892dbe02d92a484731b5411c42738ca209ca593c5f11ce1292606b9428802f076c00b45218a8a14824cac1db03fd045e5b7811716a520a6414837106d22922414cb3106d6288a266c995099a380a34cc6fd1b8e1a644144b1396262ce41b48bf696270db41b38b26945728ac1b88b129c132cec1b88a5296ff2dfc1b58a2a9c0726545fc4df99bf22d141b48c029bf30db41b38b309bef2ce41b88a509be337c45a2837114b937c61b6836f144537be1bd8b829bdb1b6435985ec911f4f746ce91fe8a6f14dc21a80c107c6223a6f2ce1f09a646e26efc3d31bd137366e6854b0a8628c26e6cbb90a8e28b26e2ca350a8e2f4a6ddca590a8e32226dbc64313dd36ce6358fb714a52f2665d837b19a5) (ReplayFast.packedGroup 6 0x64c07b46598626195636d833a8ca73cec71d40b98172101c20090e4817302e48754005807a00ec00246159dca0fe477345e581a20802216c431084a0fe421645a3a2b23bec20391408acb348c2af8d3688bb46fc2f28e9f1de9113e8ad914f0c2a43da1abcefb22b210048a542b788562bfa102ce6b06a208146678d550a1e33842399154840b0d4438d8205245e37f4354865f0646168c6a791611cca3bf46668625056e19ec6648a6721a636dc66386a1048e0dc45a542b788064532102c71b0aca136438d8351040a0adc48385f11d660d5c549845d1b6d0d5e1ab8a6a856f08141a8865f14ce2a5453f8d4f07d24532102c71b06a2194c483844f161e1a541cd83230432081435a86af0d664e147ad82d71e2a19944288519056e156c1cb46538e360d4432f8d4f089e2c3c1cd8fd126d208147c781a920e117968ce83f91ddd0d5e5508a8514f22a64734406580ca17942d88e6b1aa20d5c2ff86530c5a351a329c3570bfe0d446cc871b1a9a434c6a345e580ca17942d880bd246239ac2f3cccb19f6136c68c45e5832a16c67358d528a8739ac28741958a8614140ca45438e360d442a1920512021aa458783228a871c6c1a885431bfa48bc32f86a922c20c8c30285c10b46378446245a382c638ea2a1c50b1996150c28583732462354468c8cfb1a8e18b41e186911da9150e2a18a691966336c57486bd048e2d342c6c2eb1239159658789128a87142c1a8854300be11cc6a845438e362c3a298c6bd0ca61d441e185b10d363882032ccab00ca0d546cc865f1dd6325c1aa8d99194647345d18adb04b226b487140658a62319464b835509b21c648e68281243a320426d8c7502560192298cc970e320d5428586f10da63bac70844218a8a153454343fd8dfa0ff21e9c54d142d0e2663884dd18f90cce2a6854514350c06528854718d90be64818ced0a8e29ca0e8cce30a962a020d6caa1030a34d2087ca0b0a8e2be203bc6f9203a4414211937a8087010c0878077146e15340d68043021e0be20d6c043021e2f945d18077146e0dbc2a688ee82cf18dc72d4077835a043c02180770a8a15245eb8301177d01de0878043035a01dc0e8816717c907460878043174618cc35f8e3106ce2e3a03bc10f008606b42ab8bcb03a20f4c5df84dd0dca21743fb924900ee2ec20e8c10f00862f2c0d686bf17ca0e240e88bbe85f3091c2c68b1f0c6e3aea0d6c04317c2043e0d680430666043c2b282f902ce32ea0d6c0430c5206b435f8542835b0ccc08782f902cf091c210410f82ce15940218cbb021d059e0878549021e150417c83330652136412381670aca010c5cb8bc10b462c5a0b3c10f0aca0be419980430dbe06b40148cba821f179417c8043048e14c40878b211d75043e021833305f215942f28247035a14c43148167021e2e645178bab09c2396a2a1c5431c61059e5cb8bb7145a2ea426f81668bcb0be419980430dbe155c19484d90a1200a41238b2116224e3a2d1c2ed1b21159617c833300860f4c2d183b50c523aec1ebc54d0a8a28c21e9d23707ad0be6021833305f20f4c2b285491779159617c84858b321be475b43d38a821be437e86b909fe0ed409584b3076e07446e28d9d0f42380a0e8cc4d03a10be62b28333008617941e9862909e612145cf836f06da28d458e82f917ce2afc32182ef24ad17962b280430c5217949c78e3116ba366c36183c7176d179602185e5173e0d9c5c545e58aca010c242c6bf1b960f1c24245658666010c27f8555025612cc1db8c4d0c522d7462681d10a8512165cb836717050cce0218565066615043c68a332406082c09284848b47091c298458d848e2c422b2c04306661e345199237024a2f1c36192031b8614d426c83b727c62f722a1ca2916fd14c65078a2a86670ccc1e9c6291d750cce0218b9d06ce2e22021c53106660f4c02185431b420ed4409454382460e042a185491841150e71e83d68667010c2a1880706650dce67d854b152d0cce19980430a8637c41b9854300860ccc5a286370b19150e02183d3024614c42a0886b09ae4f74242c4850fd114c619980431bf214c41b9c4d306e613c2298c333008637e43628b450c6e38c21e9c3330086150c2988df107a62a7c2b2854b0a8e34041da8d328acb2dc426943d38666010c29885430d8a0f4c371885d10462dc42d185410aca179471b854b0ec1179609584ff09660edc3fd45a380860ccc298858d9be2134a2b2ca230a96151c5ab83b516cd14c60218381188e0f4c36286e310ba048c2a1821307022b9404787950666010c298454387a6010c1b98c408a632cc44888aca89af152467d43d3808632741998cc100860ccc3628c9707a631d42a4865909ba32042108df10dc6217c6e343d380860ccc36284ff076a313415583871be238c21dcc08b010e3942199c37b048e0ccc0218a5d0a9a32743198a5d0d8a1ae4371885d0b9e300a199c37b048e010c1dc923718ea0ccc654862f112e32721dcc2470086320464b86c5193a074463a838989ba1962199c0430d8a1b7c1dc923718ea0ccc1c4889d193a319427086588773010c36f8333071222742988c9d18ea4ce444c43338086325a0e7c54b039d08164a08d728087010c10283b9066610841e98b790d8a135c71844eb8be6360a26bc043040a0ccc426842189e6084c2ab812302ef))) (q (ReplayFast.packedGroup 6 0x1d7497c43a18e620e049b28bf8860b0c141b6839d86de289a02ec05d073a45ec1ff9170873b10141fd919286030f041df8d04839f073c1804397a6b60ddc6f743758c6e239a19acf5d11d90c7628284ad0e121bc2186cdb31bed09c629c85190e1643cc21a421986e20db453042158e66377a102c6bb1ed9045e0f2906c813b15441cc406b8c5e18cc31b8b7280cb08140328e5700d501961a8809d046a091c0329231017a182c08b41c3847e0914033409d80d608441a88399003201ac1a8809d0c3a008c0918175061a070a0f7c6cb04b209ca04ec09d00d60d44329409d813a4a54035409d80d64b1418f831d270a1aa4359806b06a2027430586051eb6214410a8694813b240404e406b9cd60d44112806a83a7074c4188a4c83c71704303406b80d61ed4032406b80ca48c4035411787b20272035c06b03de078c05e83510c120864123926d23da045c21d421987b219620f7c06b03c60d440f7832309320d44191806526d24e1430585c1048e37b442880ad0432250422e8e5514cd07be03581e300ca07bc2d28053063e090c1238e2505bd07be05e81e30c16139c1ec839680d7078c1a8833500d618244d6936f03de2b9a08bc60906ad01ae1a88335064602f40f18065073a091c1259047093206841ba827107321a242ae83a108ba15d403585430d8a168a035c06b022d0e861d0867b15710e865548b791fe6367c26c938f160d0dd60328351066a0c8c35981e3017a1aa41ce824b048e12640d083a108ba0dd426c83990d1215743c98cce86eb0dd408b8ccf00d701ac9f58f2087431174573439d8c160f641f3433583c60cd41a88609135a4dbc1ab8ae6866b078c1a880650232049c18f8335011602a400c89b3048e1c1c30584e7074205943d743358db21f843ef82df0e6e08b423841ef8b9a017a0f1c06524621c7c03281e30dba0cd20f1c68103c61c7c1a8839d017a0194344857103dd1a2634483230d6a1aa49ac4689829e059426a45ed8fc217b2340c1e306a20bfc00c8b1a83df156c72f8d7109ce0f6434081ee8cf70e04561467186e202449d642fd8ade15b417e448b8d9e096424542b7856e2c32245c42b04e50b7e16f848b006d199620384012239196630381ef1172333a2e6c473160901961a885cd00ca144c329c2110731173603284270b9a019445089aa8b9b01941a88211121916fe108933080cb02f403245a38dc2216c43d83811d3230543218c168aeb2bac66e8b5114da337c17580910c863dfa2a1cab9176a2ecc58a93eb17610cfe19f8ed6887710ec8b3444f9c1e0e6a21dccd711890f9e2d184e681571c6c05542098ae608221f2cfd91bc10f7e8ac9141088e3e321c1d155228e0fe489e433fa1ae100486d432b8d7a247211bcf0507ca3c42104c8af22b902760f784e681270d4c74a920480cb019404983510e3e194a049c065012602741a8871f06461aa43ee8236813b0d44049832b04320594104893d0139024e1a880650e3e194c032809303c70d44449409381260d44032871f03c608de9228e6b073a143c104854283c701941a8871f269e01940f185cd01260d44195821d02ca338419c823717590cae93f8064859b4d3c19c41e380ca0bfc02981a106a211720d0c5c107bd03de0659288812701941a888931cd6024c03285fb06a20bfc07b9239063a117466540f780ca0bfc73580930bf6014c1ef8ccb0e3e2c3c6cf409380ca0d4438f81a10736136491786a92472014c1a8871f24860c242fd82e105fe19f407b936907be22440a793d5163621d46cf809303c60b3419f846b0656403c7a490171fd240441f380c91d710cfe42a844e83c713646cf84551ed23fe476b90d70592032425d81e30705068603285fb06a21c7c0d09243245e0c24354923900a60b5432c83df029e0e6c1708d9f046e024a16ac3510469068603283510e3e0e6c03285fb03420d4416a8873009e48e418e86e7067e1c7c18482e10d2a056c22e809300be10ec1959315088e3d2221dd0d506e7111c7b44093962a2ebc0498b8085ab019438f8b0e83430d4411a8065840a01920cad3391a4e342c26d8cdc817302e47eb40659cd6068403281950bce1a62032c19500ca10ec1a8860b0c120b5432c820906e6150e8d3817a86e70654032860b0b8206841b9810b1b3e32f465991d919b90b561a8857505aa0e62032c1a1071a1b7c032443b832a10ec123860b0d4e39ac268936907b219c221dc351240a37f41238604832b06542a143dfa60a0f7a0cac4d9034206521cbc3510b450cfe1a8891306264d4c0aa833e86134e141cd41a1834208162898f3b09a10686102866503420c2204ec21d01390c2673583510cf506863328689048e0d4410286df0b820c24104821d19c20e5c0d08ff316f21afc70f824b0486091c1a88d9f169e49ec2ae88af1c5e1efc3e18033033214e21cbc665040a1b7c184821d19c210ec34485bf0b82091c17083970a821afc6cf8b951c3e36445a743098cca1a2412383510cb239ac184465981ee0e62184c689040a1b7c33284d105ab182436d824b06a2090c2dd817f063e33842e0824726d219646cf82d5061202a44bf875d115e46ac7d3844722fd1a9e10e850f19c21a661a8915e8d1339ac1a88665040a4e7433dc6df013919c66708fa92302111c8d64665840a1b7c2a145759226053c2ba40f782fa) (q (ReplayFast.packedGroup 6 0x58c79d816d248a0c8c10e86a90a7e4eda252c71d094a162c1fb87af1e76283a3d7c3f70e3a12942c58f3b048e092c47e87ae88531c74252858b08520fdc79d8a0f0f5e091c12583f711fb06846cf442988521cc403244298e3a16242ab858b11fa1c2c347842911ce15044268a1916e23aea50cc6b90bfa4d2c600935691fb162c38e85890aae0724252867d11fa26dc0328853048e0f6445c834707bd26de33e858b0e3a16242ab81c90a9e105c333841f02da26da507c3f707b2367a4f9c73d1e4d276667a83bf1989244625b8910936f45648a9898388823e32488c3fb1a1a1f5c39284e4908f020c42347858f0a4a5c3c392b701e23a9c0c684b50a2215ca24cc0a701864be216fc02f09320b7a224c6fd089113e627c8910863b04ac4c1831c935f1c648e548878c624b0a3a5c35509f238a438092bb0626221c980874a90df1b4c302465f86aa21ba2f4c06518ce0ddc60b45439322150c032943b18c1150e2a1865f0c7e25a4364859713561db48ed855f0bd2189c6618741199526ae03289708a87181c2a1834722cd26460328c6306ee304a2a1c9690d92150c371885d104626446688ee319a926460328b610ca20ddc60a496992d226423eec6d30bea1f724c8c06518b5260e35a923888031004002497b96d20ba457e49798c5240724b8cc6906ee3062002c00500e125b631c871d0d0a11b472483eb043639fa2acc0d100e9121e473825086bf0184042845f25bd02662ac8dc3261a0d7c243809892d71344021495b9de63be428e8ec6929b34f45ed825915fd177631685dc928f1cd46ee444b8d7618dc41187950d421fec22582a8927b084c57249118daa1bca486c06512f22b42485c7170c09241e25b90a088cb4a9c94984bf08ca2e3432b4493892608ca3ffc0ad128104463ff811108023a72481c05b00c23bc2480d0d708ca437a47cc12b136d23de4c1837712990cd619a89fc82974914029824302960ea215dc1c50575227e56f8377159d1e065368b510b4f0ba448e4249913e4912120c241049237a2088c111209204447138fba846f08dc78c414b8b4e1b743c0814b006d08de11b8401080e45ba124c2490e65239e62989b2835b06b462444ab8c5e298a1e7c55509fe27cc39983cf095523369418dab0af905fe98f80a502fd20de2ae8836915318c432488a8918b17fc2d548a99c464b0a102c06f241e08142cb88a8917b197c6ae9134914f08d49a9417f809a05fa44fc6d70e2e1bc40aa82a0913b490444cc50d00c9221e44383f4912f1c5c30086ee88eb1aec2a484748e6f18b429845798a922d4a134c1491e5e15e413489a489c31cdc26e84e115c5224e37b88f890e74e5c19d4807817e0304334420fa46e083a0c8c1911775134640382f3024608442df801b056a1342403c5af05e607860918351042216fc43987091581045e0f081171fd107860ee81e1202d0bee31a820485e716bc02180bd0c66224c7f98ebb2696217441185b9078e0bec1798807087e307a403c38114790bee16a863311261afc17d8599100e20a475d465b8cb63e621ebc37b07ad224e73580428cf70b844354619843a0e7a179c6332696217441185b9078e19ea115c61904560bca23fc55f08fd213e42786e491130f1c24f48778a9a154233dc6fd0cf62e0a406c09108563e721e9c54907a50ec638e880c84d709ac1d8419b8d6a066a1cfc625073d1f9e31690d28a430364a1c44a39816128a18cc3190fcd09ce363827288ff11fc290486b86a2229a16ec2ff05b921561c08be68aa3154471842578c92095a074c3c70b7101e603c80e890630224046853a901b153c6e841ab835613749af44838dee183c24187c08d6326bc358414b82960cf23f4cf4519951f7e31b862916891f0e3178acd09ba34923d6d3eb140d1e4e31292be8a6f30146e187a7075614da3bed3f1250e14e21a5c34b114d1d8612e8a208ea330c41ca8c1e8e6f2b8426f8aec8e6308742c846e7874221fc1f487448d9f1534229417b82fe05ec0f5814c84371c749fa409b81363a0410d46cb9af237c412e87ac8d67006402144f18c5213c2244ca47140e35f412e8da085ef122417b46af885630ea34ac6390bfa37ca111d2ed044512262448cad09121a52093c119024e00da356c2eb0545185631886148d4f21dc7714699995610ac648435d901e49bc350928f06ba477234bc6331aad1a561758b488d13096461a46818a9a1514548467b977a28b479e8bc088eb0f1c23a46659efa33ea330c2430b51196631786371561086e10d868a8ca7198458345a98b522cba30ec043276d18561758d8c840718dc3178b7c8133080c04c92b48aeb15d4530836b180d182e6e986650c29177697886448b9b1534552430199d2341c1f48cb6825b0c04096405f88e6017a2d1cb5b012229ea2bac36f06ce29321fec3fd0d82291a1fec6b91c3e1b846d0854910ba217c1fe43e7824204c401b83af07cd15c678785848303060426e84e1197d0c1636f830d060a137470445518d2e0812261cc1f09ba309a04cc05101310e7674084c2843308641ce8b488a8733743288cd8873b08641ce451fa3de101c2ee451999ba10ac66244e783822102256ca470c9235f2238c3c7101a145a21dccab06de2a9a07ec0fd2552147a202c13104290f9e0988a9c8133080c04c80ad249d008e0118035011a) (ReplayFast.packedGroup 6 0x3fe40a7908b1d824134220813c81bb1c9c39284e2818f35b479340ad82c6422a01ac2d708da0a72004c15b1ff1001e0048007006a41340568f69035203da056c009006a413400380df2116069407b40358012001c0d187fe800f001c157402380c2435a003d0db000e437c22d8265018e037407080df1dae4334845805b07320e3c16189950f06176c09b859112cd001e00390d521b6111c2908f68800f001c76b80dd1ed20024071908b015a008c0d181a712824132011c0071dae03747b490db006a008c054c3ab030500d6071908b03b2001c76b80dd1ed2039486682311285008e06e8f6900121aa435a80a91c3a01047e280fb1e05001e071908b00463fe40eb806900b6002486d80c721ae116401a80e1219a0a3c39e8f61219608ec0808085010243648268105000d0a3e0048265018e01c401e80f6820301a4071908b21ae00d407090cd21b611640118ff903ae016c1c78a490f061792011c009004602b408083130299038e1bc90d5015202c40578779219a02b43b78f6901c63b5c00486a90d6a099486d8e1d088243641d5826f209a08c43dd81a91f8a03ec40a4231801202bc14b829b219608c41474379816202bc056876f0f610c9e76b93cd0e7207369498f2b21ad01e60f48533087a4362011d0db031e12d413290db016202bc05481cd1ed201e484580e30ef23b5c86682c30046077c82690d71e4e1ce4949851b139e0e8c09ec26f21b1008e76b805b00fe0994063874d004503de18f8fc480f307dc09e8ed701ca0e6409e8ed701ca43341c782c303b207347b4826500fe03dc4b18079129d04f60ec81cd1ed201fc25a8265018e016c01d81ff133a1ce439f92a70e9a1c441bc8ec11ca604f482681a305eb26ec7fc41cd84ca436c06380dd01c2037c76b90cd21160e3c0ec82f521ba0c9c0e681fe85eb19bc86b41ff85ea26720c7c45921ad002686d90d708b200247b4842721ba07fc76b80df211603848668265031e26742ac81cd8006016c0ec8a490399063e0048f6901be422c07090cd018e1cfc388818e80131bbc00441ffa1ae03747b4807f01c6422c07290cd084e437400490db018e21fc86a844121b20eac9d1826f0a2241340d381d503fe27340c68fc501e222020ffc45900c21dec3bb80f50e5a1e943c18f0705ce07fa452c4bb110305447fc487f81ba1ec63a18f688f5f43543a1c44721b5109e00484271ed21bbe86d844121b2111c94390d4806b3da476b90db006a1e1c22390d50cc73b04220904d27524362213c265018e037476b852121aa198c038803d21c23f1420784268cc7198c39c466f896a132c3d98ff88cc7037c29090d52116038486690db21ae1164030826521c2103c2edc38f14920e644a9452181c2433406e8ed721b6435c22c8265018e02c4057803f157601c42e387430e5a1484335866f0cc6438a290d0db08b209940638476886711047b4400980120abe7b482af057f1bbc86c42afa1b602c4223926721a909860a78ff88307110486c403584ca27ca011c7391e4d002686b806121be099486d80e101be4334845800921b2021401190e3058a19bc2904023a1b2436c86f843d21aa436404280df2116076c07090cd01ba3b5c03090db04ca00d486582bf0306008c290403580a20abc44885c121c1008e2e3866b2835002607090cd21b6099400487390e864a4c39687af08660e8c75290e28013037c84581db01c2433403090db08b6099406380b1006a11dc219866b21c2438c01190cb1ec2002496b87ae8047392475282610bb6008a004c0df2116037476b8265001226723d7c26521b60384866843321c6116c06384770cd6037476b87b10b8e506a01ac0df2116037476b90db04ca031c3c680e1219a02c416282bf21c6432c21a80351f811e3602d87ef0fd61cf400b800300e11bbe22090da8bc343742bcc3ff21ad09961fb90db067e435c1fc90d521c2436c06e82651ed1135e0af8ff884cb012c22090d907560992247c891219511862998f08884f129c3de42018d7618b433641cd8fd61e0c069820105de22920dbc717036d01de3778427147601dc57882eb039a1b7c37c87af10ba218c3ca8735089219da213c1cd0dbe33ac37b85410bc24c443d7885d10463b8c26b41cd839a109c7f9411d86a639b403240778dde15e42a08ceb0dee3fcc08e871b214e4c449f48a3b09ae1be4717835300ca070c6db8e6d091e49bc51f846100ed04760e6878d19d63fcc2a086f91c5e091c9a48913262208fc08e90f1112628fa3c6c4d1048e4c42377c78d0ddd1ebe9a581cc8f1b395c7f947318dae3932377c78d07020dec5fe46cd8dae0d2437789172485173636986ec8b1b136c366420583b2077c82241bb91024942026cc51009a0ddc653404d98a201341c08bee809b395c6288aa506d601341238d590c6602f4102404d9226042c58583450b9a3144552836b16ee01340488da90b1a357c38f80910c6e1bfc48e877305c2491c0dd409da72e244c1a29393013912963648643244d0e6e068880a843b1c74252821d0736490c214c06510fd0e6e214821d094a26aa10ec21d0f5e0e6c214871d0b121c2c34786010e620d1c9db439b88521c742c4870b0b1626dc1cd87310646053c38e868f01fe0ce438e868f0c024eda1cdc71d136e10a43548313112e0e6c9db47af8cfa107a10ec4290b16))))) (q (q (q (ReplayFast.packedGroup 6 0x1392047c0011f8a012e0d7800a80833b5c064803ba1ba43640008fc51dae00f486d840b08b601c470387392526011c020803a808f4a4c86c846d21ae438c25b864907e5010673f85111dae437486d840b00023f1401e80710e72205c22d90d7096e079c2b4403ba1aa343486b4035904e4132005d0e1001643340208ed70f5e015c2e0833f0f760a5c14d848e8017010419f80411dae1ebc02b80011f8a00ec077904d011203b47fc800b01d6436c06780071e4e110439e90d907561e8c137822f21be432c22d8047211600d487181e7108d01063d780070a7a438201dd0db00023f14020808f21ba15e401d8ed7273e3c9a01dd0db0f5e023c86e82bf0af200047e2804121ae00ec089875b0ec603d4397804b21be12dc271404b875600047e2826f2746413428881df1add00ee3d7804b057e0eac24a803b07b5023e0808ed721b6033c0008fc50082023c86b939f080104063d790db019e00047e2804b082205bc845815f1ff2110486c83ab0082221493540f7800e104449240e3800e2fac04683ab0386382a00ac0fb21b6005476b84ed01c5005607b8047002a422a023c0011f8a06bc0234015896a0eac86b80f7019e00047e2804100e2116439c929307de0054004872724263a9c32b904d04de437a071c3ab01c503de1d590d707ee0ffc19f90dd00963812071c04b07b5037e23282f481bb035c32340cb9a1a4af440440a99ff203b432b4073896e12fc26b90dc80ab00047e281f303da07c47fc908b209a069433f402582de3b5a00bc03f1339000686d8001004a4352000c0a921ba005c000800700aa2fac2a78f6921ae032c03990d911be199c86d90df0b16240487180cf096e07a40a7904d022e3fe40fa80f101c618443f5864b08ed032e86b80a921ba0ffc86d40738196436a02ad0db21ae02a486e8017000e11641ff80550fde1fac39e88411ed23c9c76b815102c63fe484584bb03ae038a02ac0dd01be02a402a807324220f842e0841e80e7435c05490dd07fe1164000815102c63fe46d8908b0b2612ec03981d701b23c1c38e82bd01c61e0c8fb82e70201037e00b800701bd032e065843281bb005c00380dd01bf0eac86c8beb0865037624a90d701be03dc76b80a921ba0ffc06580dd1ed103de86b80a921ba0ffc452803b12d1037e24a90d7015243741ff8001096a138c4029293139e436406f856b2415037e7b5858a8197001c00b88408153032c86d802521aa129c01290d5002e001c5f5921101523da2065c5090001009606f8017802e3da40e2908b038241340ea80810346436c06c81fd0f0e1e2c39e872d21ae018422c880b004a3b5c19f855908ee0b94056c8352199009686d90d708b2005c7b481c52116068c06c816921ba0ffc012401783461d0c86a80171dae02b484590db067e011e0648f27008e1cfc86f8711064102b600b81a3037a41341308ed70192016c03f90db015a063c03c40ad9dae1ce419f8f2680f3077495380f50e9a17241bf8d68802f02b486d8001002e05a486e81a321ae0ffc22c80259102075c33f84bb01c61e0a00bc0cb0426422a000d0db002e053c7fc818f01ee437400084bb21ad000600b90d70002077443a904c800303dc86e90db004a0fdc00080e30e7201e40948ed680f3058c00bc07921aa009401d8016820322b486640e3a5264a9c1f780150275005e86d908b002e437c03c90d5004a0fdc76b8123027a3da4023cf270e7e1c44331401781ee437486d80170346011c7fc81511dae040484580e3096e435a080c04704c1038e4e487110e4e435a023d0db01ee437401280e3008e3b5a071c0170346436c01283f721ae038c0564017a1b603dc86e8025002e422c0a78ff90202011e1fb90d701aa07940008465132d005e07b807921aa009400b81f702fa00ee20990e0802f076c86d80d900f2435401283f7000e054476b805b00ea1f2c3358beb1ed201fc01d8f2703fe1ce41c68047002d01d60ed80d90fde1fc43c6873d0e223c9c03a85e51ed20b8c9b490cc80f303dc86e90db00f2437c082908b02ca3fe40a88ed70306206a0b2c0d902ca4134078881d0307068c06f416581be07041b94105a1b601e486f845b01ee43740a78ff9097204140f2904d03d214442b4816310323b5c39e93cc820b01e486f80f721ba436c0a78ff9050a484c39f93cd0203058c76b4079820a422c0b180f7020a422c0a78ff921b63b5c9e68739254e01e48268ea7096a0402082c3b701ee00940828ff902a21062082d0db020a037a09ec007108104de4e990d6820b075c86d81a326da111c7b481c10f0a413207bd0d7004a03dc07dc40f21c103de0aa8ff902ca422c86d81691dae116406c80071c36435401f93cd074a2aec39c873b0e7a4a9c2238f6901ee139c82640f78f6612f426081d700b6036404080f10b92184c18885a127da185a071c0d908ca1e0c33f40df800e111c4208f68804b009407180df01ee435400388410f61037e01280f721aa436c1b981a3038241340ea816901b23b5c41693cc808f0af4173830b21990096095804721ba338403283f50049011e07b90d5000e03ec06f90db008e040621e90d908d64d349c5857a81bf03dc86a84b521b6037c19340fba1be1b7c86e80f721aa244486b40f782561ef487040e382ca422a06fc007008d0376793873f0e22037425b84bb21be) (q (ReplayFast.packedGroup 6 0x1162cb82fa80830ddc60f403d86ce307a01dccf919fa18b401d90f119fd00ee38d8cf90fce16141a6920d177500d61a98000804b112c42e4023801608940a5802300020c9400584b50112022c03e8087011a3e3477d90fb22a641bc06482c70292009480c916703ba03c42314025816e02d40118cb90cd1008e00583f70046171c48180250112022c043808d1f1a3bec87d9153229641bc064938d08be4b5c013c1df284d009601185a5045a13ac00582250751008e00589ad1c0202d4112814a8017003c65c84f5004a008c1e6800b0e91009612383f511921acc47b402389ee105a00ac3510025002e019802b006201245b1800b0822123427a923f0c39002e0058049002700cc01580310f7d002e27b848d001e32e427a8143247e3b0c1f5824706a20c1c02182f71179001e5cd8c8d25c2323a002c7cf03120452000c00b2116001c0ab800b2116001c86b8ed70002100c0ad90dc800300047e2803d002a068c009800521b2435c1d3800b2116031c3e98f6924ee06fc01a40138026005686d800b2116001486c843d21aa11047808f688027002c845800702b6004c25a80010046007c00a817a804712d4005908b000e07ac00a814d006200ac0198066802b000492240138016422c0ab80079ff2436c00290d90016422c0038441087a3da486a80511e02382c1ee81a3209a004c06d82b52199004e0ee80011f8a03b486b800b2116001486c80130ece4adc94b835f031a0af428e90df03da1dbc23790e3058a0b2c86682ad2195004e0ee80011f8a001486c90d708be0184005908b010a474425d90dd02de3b5c19f803d00e201e439c400b80023f14003801303b6436c04780d91ed2002c86a8beb034607f43c392b721ae02a486d90d700460cfc1ff80148047001486c83a70e7a4b5c86d80d900023f1428d802327623b5a011c073002500560af90dc8027001486c801308be435a009c0150076004c87181d921be001486c808500023f1400380231dae00f4068899d004e1cfc164871100aa0a32011c01321c6005486f81f70002001c012802300820b2414681f302f10106003808f1ed201143ea81d9000a4364042874d0f064db486d40138026023c7b4402780b6009a01dc5e121b5009e951899c8027004c86a82d121ae018486d81d9000a4364042800701b2202c0d18bea8027008c00a90dd0026009606c90da8027001486c808503b20b4400b8ed700023f1496f93a5184a1d7c975878308863da402288491a3a068c14b80dd101243340098deb1dee432a00bc05b081203449518016802b009400a808f067e38d47b4401580023f1486f80271dae00f406880710e7203d4953873d002a001486c90d708be0184042808f1ed201440208ff901da075c09c874d007607c4826837f0659010686f8015011e3da402890d700023f140138ed7007a034403887390e7a07cc0ec803b810e001486c845f00c20214003874d057a0b0c06290cd08de438c4238deb2195009e07b8014804b03ec00ad0d50017001486c843d21b500262fa81b6800b00147b48009011e422a002c0092116001486a90db01b2005422a846b08da435c86f800b21c60fe40ed81fd0346212476b8abb00ea1ca200ad0db0012422c00290d5007600047e28015004a12d426590d71ff211641fc8833242a4cf2012d0d7002a002401d8001004a3b5c42480270afe072c29993ae804f009476b8849002a0024000828b0396154c97c4025a1b6001486a93cd0e7e1c4422c8061002a002484580d9011a00047e2800700aa031415e80250bae4132012c08103aa06941cd40158012422c86d80d9000a43540008fc521be076c00581fd03460694424904d1dae101c9e6873901be435a005d0d7000a43543c3873d279a3b5c96b90df00e63caa004d0db21ae00ec00484590076002c012800521aa005476b93cd0e724a9c39e80d500b6001c32b90df0b060a2c197904d057a02040ee92de804b00047e280ed001100560b7803a8017001486a803b00161ce49e68024801712d400281cd21a9001601d80011f8a038c7b4801521ae436c00580cf035e06a4845904d02de3b5c19f80050e72056c7fc8465004e437a01dc0411ed200ec0228007012e012c86f90dd21ae00047e28047209a03bc0208f690346032c07190d48077012c86f80411ed2108c76b803b01a602b2025c0411ed2013c02590d508d600047e28047209a03bc0208f6921ba001c04b81a310121d6c07a80a321164be4288818d014207744d38ff902ae3b5a051c0011f8a4374023904d01de07543e690da809701040718f68808f011c86f853303e2012c0d192848097436c86e804721be11ac2998e7f21aa00047e2804b1ff203b4404875b252604da025c04708c2437a023d0db00823da486e84230202028c0df908b03b6012c06c81fd0f061e2c39685790f96011c21a40a380823da421190db1092028a080c0411ed2108c86d827f01473b5c06a803a809700047e283a30756435486b849707f612dc051404180023f14020804b211501060008fc5008241340d4800a8083108c082804121be3b5c86e90d7080603240008fc521b6002c0d181b3036a271c0804105a1ba435c86d83ff21ae43740008fc521b6002c06781a3035206cc0da904d02ae04067fc810121be14cc12d80332415040625d845908ca1fac4028477095e) (ReplayFast.packedGroup 6 0x1e400e805b0cfa02c438e8639094219ac785918501be17048b4405b803a17bc005808d0c721c74335858f0d16383c06280cb0182016c05081e72312464440880df22dd030687590e901aa037c40890e480b703042e0805b215e429406a80de81834e4c764405b81a2016c06780df230a10e497c9393106a00cc0608f951e864f0440581a720f5033e8b4843925f24e4c41a803301823e447a193c11016069c83940cb818a1c7431c868b00f23c2c7868811106a033c77f40c58e3a18e4345808d001635ac03c80c51e1a110421e8ea31dfe03845f540c5803a17ec04b80590a3201e400580c50b8208da062c08d003a17bc02c85fb012e1464065800b0b1613cc062804c8197465420385c122e503162fd8d130abe19446a040b181623b4c06b8ee68163034c0689092812f02c4062805b003a1704005808d0c721c743358d6b01b6025c7cb868b1e5203fc0659169223a4394852808504ea0b040ed8d8f24c63e4414b904681973ca47cb803f0196037c8909185215e09d4160808503b62dba06fd3cd080e2162065d0e9087a43aa04bc0b1003a17042f7867d2726383c04b8ec921d243ac21e90e4812f023400e85c10162032c00580db03b6025a06dd16f231210f48c840cba15a429421e90ae812f002c058801d0cfa030c04680c5106a3d049c9836300b61704335874d0fd6025c28f8477215d025e04680c5106a3d0402d80b127260d8c005801d0cfa030c3a687830bca0e34062805b016220d49c983630016007433e80c3073602347a0874d0f0617941b7858b0e3a163c2a08d6b0b8201e402c824725062864065816b250a025a061c1fb1f2e4642058c0590c721c7425092f9018602c40328e8a818b00742e080790c721c7477f80c509423c3441a80cf888e3a8a062c0791e1600742e08eff087a3c32048c00b011a155476e408f86aa452a010caa708562a4200ec247011e0164010801d09fe18e435186a91b2a26f438e80911d0202b4429868e803b023c27f850b09e6016431c80210d4a1714056804326321c541db84d90052091c10c8b7b003902b602c80648043023c27f80590c7202b42e2921f018a4c6c1ed802f004227ac053813e818b18e4056808f09fe01644f58d9509e601e404680a70d6e0c7c0ba86390b8a487c38e824706261a3c0c9814c815b016435580650c72169438e82470d1e1c349668950811f002c046858a80f301e402c86390e3a144c347407980b218e42f782270a260e7202cc00b011a164200ece212741002e123801d001618e438e88cd00b217bc03c88070d1501e6222868a80b3002c00e88cd0c7237ca00ec71d011a4cc2005c00b003a0bf4047401d8ada4ebc005801d0e3a18e403c90050ade16ec9d780a7018a187200ec6d923c616942f7856f0c721c743ac868f01ca029c277801d1c7a346c02c401d80ae16941ed8d9500422e4c16f400b848e4ebc06d80790016019401486390e3a4bec00e80ad0d150076043802f003a17bc8f180a7019e0f6c55a8042801717f400584ee81b702dc059857c819327d432889fc818b0ea42be40918e3a18e4342408d818a032404683470c390236062808d0c72170438e80910b0e160410e868b0aae07242a782471b564be442240c5818a023206cc62b1d75024604685fd00ca0242065c45d1802223475d40a58fbe3aea048c247011a032470980a5019617bc38e86390d1602b42fe8f3b0b82090c12583cf109a0244216852e8123384c2fe80d90121032e04685fd1e76170438e88350196397a06cc0e71431032e2128431088e0d82046c6390e3a02342c3870d12da029a046c6390e3a032c2c087e30d1e1a1404680a70cf1032e31c80ca819f23b445989fd101a2712065c71d043a1a12064c6390bf6032c2e2871d204a033c06485150fc60872067c0a708da4ef2065c5fb0e3a1aac35286ed0193161c92c40c79956324423f8c84818b17f403240ad816a02dc334409181222baa054c54d0c6e1912051cb3706ee2c92048cb5114da31a404882e91b4a1e0204bc111075a202a047c69500c901e62fd92a080eb41bc85190fb223203cc7c6407380ca155427d9253194901c615c823f0809019e12c800080ab1b5c95740519352172c4b287d8809f1c5c7144041847e491418986d70492046402880410a1a1bc4150870702a20ee43e284188083491402882490dae091c02086f10de61c1c30283b9009d0146380822502d2490a027c245248a046412483130dae091c3c887d10082013c1f28227001e1ac2027ccb10bd2316497e8cb28083491418986d702aa0cf201ac03500820642025c2ef0c5a4c4c3cc80499e1e09da023c9ad000100f6312869e806b00d467b8cff008e13443198bbb18de01dc01e84d2806b00d41238b52808f33fc0248c6f006a2d4c023803d00ee23ba024c049183e0dac53883132589012667f80771d7618a467d4047848e33da01ac077009633f43188c1f06d2011c01a80418082227463740358092012c67e863100ee00d4322804118de01945dd86b90d7633fc67b811d135a17fc9068e2a806b01046378bbb10be390c67f811d241a26b401a404b80ee012c67b8635009e33fc0248550809f0104637835300ca225c36b819080970104637871f0c72012c2fd8e8d1776047490686870069012e67f86bf00ee18dc718804986d2307a023cebb19fd))) (q (ReplayFast.packedGroup 6 0x35f42a080431976293c06f8a06806316942a086db0eda157441881010062007c18d875c820b317c9a5402b89b214dc01581d101531be475f8da08057136429b80fb0dee002c05481050056007c01984910212281c6d086430912169446a87c10c7a32ec06fc0df07a50426542854b19cd041607d800b09b214dc0828101820217cc24441019afa368408085a5091102a607d800b09b214dc2a08da11afa17042de864301520404082c54d0951040640087ad07a502a62e085c3092202a40cb876d0aba19741d9846d0b16107c0b6916681f703ec210807701fb136405d40fb80ee136491580fb00ee10748a893dd0d7e0edc6e591fe81f7108407d80770a8213643f49235024a11e425986bf076e372c03b84d90d72302c37e91e51a5103ee6e08421002601dc41180fb09be22bc20e9151076e223a07dc07707020ddc5e3892318f503de48685e905d64b22028c2cf00a103d61aa8d9881e740ec8af81531fc103c64b9886f135d03be1b686350f2a266498940ed8d761ff2073c54126750396319882301d1038e177879280830d2402040e1830e1402036c06d160902c672b80b081bb076406e40df8d8a185206dc6f70375034e1e8824081a3152444440cf9cae083a065c5ad11fd031e12386b2818b082c03b40c18c4a36da05cc03301f902c62ab8328815b395c15540a98a9e1df2050c24b0cc1026e2a484708123015c0d0406d9cd624cc56e405f8692092201ec9210069004e01e893700be2ff40368c45002630f42688913068a4d249a5810b10ba208c0488edb017a00d403b91d904d2309a048c05f17fa01b46228013187a134448983450e3e023e45382cc802701b4622824b048e2cac02f8bfd158e00f449b83510026198462193eb188101e61b880a880db017c5fe811d187e0d4c563889d171201a64d6806680bf2e9c563838d007a017c622934b10ba219c3ca878900d230f41238b2b077a0ba49be86371d760aa403b81b1083a290a034c05f188a4d2c42e88231dc6310202fc03d0692017c6cc8c3d007a0d2436b889718860c4c2b88c3e80bf2b1c01e83490dae225c62182ef071a091c2ff883a807b00f462280691886017c03b80b900ca091c59583bd1bfd01a6563803d188a017c93a8c0f011e30fc36086e110b60c0c43187550ea61e7442e87f700ee00d4498893500f2309c287892107d2163491084c507760f1407681e500da01a413c840d04fa0b04129845b0bbd01a65c48133021601a44b0406d87d209642ea827904ee174c162846900da16849484079981e1ed403c408f80be00f4622927500ee00d405c893723c60edc372867510ba309c3fb875100ca1bdc1c280a0807b02e401e808f187e14a4593408f817200f42fd8c0f0522309c1f4808e807b024461f80ad013601945fe83bd007a310204dc093158e310c59582eb060e0d5488c409198862b1c0568b2b05d602e436985f10122026c183834f223102b612380b8807b017c01a86bd00ee02e42fd8ac718860bbc320803c80bf017c62280c1016202e4032824717fa2cac72b81671485017e02f80b90bf614a473880ac81830304622865f0182311426c80c5015a017e6218c0f02560d5402f40c59bfa0282060c4d9181e137c61382290172031412180c0818b48dc240811b028603143548ece818b042429684d4818324dc6088870817330f435d806517fa02e4622934b10be02c472b8a4306de4f7c31986448173019499486d7014a303c61e803500ee0d240328bfd126e395c521836f0172309c26d82490e6e310a05cc34910c21d2c48584f88163019405040ad815a30f461f8b890a0a2b1c0588601181e27e441083550e8e1fb43688c2681630d541a040ad8e2e30fc5c485fb0c7209ac74d8c0f184e0fa456386871bc502961aa831c81432e9c5fe409b8da64ca4048c899245d01e61fb80652651016e09081310cc101662cc87f2804317c42e6401d8dfe1e241c881f726e9002e31c821b00b20244010805b0016204c00e80ad048e01e499c80a5271e025e1bb84f080f3008405687b50085007603282471be1002e005805b003a008404885ef00b20194123884d00f21be41fe407980420164032824700b6213435f8078811b4f9c42e400b8016023404b40798686008202dc01d0bf6384a010c091003a17bc2fd8059001602340268e1300b62a9c5368a7b152200841df897910721fe4050405b803a17ec7098091263217bc026805b00f20164005808d0c721c7405880b91a82337468583e9077e1af469380c1018a091c04d8dd713c20e5426c840309aa3c7424e40c580ca10ea060c01d0bf6024402c85ef009a02c405c8bf3011a2dec1bd8251195502e631480b919ea2bcc2458bc2817318a498c80b913b20efc2158aeb03de2ed205cc629017225345ed827306f6019434c40b98c5219442cf842b12f24b4c05c883d03523fea058c01d0bf617bc02d809100b2002c03280b0817310ac4f08d7b12f102c602680b119ba0fa45598d26816301342cf865101622acc06340b186de01340588ab3060102c63148ddd0eae0ddc357897881430e5404bc4d90b15016e005805b08aa4be44368f9708ae464202dc01d0bf617bc04b804d00f20164005808d00b619f4058858b0142021428c82b70b82182c07f823708ba02e40f3816102d609d416082591d7a399c75840a1811a) (q (ReplayFast.packedGroup 6 0x26841b786250cd9044608b8719000a02040428083022204dc6c58621022a0a640058021138213f462789a0826f020404289bf0a8e313c6da8525133e133c4d84115810202140418d8b1b7a18844fb89b90532313c36985f5244a266a088c117010a020c3b882470222362c31089f70fba0a62088c00500e625dc4df89db06de151c35d86330e1d00462aa8238800b0014039811b00220ddc3a0896680231d040094005810a020c0028d8b107e20f43ab87730ed200340018110801b027c039889506ee226a002c0730229000e3128011001a000c040808500fe020c1b7854d0d9e37742288ead037211cc00283c8822301cc04f889b0a9a18a408b8111010a01fc0418d8b0c8620f44b387690e32153c0ac845108a6429c4ae8473131a25bc36485890b3220da08bc94b00e60ddc4c0409f813e045c72b8918822f045c04fc073013e0492098c37711ad04be48f838111e904a61bb893a824b259c090c3770025046e4be8377129104564a2837712ed027e38c8557013e036c40f80db0aae132408d8f1706c604541b18f430e3201fc04193af10223dc47bb858907f2263208dc0db0562372208ac5331105036e042807f01061bdc6ad81151b46036c6d741159ab6359c37b932b022a126414a41159ab6499404280831baa38e43e38f3f1c7d027e38c808500fe020c04f8d5b265a368c71c932b1e7e35aa04fc0730236142c0918dc90c46068c04080830946045409081291a3a049404f82b320ae41442048ec48253048c49e41258aae06fc9ba41218b860f6208dcdc90a0e3d4a04fc09f001a020404290811d963ee44d39074822b01fc041895311c224344c3836d05d20a946ee4073822a231c03940db9cee036a088cea11ab501ce08a8085010627ec088812113ca002c4ff80731346046c41e8d8a80e7045409089e500e6044638587030c4627ec08888b1022a021403f808311a204844f28a4f001623ac4ff83711b160bac6c4412193f636f441c87a11dc5046e08a8721010202143b88c4f27ea270a088c1150222360208bc381129504564ea8113913200ea088c34512960e0448c410f854204260aa924481f713449944099813202f407d4099813221e407d4099821203ec35f8635052e16bc097810f013222e426c8466821f04bc281809882130a5c012c5af004903ee08484d11226042c087807701f618d435f934b1d76476c42e83690d361fdc261849b1cae28f2087c2970b5e25ac0848313068a4d4c925410982120db469c410d8c6a3aea084c6bf00ee18d471840fb83460dc431a82970b5e154403b80bd06e218d4179855121e2262c9a580770c6a217443388230f1216cc2ca810901de4f8407d8c9481df03bc9be410980ee043c58180fba346120a012c0fb0c660424012837110ed009608480fb1416295c1b682e9004a4d2a084c0fb143a18cc2a688430aa103ee07d8b4106ee2cb207dc6372382233c75d40bb90f248dc05d40df8c760bfc47387f4817702ec9db407b89024bbc43c80df00f60f2c2408e5901f608cc01b81430f5103ee91b84e901f6050c08d8d8710ca27c207dc87900f60f2c2408e5910d1032631d82ff090d01ee1e883b709d21204307830f1c823ed403d88c9008501ee36a80c913ce271403d89fc81bf1bdc3828b911022029a055c087011602241c988fb11b1019e28b869b01a100ee1a9871b0dea00ec3008064807739ac06f80fb0e3600ec3f386f500ca17fc0559241135a019c58040df81f61c6c01d87e70dea01942ff92411cd62f7201dc03b0e361bd40328e6b0bfe352201dc0bd01f6165c08480df015639ac01d809b88f6026a084c0fb0e3602ac7149241179a26b4033806c820b1a844f740fb9cd61c6c37886a9064603ec095803481f703ec38d8e29015603f67358d1681f7037c38d86f5015611ec03286010bfe03f46ab869701f503f605580fd0e361bd403285ff1cd6351207ec0df08f618b407dc3c70d22034206fc71b0de21aa499f40d998520ddc63e40bb85e62e82046c6270c4a3482015c0bb011a137406c802b06a2360406f80fd14ee03ec61040fd81be02343618dce81bf00ac06c83511b0221ac170808d09ba00c435c8d0114e6037c48e93d91b0900ae04686c309ba00c435c80431cae1b8c42e802b07123404539836f27cd00ae082808d09ba010c72b802b18ea29dc1b786331049023604680fd19ca04069a580e510b903f6082808d81fa010c72b80310d720e2468f8a8126960dbc04640fd9cd6036207dc633087d00c601880d900161f0c01582471cd60c1475d40df8e421862018c03101b302ec06c86df0cca228c670865301be010c4b58317048e092c0ae801527d6028414340df9cae4d2c4da885d06e2208c0ae8ee3048e0c5a06cc02b01b2091c05d86651e6e0c5a06cc0bb0056199406c815c817704ac05e8d65008502c672b8042805703ec01580a99cae2284021403189b202c2015c02b130a02a401580fb09b200c436188131b960edc095825e806300ac0188485015300ac054854d0a8a29f2054c02b01f6137426f854d0a8a299454488f914dd00c654185471a2100ae26c86df005600c405d819480631be475f802b01f6019407e84e10c1a0434071800b030100ae07d83b5005603ec37b80a91b4229d40058d7d0c86037c9a580310eda218c52384b70eaa167c73e40df8016) (ReplayFast.packedGroup 6 0x8b401880ff00ae00dc032808b0c12181c707826d1c2a027c0148247015e0254051805d00ea3582045c6db06260154007822500ae00c4116808b0bb21adc399875d06261ed401b805700ca0c8c085809106ee023a048cc6918ba18344278c58811f30646068c090356213a045c065011501561fa8313006200dc02a8655013d01569228e5700ae019402a8713021625a401b80310256143c0488ce100ee44f4364817f1f12113470f80630b45015601b80310626091c32a8606806f0c4c36b833b00aa003c112803101fe08fc189832300a6091c36b805700ca023c383870924361c5c37483b907ce18142ec81c70eba00dc43982090ae622bc74885e6811f1b5c189833d0dae0424378405580aa1b5c18989750675015602b806500aa022e455895480ab015c032852901ee0c1c723814b00ca14a4183805701ee00c436b80570626092c12185bb0eba47342b988af222d00c61a38313064604640298879014a1b6c02b80310bd2023c02a8e57121a0194731915f011608fc123879101564464177895518d21f840e3860c81574da41ef40a58062023c02a834700ae01943da808b048e150a045c30701ee4462018c05700621ed40478055068e21e48af80ab19c100c643c834706260c8c36d808f00aa398c8af8031048e1e448a087b5005604b2018c08f068e457c731831306460464029887900aa1b6c02b831300ca0cec10689710c72169401885c523c2022a047c08f068e043a047c08f068e0c4c191834702aa0ce2047c0570dba1b6c36b8e57068e0c4c032800f1c1e385419b8e01015e02fc047850f06460f8c05280ab8016150a052c90d0bd244641c982ef17e9023e095821f02e901d63288cca80bb264402bc34700ae117402b8313001e023c03a924502a205a485f805d013f181c0058608811f0c4c3984075844e003c1fa897f0626015c191815102d204ac6c9838280af01d41a3808f02660c4c02b82d3044a3594085812b02aa20bc36b86db0c0e029203ac08f068e0c4c0ce808f068e04cc1898065044a027c03a83af0dae0c8c085815503c602968a58efb080603ca03ac06500ea023a04fc3130db60ebc03a408b8b82027c3a44075868e091c18983231326053c2e080890116021c97d8074813f4bec055408f868e0ce415086db0dae078c0078356810b029409587b8803f007c00a40838142092c00a408192f6323a03fcd751a5101f696392b9167901ce286803a80d71b4c29f404984b2011e1aa8046808b0d4c08e80468043227460e4011848e1074008860f11da22cc4e283351ea100461e88a0c801b0dc402240058c5621f2001c00310ba0032001c0110042091c024812b00d6203c4118005071a000c36f8081010a02ec31989290b7236d41db8535125901ae094800480930ddc002401180220124010c795004204c40024049800a091c0944021800a01fc041836d142900463cf806b000a0ddc4934005800a00369a58002800b0014001885d10461e54006801100421c7c03984d1068a0122039c06524de0214041893b070224241a289db013a188487d85f7053101ae042807f0c6636e2024c08f122500864a4807f0106008411f806b11d20da415340218006277c2689349049a18cc024401190ba0084008894900ca4d241238913048601ca008c85d00421e5403f808300ca4d241238913048601cc00888e880e701f42d485fd01f20a4c82d4021848e1e5401089490016004a010c0210702234a010c07f010600461b48a14801b0014008800309a20034484838112750036123885d24de02140418d8b10ba1e544728631001a232a008c00510ba208c008862d0042012606d807d0102021403f9349068a0c4c489823f121e16cc14c85950db61adc01b90671f0a07040cd40378db64d4408f8036804316bc040807f01064d241a2891311223dbc8278e7903824c72008c85d0f2a0084123804900222392024c07f010618c400682a706d222da010c01113b5003603f80830d590016001807f010600144be800d11ba18c445d82eb269621743ca82a28023000c04280831d6a4d2a006c91f000604bc002897d00fa020404280830626091c4b786bf269618b442e87b7101e00341b286fd047e091487891db0532165434d86db0a4e1d744af400d800a25f4001824712de18b435f869d23b500164b3800b12de000c4bb934b1ac636f2001c073000604bc0398003022e47344b34003800604c4002800d06f622d2002c00d022e00441aa837b00fe241448a800b00120014484401185d2045c1aa800300e619ac183809f00fe411c7bc400d8006045c04f807301021b5c006866b05da0c1c1a4831320be26ec19e400d822e00348e689d0801b045c36b800d06de01fc0418349062614a48468299002218d42cb92e50b65004603f808311860ba414f87ab0f360122002c2990b2e16da001c00300e60492001c1170e3200340028081010a020c088883d0ee204dc00180210a8e313c6da801106de18a430f4011822e1c64039895900222572010c00500e60214041895f13720dbc2a68eac8007001400681170e32044441e8771026e1da441f87730eae01cc005802112be000c4e040218016001400681170e32044441e8771026e49bc425874f00e601f404080850a8e313c6da85270d2604542aa84fd01a608e401089690236095c14c411592b2)))) (q (q (ReplayFast.packedGroup 6 0x360038c3b0702395c5ed40099cae001e004801500e6001c00e8035002a00240068d75002200845e886bb06f62cf4035807d123900860108bd2801b00d40088093007e007400380411916073c0068b3c808300fc01a801d000e0dec58c8bd51b9a003201fc085002900d600380150022017c1a4830700fa391c04286d72576014c3da8493049900760038015002228245448a5514360ba41bd8a3100be0c1c54785e3007e2a2a003c01500120044022800715f600745e98021009234c2010c11d0101007603f805f1a6a18bc57d889d19120bbc698865f0c9200844a38672800f00540228035008e001c2108041113a0d2436b865f003a0c4c35d8af9009617746454041800e2be40598035008e001c0208421008a08043a38015001201cc5cd8df5191501060208014800f011c01a80150012141c38c803b2486013c2aa80b7015600444c780150012141c38c9243007601140538387000d02ae00a80090a0e1c64921803b0175029e008898f002a00242838719248601141eb8006809f005400485070e32490c01d8035008a02cc1cb84751915007669d847519e5001e01d86bb04021d1c00e800719150076177801c808f00540048601008e0d546f34047802a002402380850ab5011e31d86011aee029c4088ee0806b002400a8d75006a17e42d592f6806b35d408e8c86802b004400a80451a6e00d46488047153618cc05e804e808f00540558681008d02ae00a80110c6634da023c015006a324433d8015006a32440088d370012011402380ab0c76023e16e82ff100617dc1ce808e8157350c076884b0ce6190c6a0404f99ea0f1c9074047802a004469b8b6b0d7624745484035802a0ddc61d4009802a02ac0518011008a02141aa80cd09b200d426d80470012343c1408d28808f2bd41408af880130d5401880d50012013c044804704b22f1206ac0a307860d5407880771a5a18b4907403586aa02140188034819b0d540428031019a00d606a86d3135e00d206acaef1772012467740cd80ca00c40668a5506f628c2066c54b0146033402286330a61033603280310022024e5e9808186f6322203ec07d010101060368d3b00922f62008c247002a024c066804116d62a4457f8d4300220bac1958cf48083033404980730082231405b4041819a09ac06a804501b62cf456b80410d7a22a407a8c8a81b703341bb837b118a2e1a06ac5490a9a29ba066c06501aa03341c340d580ca00c404980b70126019418380a3008a01f406684ab08e63762066c03101670dec9f240ab806201949114093802a024c0058d2e802b02ac35f8015019a02cc1998bf11b5a0bac371842f10ba1e5422440cd8d7e02cc210800b17da373c40940b3802a011475d40158156011405980150c6e2ca2059c6f90d7e4d1492e401581561a0c33580b301561a0c1258375048616a400a80ab06ee1f7a055c0ab0c66011475d80ab269621744118ee3102502ae123804501a6091c61980ab048e0332069cbed1d7503361798bd3070230ca055c37701563222065cbd727d62c62059c065006202dc00580b281772b5c1bd8abc81672f441bd934b10be091c0598a54816f323c1bd8bd8816702cc1bd8b3c81671ae403c4045866202ec1b58ac517f602cc61d889d008a04743448b86816702ec1b580b7016630da05dc3310176295454480cb15224d2c42e88231dc62a32065ca09113a011408e8a3104b22a2a05dc247016e286c1b58b28816f0da41b88a4081674d2c42e88231dc630cc1238b28815f2d9c5b2825d155902ae1238345013a037c4c740a58d761af45848af3002200c2051c0310851027e0328031008502563148c9c812702542fd8092812b017c04a82470e2e17ec31c8b270d0e4b341aa80cd0e8902562fd87171afd024605980b70af5023e4d9823f1f81022e111868c811303f463f83771855015e22782cc80a321e407d4037806e091c6388051011231dc0208c79269621745288cd31e7a2fda028ce57072d010601b839700822b4a01bc0371672022c6398397011231dc18392cb007f0d2401885f9223100de0478c71011231dc59c8631011631cc1cb832512ae31e49a5885d10c6216c411879d0e6a0c0c0188ad325960fdc44387fb0cee1afc327864d0c7e476c9c0827d0b2a1a6c2cd859d049e035401f805104ce3d2c3c7930f18d6015c01b8567026a131a047c3970116021c639408b811231dc324808b18e2091c04485c718ee2ce463a820724de212c4438ad28117022463b808b18f216141cb86d7049e0d247e6408b8c5a43c2044c08918f2022c0478077162627b475d408b8122091c6384089811231cc569805f011502461cb809100be31e2048c089096231ca047c08f18f24d2c42e8823001631c40448c730b2e18cc2d9408f811231cc56991cd011701245cb4089806a002c63887dd18f21afc6e78c7480ab076416180dd0e220152043c031068e009a03ac2ff069501861a28234802f36b49f588128007000c00b405d80060e2a02bc0030c25015600187a4806f000c96f4027806e16942f980cb1396452c20d85f3001e3bec2e19159004e454c23683b2804f035422c85f300c20fdc2e3938d0fae4b5c9098055063208f404490fb004e41ba02ac5f31cc626f402a83d5010e260a02ac32501d6040c08390190b6a41ba01bc5f3117d00c61a38ab700aa) (q (ReplayFast.packedGroup 6 0x9c0118e63089e00ac38689e322be4b1400f83e302aa02844d2855b005e0244138400d8012001c00a8623002e090c125809f1d7603140064017800e091c00483bc802b001c1238009002a150400b8ebb048e0ef200bc0970fbd005605880070486092c123809f0012005400b884d013e090c12380431d760dd450880a0802f031401040158dbe1c8c5bc870d0dee21342108eba8013001c00580110d7e02a40048015008600945bc80171c62021c36540178666005c5f84025802a002405480070022027c37580430d7e002c043802516f21b2c71840158d7e004400380a9001200540058b791c62292c35f8011000e02a4004801500162de4718867b0f2620a200ac5410df21bf404f800b005a4fdc27d802b002900b61e98d7d27d63682012c3d3095a222c6be4009848e001e01c802d000e0094023800916e2034a01cc02d000e009400480bd119d00b600380250012291401e802d000e009400880451d7600440128007005a00f4020800905f2152c54f8a1f27d600e45504045808200245aa8d011d764fac17c80391a05010603b8009148a3aea01ec00716e100e61d8809e805b001c0128009148a2dc4015938f001229d2003c02526962174003802d0072002454f8d010a961ae44c785cf188d00e60038039013e155400489dd09f6345411f8214807300246a3402d800e00240128c47008a0ddc0308c9c800f00440128049000e027c9a5885b10f62174937880f052e002435c898f007a00145f68039005a01ec027861b00960104539404f8d7e15840048c49127249843c98643085647742b182f1045500f64c7934b10b621ec004854f009e312401e92610c861c842e8855d0b1205c41cf404f931e002402580e3087e39ac52c404b801210fc5504039800a12942af81ad0a4500b600486b9150230a4046861a800f012401280090c7600b4003808f008500b602480750c76012410d802500122ccc5f68ebb007200b2024c009004a2a4c9a5885d0d72004c1b593e6808b010c06493b905b6200a012c025001201146248e5700122152022c0b11142004c05881e1008a395c004838117c9011645080090f260b848688913013a0d141cc82d905750106321835c807b00246238c4901c62ffa01cc00906ee0252016c629188d009672b9295008500460128043004a027c00f802d048e092c12180c70b5201b47358aaf0c6202f403b80111d7500b60048e6b160100960128913021602f49a5885d0fee1ed47358af700ee00f2012d34b10be395c00486b9004a2b64502824700f22aaa012c009004a0ddc56440259cae027c1238a01004a23e40058659140e3aea012c2472696217c72b86b9141601e4557402180ee016c1e8817280230da4009400d8a822f7c03b4009801a02f4004400d808621e4004c00909a204041cb4009a696217441187f70012246c03340099cae18cc9a5885d10461ae477180091b421a82004c009269621744118ee30dfa0032004d34b10be002435c80111cae0404319802100ee24fc3224021a696217c35c8741000a24fc960401180c20022006cc2114ee3cf468440098012003438f84d10b5e244c1a28988801b4d2c42e88231dc600943168011001213449a5885d10460c942d786df26920d149a9824d1122376c2dc8001005a088404590fb0c061b6c01087970fb600e431f800c80734d2c431873504aa00e487a4021a69621744118ddb10c61cd43ce832504c6099c172802127ad0096008800909a2244c0858e57144a02f45ac854b0f6a47645af4011813239ac004c01100120262008c01100122cfa008c3770026002600880091cae0042004c5af0012155c2848213024605dc0564011804a18cc35c80412696217c42e8823002201142dc40118022012c5098cd30091012e008934b10ba010402580e5142d012e9a5885d00960ba4225404ba69621745018a0711b500469a588670f122174008804b01de281c0a3404b87a64d2c42e80410d7224aa008d34b00222172024c0410219011e460809e808b0edc1e092c101461d940024041808a01049a5885d1cae0394186404180822c42022c0510d7e027c27d86fb0dc6217441180e110990106192896a807f18cc074403589b6028a014cc4b006a1ed401440359db2328401f8be912260d1401a8565000a312c72b8aa3033e06148368e6b0ae500d601a803f17d100d676c8ca112260d1401a8d4b0e42015a01aced919424d241a28913062600d44f38d4b0a9e1954116852b0172224a01fc381189500ee1928069009900d66258e5700530e045f44021858a0b3c13b401da27e44e428e9064802b0f443d3938f0a8a0012008c0e5006d00362f5820d0bd9002600380fb05e6033c051800700ca36fc1cb400780ca2e82002c005000e00243ba400580ca00140068d75000e141c01d8c8b0e32490c56b8049173500360038c8700e6001600680050012010a003c00901650016002800d00121342002c015003a001c006934b10ba49bc123801116d234fc141838100ca00145ec80211a75001e006934b10be091c00386b90cd6496c0148721042e0e7c5b383690c8a02f42a48cf0805334ac321838115f200349a588630e6a091c44380cb015e00c4010c345004d007600a8247001a007461b8ac527d62ca200ec015000e30e44978029062a4b1200ac007114234a2008d295000d) (ReplayFast.packedGroup 5 0x241a28019004e013432480050d7a01cc7328e61007a506c42882eb1c8900160038009001601941a28019004e013432486c70626244c006801500c2004c01586a125560414425855d0e121c8433982e10732053c43a8da70512001200cc00b001a002400a8313068a001c00980610052010c02693530ca900160288004802f02fc91d401580160d4410881230b7e006c41a8398802700b400588a100ed003600a8007048e00a432186a7001a01dc00983591ef50036003800b0012091c0148ee310460d1439080c0801300241c0801f0025002600f802e800f007c02080170042007c004802f00161c7c004830905aa006403280070cb62c6a004c00b05aa0024005806505aa012c006402186a2002a00fce6b0015005e0058e6b0065002e005802500a601d400b801f0041005e00b807500d600ac005802d004601d401686bd005619143d08247007e00a2011c03900b61af437f877f0ce1005e03c836f0d7a01d4016802b11e61cac3cc87c910961fe430e8313006201bc1778fbf03f20d1c3da837700920df423d8063093e238c02686db004e0cec014824f0aee09ec32680028017002c1238029002e008c03a802d00d60f1c0158044802f187472b800b048e105400b861d00d600ac01680530e1e1dac123802908fa246c068401786ee002c023804f0e3a015c8fc400b805601bc03a802d00d2002c0148415002e0f1c022401f86ee007a00bc03d006e169c00b400b80aa002c023405580160482015c07d00ce01541ba8637005601ec041806480fb18cc123802880f70ddc01c40598abe0222022c059002900960228377004901e60858d650c3901d672b861c800b14e4002406d8a76001202bc54f0009013e37b800480871aec2ee403b80be1b32016c06d00ae0ed40274015805a00541bb8042800f001c01d4029800e00a2039c00701490136003804c80df001c44f406d800e1a02035c0070ae901a6003821880cf001c1014061800e074a02dc00705ed015e003806e80ab001c5ba4053800e4e82028c007242d013e00391de8097001c4eb4049800e30ba023c007193501160038cac8087001c6554041800e2c1a01ec00716b500e60038b488067001c6aa402f800e2f8a016c00718a900ae0038b34804b001c62b4023800e308a010c00714c1007e0038a4c802f001c53d4015800e16c2008c0d700a9003612187e5006602844c5400992261c7c4c44007801a02f4008800900ee001c12386bf00262db41f8818a8023395c006809f000e0d140138247001200549a5885d00ee004435c801716f21a8200bc8290ec2292a00ac00d0012001c31c871f013e0c4c1a289130bfa))) (q (ReplayFast.packedGroup 3 0x1b44ad801d0016003400980150006445484f906b0022061402e40038006241a00ad1470006426a009c3ed0185003661680d9099a010a005c00100b23a446a64009800a23140184007a652000600280091bce001c6ba89ad0bfe141c87f8e6b086e1d145d0800104b2002c94c8b11001a0d6c00289e910561e2438c8fbf01ce010a006c5e31749002e00280071cd600246ba8745086e26b4000825911e2379c2ff8ba10b2e0a041d087190a0e1bc43548323021601c404d8396801300140038e6b05020e84042850b135e0e5c36980350dce451a003d1cd000b001c00288790c39001e05e80058016019400680070cd6) (q (ReplayFast.packedGroup 1 0x17c19d8031064a38540a48e57010a16ac0a2850d0282066403b803b0e021c240078e0f045a380407f92bb016a0af442b8017024e48041028e7b1206) (ReplayFast.packedGroup 0 0x28355000a044c002800700623664002800706261b5c19e80090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40465 : (runProg 6 (evenMask 217) (s40465,get4 s40465 0) p40465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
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
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h38 h48 h52 h63 h64 h76 h82 h84 h90 h93 h94 h99 h102 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s40465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,Z7237,(R u1 Z3 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R Z4904 u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1825,(R Z5516 u93 93),Z1825,Z1825⟩,⟨Z2709,Z6304,Z2709,Z2709⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,Z7384,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z5023,Z1028,Z1028⟩,⟨(R u121 Z2112 121),(R Z5621 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,Z6660,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z427 65),Z4340,(R Z7669 u99 99),(R u65 Z427 65)⟩,⟨Z1224,(R (R Z5172 u48 48) u84 84),Z1224,Z1224⟩,⟨Z2282,(R Z5775 u117 117),Z2282,Z2282⟩,⟨(R u126 Z3195 126),(R Z6858 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,Z4463,(R Z7813 u52 52),Z599⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5419 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2484,Z5980,Z2484,Z2484⟩,⟨Z3458,(R Z6993 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,(R Z7270 u52 52),(R u65 Z22 65)⟩,⟨Z811,Z4932,Z811,Z811⟩,⟨(R Z1870 u104 104),(R (R Z5547 u93 93) u117 117),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2745 u61 61),(R Z6424 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4082,(R Z7450 u28 28),(R u7 Z304 7)⟩,⟨(R Z1098 u18 18),Z5044,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2164,Z5641,Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u61 61),Z6723,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4372 u93 93),(R (R Z7713 u99 99) u104 104),(R u90 Z476 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5219,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2316 u61 61),Z5804,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3306 126),(R Z6879 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4579,(R (R Z7832 u52 52) u99 99),(R Z651 u93 93)⟩,⟨(R Z1658 u94 94),Z5438,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u57 Z2522 57),Z6052,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R Z7028 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R Z7292 u52 52),(R u1 Z40 1)⟩,⟨(R u82 Z897 82),(R Z4971 u93 93),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u38 Z1928 38),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2826,(R Z6488 u52 52),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4162 u48 48) u84 84),(R Z7482 u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,(R Z5680 u48 48),Z2209,Z2209⟩,⟨(R u57 Z3020 57),(R Z6762 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4404 u93 93),(R (R Z7746 u28 28) u52 52),(R u76 Z522 76)⟩,⟨(R Z1392 u95 95),Z5241,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,(R Z5833 u117 117),Z2348,Z2348⟩,⟨Z3357,(R Z6899 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z683,Z4639,Z683,Z683⟩,⟨(R u38 Z1724 38),Z5470,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u82 Z2602 82),Z6124,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3609,(R Z7075 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7346 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z4989,Z940,Z940⟩,⟨(R u7 Z1992 7),Z5592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6561 u28 28) u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4207,(R (R Z7595 u28 28) u52 52),(R u71 Z363 71)⟩,⟨Z1182,(R Z5128 u84 84),Z1182,Z1182⟩,⟨Z2256,(R Z5754 u48 48),Z2256,Z2256⟩,⟨(R (R Z3092 u52 52) u64 64),Z6821,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4440,(R Z7765 u28 28),(R u76 Z582 76)⟩,⟨(R u31 Z1459 31),(R Z5285 u48 48),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u63 Z2415 63),(R Z5869 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3417,(R Z6939 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),Z4684,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1763 u102 102),(R (R Z5490 u48 48) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2657,(R Z6228 u52 52),Z2657,Z2657⟩,⟨Z3670,(R Z7168 u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7245,(R u1 Z7 1)⟩,⟨(R u76 Z790 76),(R Z4913 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1833,(R Z5522 u93 93),Z1833,Z1833⟩,⟨(R Z2717 u84 84),(R Z6324 u99 99),(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3914,(R Z7397 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1047,Z5030,Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2927 u104 104),(R Z6676 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z436,Z4347,(R Z7678 u104 104),Z436⟩,⟨(R Z1231 u84 84),(R Z5181 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2286 76),(R Z5783 u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3202 126),Z6862,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z618,Z4478,(R Z7820 u99 99),Z618⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5424 u48 48) u93 93),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R Z2501 u104 104),Z6000,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3472,(R Z6997 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R (R Z7276 u52 52) u99 99),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R Z4952 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u38 Z1877 38),(R Z5553 u93 93),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6440,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4094 u48 48),(R Z7463 u104 104),(R u71 Z318 71)⟩,⟨(R Z1102 u18 18),(R (R Z5059 u84 84) u93 93),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2180,(R Z5647 u117 117),Z2180,Z2180⟩,⟨(R u121 Z2957 121),Z6732,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4387 u93 93),(R Z7717 u99 99),(R u76 Z481 76)⟩,⟨Z1355,(R Z5227 u93 93),Z1355,Z1355⟩,⟨(R Z2321 u61 61),(R Z5817 u48 48),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4595 u48 48),Z7839,Z657⟩,⟨(R u1 Z1674 1),Z5444,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),(R Z6061 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3528,(R Z7032 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3825,(R Z7302 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z909 82),(R (R Z4975 u93 93) u117 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u38 Z1939 38),(R Z5574 u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2830 63),(R Z6508 u99 99),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4172 u84 84),(R Z7488 u52 52),(R u7 Z335 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5109 u84 84) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2219,(R Z5688 u48 48),Z2219,Z2219⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6772 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4411 u93 93),(R (R Z7751 u28 28) u99 99),(R u76 Z529 76)⟩,⟨(R u90 Z1424 90),Z5245,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5840 u48 48),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3375,(R Z6907 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z699 u94 94),(R Z4654 u48 48),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1736,Z5475,Z1736,Z1736⟩,⟨Z2630,(R Z6152 u104 104),Z2630,Z2630⟩,⟨Z3615,(R Z7123 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7357 u28 28) u104 104),Z141⟩,⟨Z958,(R Z4998 u117 117),Z958,Z958⟩,⟨(R u7 Z1997 7),Z5596,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6604 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),Z4243,(R Z7612 u99 99),(R Z386 u104 104)⟩,⟨Z1193,(R (R Z5134 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2270,Z5759,Z2270,Z2270⟩,⟨Z3114,(R Z6834 u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z587 76),(R Z4444 u48 48),(R Z7797 u99 99),(R u76 Z587 76)⟩,⟨(R u62 Z1509 62),Z5289,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2423 u48 48),Z5902,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z733 71),(R Z4695 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,Z5497,Z1773,Z1773⟩,⟨(R Z2663 u99 99),Z6248,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3677,(R Z7178 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3737,(R (R Z7250 u28 28) u99 99),(R u1 Z14 1)⟩,⟨(R u76 Z796 76),(R Z4923 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1859,(R Z5526 u93 93),Z1859,Z1859⟩,⟨Z2729,Z6340,Z2729,Z2729⟩⟩,⟨⟨(R u38 Z267 38),Z3927,Z7436,(R u38 Z267 38)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5034,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2935 57),Z6692,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4352,(R (R Z7690 u28 28) u99 99),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1250 57),(R Z5208 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z5792 u117 117),Z2295,Z2295⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z6866 u99 99),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z625,Z4495,(R (R Z7824 u99 99) u104 104),Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5428 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2505 u104 104),Z6016,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3501,(R Z7009 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R Z7283 u104 104),(R u65 Z31 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z4958,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1897,(R (R Z5559 u48 48) u93 93),Z1897,Z1897⟩,⟨(R u62 Z2787 62),Z6452,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4115,(R Z7470 u99 99),(R u71 Z322 71)⟩,⟨(R u82 Z1109 82),(R Z5070 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z2187 u122 122),Z5666,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2961 121),(R Z6741 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4393 u48 48) u93 93),(R Z7728 u52 52),(R u90 Z486 90)⟩,⟨Z1375,(R (R Z5231 u93 93) u117 117),Z1375,Z1375⟩,⟨Z2334,Z5823,Z2334,Z2334⟩,⟨Z3326,Z6890,Z3326,Z3326⟩⟩,⟨⟨Z667,(R Z4607 u117 117),(R Z7847 u104 104),Z667⟩,⟨(R u65 Z1703 65),(R Z5450 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),(R Z6084 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,(R Z7048 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,Z7335,(R u65 Z68 65)⟩,⟨Z919,Z4981,Z919,Z919⟩,⟨(R u38 Z1948 38),(R Z5579 u93 93),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2836 63),Z6520,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4183 u84 84),(R Z7586 u52 52),(R u7 Z339 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5115 u84 84),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2238,Z5693,Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z6785,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4422,(R Z7756 u28 28),(R u76 Z574 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5256,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2380 126),(R (R Z5847 u48 48) u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u94 94),(R Z4663 u48 48),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1752,(R Z5481 u48 48),Z1752,Z1752⟩,⟨(R Z2635 u52 52),Z6176,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,(R Z7136 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z7361 u28 28),(R Z163 u12 12)⟩,⟨(R Z968 u84 84),(R Z5014 u48 48),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5611,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6628,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4316 u93 93),(R Z7624 u104 104),(R u1 Z398 1)⟩,⟨Z1201,(R (R Z5150 u48 48) u84 84),Z1201,Z1201⟩,⟨Z2274,(R Z5764 u117 117),Z2274,Z2274⟩,⟨(R Z3120 u122 122),(R (R Z6841 u28 28) u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z591 76),Z4450,(R (R Z7801 u52 52) u99 99),(R u76 Z591 76)⟩,⟨(R u62 Z1520 62),(R Z5299 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2438,Z5930,Z2438,Z2438⟩,⟨Z3441,Z6974,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z4702,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5503 u117 117),Z1788,Z1788⟩,⟨Z2694,(R Z6268 u99 99),Z2694,Z2694⟩,⟨Z3692,(R Z7192 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3753,(R (R Z7255 u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R u76 Z801 76),Z4928,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5530 u93 93),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2740 u61 61),Z6408,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R Z296 u102 102),Z4069,Z7443,(R Z296 u102 102)⟩,⟨Z1078,(R Z5039 u48 48),Z1078,Z1078⟩,⟨Z2157,(R Z5635 u48 48),Z2157,Z2157⟩,⟨(R u57 Z2940 57),(R Z6712 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4363,(R (R Z7695 u28 28) u52 52),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1276 121),Z5214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,(R (R Z5798 u48 48) u117 117),Z2306,Z2306⟩,⟨(R u126 Z3302 126),(R Z6875 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4564 u48 48),(R (R Z7828 u52 52) u99 99),(R Z646 u93 93)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5434,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2512 57),Z6032,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R (R Z7020 u52 52) u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z35,Z3805,Z7287,Z35⟩,⟨(R u65 Z853 65),(R Z4966 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5563 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z2809 126),Z6472,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4138 u84 84),Z7475,(R u71 Z327 71)⟩,⟨(R u82 Z1121 82),(R Z5090 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2196,(R Z5673 u48 48),Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6754 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4397 u93 93),(R Z7742 u28 28),(R Z514 u12 12)⟩,⟨(R Z1388 u95 95),Z5237,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,(R Z5828 u117 117),Z2344,Z2344⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩,⟨⟨Z677,Z4627,Z677,Z677⟩,⟨(R u38 Z1713 38),Z5465,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R Z2586 u18 18) u52 52),Z6104,(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3595,Z7062,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7340,Z88⟩,⟨Z926,Z4985,Z926,Z926⟩,⟨(R u7 Z1984 7),Z5588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,(R (R Z6544 u28 28) u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z343 7),(R Z4200 u93 93),(R Z7591 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z5121 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,Z5700,Z2242,Z2242⟩,⟨(R u121 Z3058 121),Z6810,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4431,(R (R (R Z7761 u28 28) u52 52) u104 104),(R u76 Z578 76)⟩,⟨(R u31 Z1449 31),Z5274,(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u126 Z2393 126),Z5855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z6927 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4675,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1759 u102 102),Z5485,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2643,(R Z6208 u99 99),Z2643,Z2643⟩,⟨Z3649,(R Z7154 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3879,(R Z7377 u99 99),(R u76 Z185 76)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5018,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨Z2908,(R Z6644 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z418 65),Z4322,(R Z7649 u28 28),(R u65 Z418 65)⟩,⟨Z1207,(R (R Z5165 u48 48) u84 84),Z1207,Z1207⟩,⟨(R u76 Z2278 76),(R Z5769 u48 48),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4456 u117 117),(R Z7809 u104 104),(R u76 Z595 76)⟩,⟨(R u31 Z1558 31),(R Z5307 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R Z2451 u127 127),Z5960,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,(R Z6982 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z761,(R Z4712 u117 117),Z761,Z761⟩,⟨Z1819,(R Z5512 u93 93),Z1819,Z1819⟩,⟨Z2700,Z6284,Z2700,Z2700⟩,⟨Z3710,(R Z7217 u28 28),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R Z7238 u28 28),(R u1 Z4 1)⟩,⟨(R u76 Z785 76),(R (R Z4907 u84 84) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1827,(R (R Z5517 u93 93) u117 117),Z1827,Z1827⟩,⟨(R Z2714 u84 84),Z6308,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R Z7388 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5025 u117 117),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z5622,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2922,Z6664,Z2922,Z2922⟩⟩,⟨⟨(R u65 Z428 65),(R Z4342 u48 48),(R (R Z7671 u52 52) u99 99),(R u65 Z428 65)⟩,⟨Z1228,(R (R Z5173 u48 48) u84 84),Z1228,Z1228⟩,⟨(R u76 Z2283 76),Z5776,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3197 126),Z6859,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z606,Z4464,Z7814,Z606⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5421 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2487,Z5984,Z2487,Z2487⟩,⟨Z3469,(R (R Z6994 u28 28) u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,Z7271,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4933 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5549 u93 93),Z1871,Z1871⟩,⟨Z2772,Z6428,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),Z4084,(R (R Z7451 u28 28) u52 52),(R u7 Z306 7)⟩,⟨(R Z1099 u18 18),Z5045,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2171,(R Z5643 u117 117),Z2171,Z2171⟩,⟨(R u121 Z2954 121),(R Z6724 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4374 u93 93),(R Z7714 u99 99),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5222 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z5805,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3315 u127 127),Z6880,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z652,Z4583,(R Z7834 u104 104),Z652⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2525 57),Z6056,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R (R Z7029 u52 52) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,Z7296,(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R (R Z4972 u48 48) u93 93),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u38 Z1931 38),(R (R Z5569 u48 48) u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2827 63),Z6492,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4167 u84 84),(R Z7484 u52 52),(R u71 Z332 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z5103 u84 84) u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2210,(R Z5683 u117 117),Z2210,Z2210⟩,⟨(R u57 Z3021 57),Z6764,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4405 u93 93) u117 117),(R Z7747 u28 28),(R u76 Z523 76)⟩,⟨(R Z1393 u95 95),Z5242,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2354 62),Z5835,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨Z687,Z4643,Z687,Z687⟩,⟨Z1726,Z5471,Z1726,Z1726⟩,⟨(R u82 Z2605 82),Z6128,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3610,(R Z7077 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,Z7349,(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z4992,Z941,Z941⟩,⟨(R u7 Z1993 7),Z5593,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u117 117),(R (R Z6564 u28 28) u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4235,(R Z7596 u28 28),(R u71 Z365 71)⟩,⟨Z1187,(R Z5129 u84 84),Z1187,Z1187⟩,⟨(R (R Z2264 u12 12) u48 48),Z5755,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6829 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4441 u48 48),(R (R Z7766 u28 28) u52 52),(R u76 Z583 76)⟩,⟨(R u31 Z1461 31),Z5286,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u63 Z2417 63),Z5874,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3420,Z6940,Z3420,Z3420⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4686,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1764 u102 102),(R Z5492 u48 48),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2660 u99 99),Z6232,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3671,(R Z7172 u52 52),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3732,(R Z7246 u52 52),(R u1 Z9 1)⟩,⟨(R u76 Z791 76),(R (R Z4914 u48 48) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1836,(R Z5523 u93 93),Z1836,Z1836⟩,⟨(R Z2718 u84 84),Z6328,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3915,(R Z7413 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1049,Z5031,Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z5627,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2928 u104 104),(R Z6680 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z440,Z4348,(R (R Z7680 u52 52) u104 104),Z440⟩,⟨(R Z1233 u84 84),(R Z5185 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2287 76),(R Z5784 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),(R Z6863 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,(R Z4486 u48 48),(R (R Z7821 u52 52) u99 99),Z620⟩,⟨(R u31 Z1574 31),(R Z5425 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2502 u104 104),(R Z6004 u99 99),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3475,(R Z6998 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R Z7277 u99 99),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),Z4953,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u38 Z1879 38),(R Z5554 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 Z2781 62),(R Z6441 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4096 u48 48),Z7467,(R u71 Z319 71)⟩,⟨(R u82 Z1103 82),(R Z5060 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2183 u122 122),(R Z5648 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2958 121),Z6733,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4390 u93 93),(R Z7723 u104 104),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u31 Z1358 31),(R (R Z5228 u48 48) u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2323,(R (R Z5819 u48 48) u117 117),Z2323,Z2323⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩,⟨⟨Z658,(R Z4596 u48 48),(R Z7843 u104 104),Z658⟩,⟨(R u65 Z1692 65),Z5445,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6072,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3530,Z7033,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,Z7306,(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z4976 u93 93),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u38 Z1942 38),(R Z5575 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2832,Z6512,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4175 u84 84) u117 117),(R Z7568 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2222,(R (R Z5689 u48 48) u117 117),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6773,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z535,(R Z4415 u93 93),(R (R (R Z7752 u28 28) u52 52) u99 99),Z535⟩,⟨(R u76 Z1426 76),(R Z5251 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2367 62),(R Z5841 u48 48),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3376,(R Z6910 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z701 u94 94),(R Z4655 u48 48),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,(R Z5477 u117 117),Z1740,Z1740⟩,⟨Z2632,Z6160,Z2632,Z2632⟩,⟨Z3619,(R Z7126 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z157,Z3868,(R Z7358 u28 28),Z157⟩,⟨(R Z964 u84 84),Z4999,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),Z5608,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z6608,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4247,(R (R Z7613 u99 99) u104 104),Z387⟩,⟨Z1195,(R Z5136 u84 84),Z1195,Z1195⟩,⟨Z2271,(R Z5761 u48 48),Z2271,Z2271⟩,⟨Z3117,Z6835,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z588 76),Z4445,(R (R Z7798 u99 99) u104 104),(R u76 Z588 76)⟩,⟨(R u62 Z1510 62),Z5290,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,Z5906,Z2428,Z2428⟩,⟨Z3427,(R Z6964 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z736 71),(R Z4696 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,(R Z5499 u117 117),Z1779,Z1779⟩,⟨(R Z2664 u99 99),Z6252,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3689,(R Z7183 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R (R Z7252 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u76 Z797 76),Z4924,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1860,(R Z5527 u93 93),Z1860,Z1860⟩,⟨Z2731,(R Z6344 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z268,Z4064,(R Z7437 u99 99),Z268⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5036 u48 48),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2131,(R Z5632 u48 48),Z2131,Z2131⟩,⟨(R u57 Z2936 57),Z6700,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4356 u117 117),(R (R Z7692 u28 28) u104 104),(R Z462 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5209,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2297,Z5794,Z2297,Z2297⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z6867 u52 52) u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z629,Z4506,(R (R (R Z7825 u52 52) u99 99) u104 104),Z629⟩,⟨Z1649,(R Z5429 u93 93),Z1649,Z1649⟩,⟨(R Z2506 u104 104),Z6020,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3503,(R Z7011 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7284 u104 104),(R u65 Z32 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z4959 u48 48),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1908,(R Z5560 u93 93),Z1908,Z1908⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6456 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4116,(R (R Z7472 u52 52) u99 99),(R u71 Z324 71)⟩,⟨Z1112,(R Z5071 u84 84),Z1112,Z1112⟩,⟨(R Z2188 u122 122),(R Z5668 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2962 121),(R Z6743 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R (R Z4394 u48 48) u93 93),Z7729,Z493⟩,⟨Z1376,(R Z5232 u93 93),Z1376,Z1376⟩,⟨Z2336,(R Z5824 u117 117),Z2336,Z2336⟩,⟨Z3328,(R Z6891 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z669,Z4610,(R (R Z7848 u52 52) u104 104),Z669⟩,⟨(R u65 Z1704 65),Z5451,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6088,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3550,Z7052,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3833,(R Z7336 u99 99),(R u82 (R u65 Z69 65) 82)⟩,⟨Z921,Z4982,Z921,Z921⟩,⟨(R u38 Z1949 38),(R (R Z5581 u93 93) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2837,Z6524,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4195,Z7587,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5117 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2239 u99 99),Z5696,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u121 Z3046 121),(R Z6786 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4423,(R (R Z7757 u28 28) u52 52),(R u76 Z575 76)⟩,⟨(R u90 Z1433 90),(R Z5270 u48 48),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2384 126),(R (R Z5848 u48 48) u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4666 u48 48),Z705,Z705⟩,⟨Z1753,Z5482,Z1753,Z1753⟩,⟨(R Z2637 u52 52),Z6184,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,(R Z7145 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z3876,(R Z7370 u99 99),Z164⟩,⟨Z969,Z5015,Z969,Z969⟩,⟨(R u38 Z2042 38),Z5612,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6632 u99 99),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4318,(R (R Z7625 u52 52) u104 104),(R u1 Z404 1)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R u76 Z2275 76),Z5765,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3121 u122 122),(R Z6842 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u76 Z592 76),Z4451,(R Z7802 u99 99),(R u76 Z592 76)⟩,⟨(R u31 Z1554 31),Z5300,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2448 u127 127),(R Z5934 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3443,(R Z6975 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z749 71),Z4703,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,(R Z5504 u117 117),Z1790,Z1790⟩,⟨Z2695,Z6272,Z2695,Z2695⟩,⟨Z3696,(R Z7195 u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R Z7256 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z802 76),Z4929,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5542 u93 93),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2741 u61 61),(R Z6409 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z297 u102 102),Z4071,(R (R Z7446 u28 28) u99 99),(R Z297 u102 102)⟩,⟨Z1079,(R Z5040 u48 48),Z1079,Z1079⟩,⟨Z2159,(R Z5636 u48 48),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4364,(R Z7696 u28 28),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5215 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R Z5799 u48 48),Z2308,Z2308⟩,⟨(R u126 Z3303 126),(R (R Z6876 u52 52) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z647,Z4567,(R Z7829 u99 99),Z647⟩,⟨(R (R Z1654 u94 94) u95 95),Z5435,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u57 Z2515 57),Z6036,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3510,(R Z7021 u99 99),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R Z7288 u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4967 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1923 u117 117),(R Z5564 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2813 126),(R Z6476 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4139 u84 84),(R Z7479 u104 104),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R Z5093 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,Z5674,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6756,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4399 u93 93),(R (R Z7743 u28 28) u104 104),(R Z515 u12 12)⟩,⟨(R Z1389 u95 95),Z5238,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z5829,Z2345,Z2345⟩,⟨Z3352,(R Z6896 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z678,Z4630,Z678,Z678⟩,⟨Z1714,(R Z5466 u48 48),Z1714,Z1714⟩,⟨(R u82 Z2590 82),Z6108,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3596,(R Z7063 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R Z7341 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z930,Z4986,Z930,Z930⟩,⟨(R u7 Z1986 7),Z5589,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,(R Z6548 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z344 7),Z4202,(R (R Z7592 u28 28) u104 104),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5123 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,(R Z5702 u117 117),Z2244,Z2244⟩,⟨(R u121 Z3059 121),(R Z6811 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4434,(R (R Z7762 u28 28) u104 104),(R u76 Z579 76)⟩,⟨(R u31 Z1450 31),Z5275,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R Z2396 u102 102),(R Z5857 u117 117),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3412,Z6931,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u102 102),Z5486,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2644,Z6212,Z2644,Z2644⟩,⟨Z3651,(R (R Z7156 u52 52) u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3880,(R (R Z7378 u99 99) u104 104),(R Z190 u84 84)⟩,⟨(R (R Z995 u28 28) u52 52),Z5019,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z5618 u48 48),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2909,(R (R Z6648 u52 52) u99 99),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z421 65),Z4332,(R (R Z7650 u28 28) u52 52),(R u65 Z421 65)⟩,⟨Z1212,(R Z5166 u84 84),Z1212,Z1212⟩,⟨Z2279,(R (R Z5770 u48 48) u117 117),Z2279,Z2279⟩,⟨(R u62 Z3192 62),(R (R Z6846 u28 28) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u76 Z596 76),Z4458,(R (R Z7810 u52 52) u104 104),(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5308 u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2452 u127 127),Z5964,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3449,(R Z6985 u99 99),Z3449,Z3449⟩⟩,⟨⟨(R Z779 u12 12),(R Z4715 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1820,(R Z5513 u93 93),Z1820,Z1820⟩,⟨Z2703,(R Z6288 u52 52),Z2703,Z2703⟩,⟨Z3712,(R Z7220 u99 99),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R Z7241 u99 99),(R u1 Z5 1)⟩,⟨Z787,(R Z4908 u84 84),Z787,Z787⟩,⟨Z1829,(R Z5518 u93 93),Z1829,Z1829⟩,⟨(R Z2715 u84 84),(R Z6312 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3899,(R Z7393 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,Z5026,Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z5623,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2925 u104 104),(R Z6668 u52 52),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4343 u48 48),(R Z7672 u99 99),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),(R (R Z5175 u48 48) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2284 76),Z5777,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3198 126),Z6860,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z609,Z4474,(R (R Z7818 u99 99) u104 104),Z609⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5422 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2490,Z5988,Z2490,Z2490⟩,⟨Z3470,(R Z6995 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R (R Z7273 u99 99) u104 104),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z4934,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1873 38),(R Z5551 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 Z2774 62),(R Z6432 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4086,(R Z7461 u99 99),(R u7 Z315 7)⟩,⟨Z1100,Z5049,Z1100,Z1100⟩,⟨Z2173,Z5644,Z2173,Z2173⟩,⟨(R u121 Z2955 121),(R Z6726 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4376 u93 93),(R Z7715 u99 99),(R u76 Z479 76)⟩,⟨Z1341,(R Z5223 u93 93),Z1341,Z1341⟩,⟨(R Z2319 u61 61),(R Z5811 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3317,(R Z6881 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z653,Z4590,(R Z7836 u104 104),Z653⟩,⟨(R u1 Z1663 1),Z5440,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6057,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R Z7030 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7297 u28 28),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4973 u93 93),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u38 Z1936 38),(R (R Z5570 u48 48) u93 93),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2828,(R Z6493 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z333 71),(R Z4170 u84 84),Z7485,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5107 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2213,Z5685,Z2213,Z2213⟩,⟨(R u57 Z3022 57),Z6767,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4407 u93 93) u117 117),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u76 Z525 76)⟩,⟨(R u90 Z1421 90),(R Z5243 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5838 u48 48),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3372,Z6901,Z3372,Z3372⟩⟩,⟨⟨Z689,Z4644,Z689,Z689⟩,⟨Z1727,Z5473,Z1727,Z1727⟩,⟨(R Z2607 u122 122),(R Z6144 u99 99),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R Z7354 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4994,Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z5594 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6565 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4239 u117 117),(R Z7605 u99 99),(R u71 Z366 71)⟩,⟨Z1189,(R Z5130 u84 84),Z1189,Z1189⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5757 u117 117),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6831,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4442 u48 48),(R Z7767 u28 28),(R u76 Z585 76)⟩,⟨(R Z1472 u61 61),Z5287,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2418 63),Z5878,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3422,(R Z6941 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1767,(R Z5495 u117 117),Z1767,Z1767⟩,⟨Z2661,Z6236,Z2661,Z2661⟩,⟨Z3672,Z7173,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7247,(R u1 Z12 1)⟩,⟨Z794,(R Z4915 u84 84),Z794,Z794⟩,⟨(R Z1843 u52 52),(R Z5524 u93 93),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2722,(R Z6332 u104 104),Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3918 u93 93),(R Z7416 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),(R Z5032 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5628 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2929 u104 104),(R (R Z6684 u52 52) u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z447,Z4350,(R Z7683 u52 52),Z447⟩,⟨(R Z1234 u84 84),(R (R Z5188 u84 84) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2288 76),(R Z5789 u48 48),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6864 u99 99) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z621,Z4491,(R Z7822 u99 99),Z621⟩,⟨Z1606,(R Z5426 u93 93),Z1606,Z1606⟩,⟨Z2503,Z6008,Z2503,Z2503⟩,⟨Z3498,(R (R Z6999 u28 28) u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,Z7279,(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4956,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1885,(R Z5556 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2783 62),(R Z6444 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4103,(R Z7468 u99 99),(R u71 Z320 71)⟩,⟨Z1105,(R Z5065 u84 84),Z1105,Z1105⟩,⟨(R Z2185 u122 122),Z5650,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2959 121),(R Z6738 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4391 u93 93),(R (R Z7725 u52 52) u104 104),(R u90 Z483 90)⟩,⟨(R u31 Z1359 31),(R Z5229 u93 93),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2325,(R Z5820 u48 48),Z2325,Z2325⟩,⟨Z3323,Z6888,Z3323,Z3323⟩⟩,⟨⟨Z660,Z4602,(R (R Z7844 u52 52) u104 104),Z660⟩,⟨(R u65 Z1694 65),(R Z5447 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6076 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3531,(R Z7036 u52 52),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R Z7322 u28 28),(R u65 Z66 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z4977 u93 93),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u38 Z1943 38),(R (R Z5577 u93 93) u117 117),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2833 63),(R Z6513 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4176 u84 84) u117 117),(R Z7578 u28 28),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z5112 u84 84) u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R Z2236 u99 99),(R Z5690 u48 48),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u57 Z3032 57),(R Z6774 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,(R Z4416 u93 93),(R (R Z7753 u28 28) u99 99),Z545⟩,⟨Z1427,(R Z5254 u117 117),Z1427,Z1427⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z5843 u48 48) u117 117),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3378,(R Z6912 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4658 u48 48) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,Z5478,Z1741,Z1741⟩,⟨Z2633,Z6168,Z2633,Z2633⟩,⟨Z3620,(R (R Z7130 u28 28) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,Z3873,(R Z7359 u28 28),Z160⟩,⟨(R Z966 u84 84),Z5000,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),Z5609,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2882,Z6616,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R (R Z7616 u52 52) u99 99),(R u1 Z389 1)⟩,⟨Z1197,(R Z5148 u84 84),Z1197,Z1197⟩,⟨(R u76 Z2272 76),Z5762,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3118 u122 122),Z6838,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z589 76),Z4446,(R Z7799 u99 99),(R u76 Z589 76)⟩,⟨(R u62 Z1515 62),(R (R Z5294 u48 48) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2432,Z5922,Z2432,Z2432⟩,⟨Z3428,(R Z6966 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z740 71),Z4699,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1782,Z5500,Z1782,Z1782⟩,⟨(R Z2665 u99 99),(R Z6256 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3690,(R Z7186 u52 52),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R Z7253 u28 28),(R u1 Z16 1)⟩,⟨Z798,Z4925,Z798,Z798⟩,⟨Z1864,(R (R Z5528 u93 93) u117 117),Z1864,Z1864⟩,⟨Z2735,Z6348,Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4067 u93 93),(R Z7439 u104 104),Z294⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5037 u48 48),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2136,(R Z5633 u48 48),Z2136,Z2136⟩,⟨(R u57 Z2937 57),(R Z6704 u52 52),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4359,(R Z7693 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5210,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2299,(R Z5796 u48 48),Z2299,Z2299⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6869 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,Z4554,(R (R Z7826 u99 99) u104 104),Z632⟩,⟨Z1650,Z5431,Z1650,Z1650⟩,⟨Z2507,(R Z6024 u52 52),Z2507,Z2507⟩,⟨Z3505,(R (R Z7017 u99 99) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R (R Z7285 u52 52) u104 104),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4960,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5561 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u62 Z2790 62),Z6464,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4131 u84 84),(R Z7473 u99 99),(R u71 Z325 71)⟩,⟨(R u82 Z1114 82),(R (R Z5088 u84 84) u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2189,Z5669,Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z6744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z506,(R (R Z4395 u48 48) u93 93),(R Z7732 u52 52),Z506⟩,⟨Z1381,(R Z5233 u93 93),Z1381,Z1381⟩,⟨Z2339,Z5825,Z2339,Z2339⟩,⟨Z3335,Z6893,Z3335,Z3335⟩⟩,⟨⟨Z670,Z4614,Z7850,Z670⟩,⟨(R Z1706 u99 99),Z5452,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2583 u18 18) u52 52),Z6092,(R (R Z2583 u18 18) u52 52),(R (R Z2583 u18 18) u52 52)⟩,⟨Z3589,(R Z7058 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,Z7337,(R u65 Z70 65)⟩,⟨Z922,Z4983,Z922,Z922⟩,⟨Z1977,(R (R Z5582 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u63 Z2839 63),(R Z6528 u52 52),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4196,(R Z7589 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R Z5118 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2240 u99 99),(R Z5698 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u121 Z3047 121),(R Z6788 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4424,(R (R Z7759 u28 28) u104 104),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5271,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2386 126),(R Z5850 u48 48),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R Z6925 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4667 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,Z5483,Z1754,Z1754⟩,⟨(R Z2638 u52 52),Z6188,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,(R Z7147 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3877,Z7371,(R Z166 u12 12)⟩,⟨Z976,Z5016,Z976,Z976⟩,⟨(R u38 Z2043 38),(R Z5613 u117 117),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6636 u99 99) u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4319,(R (R Z7645 u28 28) u99 99),(R u1 Z405 1)⟩,⟨Z1205,(R Z5157 u84 84),Z1205,Z1205⟩,⟨Z2276,Z5766,Z2276,Z2276⟩,⟨(R Z3123 u122 122),(R (R Z6843 u28 28) u104 104),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4454 u117 117),(R Z7803 u104 104),(R u76 Z593 76)⟩,⟨(R u31 Z1555 31),Z5301,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2449,Z5942,Z2449,Z2449⟩,⟨Z3445,Z6976,Z3445,Z3445⟩⟩,⟨⟨(R Z754 u95 95),Z4704,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1791,(R Z5509 u93 93),Z1791,Z1791⟩,⟨Z2697,(R Z6276 u104 104),Z2697,Z2697⟩,⟨Z3707,Z7198,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7265 u99 99),(R u65 Z20 65)⟩,⟨(R u76 Z803 76),(R Z4930 u48 48),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1868 u99 99),(R Z5543 u93 93),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R Z2743 u61 61),(R Z6412 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R Z298 u102 102),Z4072,(R (R Z7448 u28 28) u104 104),(R Z298 u102 102)⟩,⟨Z1080,Z5042,Z1080,Z1080⟩,⟨Z2160,(R Z5639 u117 117),Z2160,Z2160⟩,⟨(R u57 Z2946 57),Z6715,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4370 u93 93),(R Z7705 u99 99),(R u90 Z472 90)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5216,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2310,(R Z5800 u48 48),Z2310,Z2310⟩,⟨(R u126 Z3304 126),(R Z6877 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4571,(R (R Z7830 u52 52) u99 99),(R Z649 u93 93)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5436 u48 48),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u57 Z2516 57),Z6040,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3512,(R Z7025 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,Z7289,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4969 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1925 38),(R (R Z5566 u48 48) u93 93),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z2816 126),Z6480,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4140 u84 84),(R Z7480 u104 104),(R u71 Z329 71)⟩,⟨Z1129,(R Z5094 u84 84),Z1129,Z1129⟩,⟨Z2204,(R Z5676 u117 117),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6757 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4402 u93 93),(R Z7744 u28 28),(R Z518 u12 12)⟩,⟨(R Z1390 u95 95),Z5239,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,Z5830,Z2346,Z2346⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨Z679,Z4631,Z679,Z679⟩,⟨(R u38 Z1717 38),Z5467,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u82 Z2596 82),Z6112,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3606,Z7067,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,Z7342,(R u7 (R u1 Z99 1) 7)⟩,⟨Z932,(R Z4987 u117 117),Z932,Z932⟩,⟨(R u7 Z1987 7),Z5590,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R (R Z6552 u28 28) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z361 71),Z4203,(R Z7593 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5124 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z5703 u117 117),Z2245,Z2245⟩,⟨(R u121 Z3060 121),(R Z6813 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z580 76),Z4435,(R Z7763 u28 28),(R u76 Z580 76)⟩,⟨Z1455,(R Z5278 u48 48),Z1455,Z1455⟩,⟨Z2401,(R Z5864 u117 117),Z2401,Z2401⟩,⟨Z3413,(R Z6936 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4680 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u102 102),(R Z5488 u48 48),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2646,(R Z6216 u104 104),Z2646,Z2646⟩,⟨Z3656,(R Z7163 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,Z3881,(R (R Z7381 u52 52) u99 99),Z194⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5021,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z5619,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2911,(R Z6652 u99 99),Z2911,Z2911⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R Z7651 u28 28),(R u65 Z422 65)⟩,⟨Z1217,(R Z5169 u84 84),Z1217,Z1217⟩,⟨Z2280,(R Z5771 u48 48),Z2280,Z2280⟩,⟨(R u62 Z3193 62),(R Z6847 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z597 76),Z4459,(R Z7811 u104 104),(R u76 Z597 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5310,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R Z2453 u127 127),Z5968,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3451,(R Z6987 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z4716 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1822,(R (R Z5514 u48 48) u93 93),Z1822,Z1822⟩,⟨Z2704,Z6292,Z2704,Z2704⟩,⟨Z3713,(R Z7233 u104 104),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,(R Z7243 u104 104),(R u1 Z6 1)⟩,⟨Z788,(R Z4911 u84 84),Z788,Z788⟩,⟨Z1831,(R Z5519 u93 93),Z1831,Z1831⟩,⟨(R Z2716 u84 84),Z6320,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),Z7394,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5029 u48 48),Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z5625 u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2926,Z6672,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z431 65),(R Z4344 u48 48),Z7674,(R u65 Z431 65)⟩,⟨(R Z1230 u84 84),(R (R Z5176 u48 48) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2285,Z5781,Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R Z6861 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,Z4475,(R Z7819 u99 99),Z615⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5423 u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2493,(R Z5992 u28 28),Z2493,Z2493⟩,⟨Z3471,(R (R Z6996 u28 28) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R Z7274 u99 99),(R u65 Z26 65)⟩,⟨(R u1 Z827 1),Z4935,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1876 38),(R (R Z5552 u48 48) u93 93),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u62 Z2777 62),Z6436,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4088,Z7462,(R u7 Z317 7)⟩,⟨(R Z1101 u18 18),(R Z5052 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2177,Z5645,Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z6727,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4383 u93 93),(R (R Z7716 u52 52) u99 99),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u31 Z1352 31),(R Z5225 u93 93),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R Z2320 u61 61),(R Z5812 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4594 u48 48),(R Z7838 u52 52),Z654⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6060,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3527,Z7031,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R Z7300 u99 99),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4974 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u38 Z1937 38),(R (R Z5573 u93 93) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2829,(R Z6496 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z334,(R Z4171 u84 84),Z7487,Z334⟩,⟨(R u7 Z1141 7),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2215,(R Z5687 u48 48),Z2215,Z2215⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6769 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4408 u93 93) u117 117),(R (R Z7750 u28 28) u99 99),(R u76 Z526 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5244,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2358 62),(R (R Z5839 u48 48) u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z6906,Z3373,Z3373⟩⟩,⟨⟨Z693,(R Z4650 u48 48),Z693,Z693⟩,⟨(R u38 Z1729 38),(R Z5474 u48 48),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2613,Z6148,Z2613,Z2613⟩,⟨Z3613,(R Z7116 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R Z7356 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4995 u48 48),Z943,Z943⟩,⟨(R u7 Z1996 7),Z5595,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2876 u127 127),(R Z6568 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u117 117),(R Z7607 u104 104),(R u71 Z368 71)⟩,⟨Z1191,(R (R Z5131 u48 48) u84 84),Z1191,Z1191⟩,⟨Z2269,Z5758,Z2269,Z2269⟩,⟨Z3105,(R Z6832 u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z586 76),(R Z4443 u48 48),(R (R Z7768 u28 28) u52 52),(R u76 Z586 76)⟩,⟨(R u62 Z1504 62),(R Z5288 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u63 Z2420 63),Z5890,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3424,Z6945,Z3424,Z3424⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4688,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1770,Z5496,Z1770,Z1770⟩,⟨(R Z2662 u99 99),Z6244,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3674,Z7177,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3735,(R Z7249 u28 28),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z4922,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1858,(R (R Z5525 u48 48) u93 93),Z1858,Z1858⟩,⟨Z2723,Z6336,Z2723,Z2723⟩⟩,⟨⟨Z247,Z3923,(R Z7434 u28 28),Z247⟩,⟨(R Z1072 u117 117),Z5033,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2126 121),Z5629,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2930 u104 104),(R Z6688 u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z458,Z4351,Z7684,Z458⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨Z2289,Z5790,Z2289,Z2289⟩,⟨(R u63 (R u31 Z3229 31) 63),(R Z6865 u99 99),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z623,Z4494,(R (R Z7823 u99 99) u104 104),Z623⟩,⟨(R u31 Z1614 31),(R (R Z5427 u93 93) u117 117),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2504 u104 104),(R Z6012 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3500,(R Z7000 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R Z7281 u52 52),(R u65 Z30 65)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4957,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1888,(R Z5557 u93 93),Z1888,Z1888⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6448,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4114,(R (R Z7469 u99 99) u104 104),(R u71 Z321 71)⟩,⟨(R u82 Z1108 82),(R (R Z5066 u48 48) u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2186 u122 122),(R Z5665 u48 48),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2960 121),Z6740,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4392 u93 93),Z7727,(R u90 Z485 90)⟩,⟨Z1369,(R Z5230 u93 93),Z1369,Z1369⟩,⟨Z2332,(R Z5821 u48 48),Z2332,Z2332⟩,⟨Z3324,Z6889,Z3324,Z3324⟩⟩,⟨⟨Z663,Z4603,(R Z7845 u104 104),Z663⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z6080,Z2560,Z2560⟩,⟨Z3534,Z7042,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3829,(R Z7333 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨(R u38 Z1947 38),(R Z5578 u93 93),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u63 Z2834 63),(R Z6516 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4180 u84 84),(R Z7583 u104 104),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u99 99),(R Z5691 u48 48),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z3033 57),Z6775,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4421,(R (R Z7754 u28 28) u104 104),(R u76 Z573 76)⟩,⟨(R u76 Z1430 76),Z5255,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2377 126),(R Z5844 u48 48),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,Z6916,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u94 94),(R Z4662 u48 48),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R Z2634 u52 52),Z6172,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3637,(R (R Z7132 u28 28) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R (R Z7360 u28 28) u52 52),(R Z162 u12 12)⟩,⟨(R Z967 u84 84),Z5013,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5610 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,Z6620,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u93 93),(R Z7623 u104 104),(R u1 Z392 1)⟩,⟨Z1200,(R Z5149 u84 84),Z1200,Z1200⟩,⟨Z2273,Z5763,Z2273,Z2273⟩,⟨(R Z3119 u122 122),(R Z6840 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z590 76),Z4447,(R Z7800 u99 99),(R u76 Z590 76)⟩,⟨(R u62 Z1516 62),(R Z5296 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2434,(R Z5926 u99 99),Z2434,Z2434⟩,⟨Z3430,(R Z6972 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),Z4700,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5501,Z1787,Z1787⟩,⟨Z2693,Z6264,Z2693,Z2693⟩,⟨Z3691,Z7187,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨Z800,Z4927,Z800,Z800⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5529 u93 93),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2738,Z6404,Z2738,Z2738⟩⟩,⟨⟨(R Z295 u102 102),(R Z4068 u93 93),Z7440,(R Z295 u102 102)⟩,⟨Z1076,(R (R Z5038 u48 48) u117 117),Z1076,Z1076⟩,⟨Z2151,(R (R Z5634 u48 48) u117 117),Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6708,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4360,(R Z7694 u28 28),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5212,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2304,(R Z5797 u48 48),Z2304,Z2304⟩,⟨(R u126 Z3301 126),(R Z6874 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z638,(R Z4562 u48 48),(R Z7827 u99 99),Z638⟩,⟨Z1652,Z5433,Z1652,Z1652⟩,⟨(R u57 Z2509 57),Z6028,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3506,(R Z7018 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7286 u104 104),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4962 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z5562 u93 93) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6468 u99 99),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4135 u84 84) u93 93),(R Z7474 u104 104),(R u71 Z326 71)⟩,⟨(R u82 Z1115 82),(R Z5089 u84 84),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2194,Z5670,Z2194,Z2194⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6746 u52 52),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z512,(R (R Z4396 u48 48) u93 93),(R (R Z7741 u28 28) u99 99),Z512⟩,⟨Z1387,Z5235,Z1387,Z1387⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨Z3337,(R Z6894 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z676,(R Z4624 u48 48),(R Z7851 u52 52),Z676⟩,⟨Z1712,Z5464,Z1712,Z1712⟩,⟨(R (R Z2584 u18 18) u52 52),Z6100,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3591,(R Z7061 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3839,Z7339,(R u82 (R u65 Z71 65) 82)⟩,⟨Z924,(R Z4984 u48 48),Z924,Z924⟩,⟨(R u7 Z1981 7),(R Z5584 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2842 63),Z6532,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4199 u93 93),(R (R Z7590 u28 28) u99 99),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5119 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2241 u99 99),Z5699,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u121 Z3048 121),(R Z6808 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4429,(R (R Z7760 u28 28) u104 104),(R u76 Z577 76)⟩,⟨(R u76 Z1439 76),(R Z5273 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2390 126),Z5854,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z4668 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R Z5484 u117 117),Z1758,Z1758⟩,⟨Z2640,Z6192,Z2640,Z2640⟩,⟨Z3647,(R (R Z7153 u99 99) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3878,(R Z7372 u104 104),(R u76 Z182 76)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5017 u117 117),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R Z2055 u48 48),Z5614,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6640 u99 99),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4320,(R (R Z7647 u28 28) u104 104),(R u65 Z415 65)⟩,⟨Z1206,(R (R Z5158 u48 48) u84 84),Z1206,Z1206⟩,⟨(R u76 Z2277 76),(R Z5768 u48 48),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6844 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4455 u117 117),(R Z7808 u104 104),(R u76 Z594 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5305,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R Z2450 u127 127),Z5956,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3446,(R Z6977 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z758,(R Z4711 u117 117),Z758,Z758⟩,⟨Z1818,(R Z5511 u93 93),Z1818,Z1818⟩,⟨Z2698,Z6280,Z2698,Z2698⟩,⟨Z3708,(R Z7200 u52 52),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7267 u104 104),(R u65 Z21 65)⟩,⟨Z808,Z4931,Z808,Z808⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z5544 u48 48) u93 93),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R Z2744 u61 61),Z6420,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4074,(R Z7449 u28 28),(R u7 Z302 7)⟩,⟨(R Z1097 u18 18),(R Z5043 u117 117),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2161,Z5640,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z6716,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,(R Z4371 u93 93),(R Z7707 u104 104),Z473⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5218 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2313,(R Z5803 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3305 126),Z6878,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4575 u117 117),(R Z7831 u99 99),(R Z650 u93 93)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5437,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u57 Z2518 57),Z6044,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3519,(R Z7027 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7291,(R u1 Z39 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z4970 u93 93),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u38 Z1926 38),(R (R Z5567 u48 48) u93 93),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4154 u84 84),(R (R Z7481 u52 52) u104 104),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5096 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6759 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z519,(R Z4403 u93 93),(R Z7745 u28 28),Z519⟩,⟨Z1391,(R Z5240 u48 48),Z1391,Z1391⟩,⟨Z2347,(R Z5832 u117 117),Z2347,Z2347⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨Z680,(R Z4635 u117 117),Z680,Z680⟩,⟨(R u38 Z1723 38),(R Z5469 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u82 Z2599 82),Z6120,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3608,(R Z7072 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7343 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z4988,Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z5591 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6560 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4204,(R Z7594 u28 28),(R u71 Z362 71)⟩,⟨(R Z1177 u95 95),(R Z5125 u84 84),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2250,Z5705,Z2250,Z2250⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z581 76),Z4439,(R (R Z7764 u28 28) u52 52),(R u76 Z581 76)⟩,⟨(R u31 Z1458 31),Z5282,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u63 Z2413 63),Z5866,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3415,Z6938,Z3415,Z3415⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4683,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1762,(R Z5489 u48 48),Z1762,Z1762⟩,⟨Z2648,Z6224,Z2648,Z2648⟩,⟨Z3663,(R (R Z7165 u52 52) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R Z7382 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5022 u48 48),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5620,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2913,(R Z6656 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u65 Z424 65),Z4336,(R (R Z7668 u99 99) u104 104),(R u65 Z424 65)⟩,⟨Z1223,(R Z5170 u84 84),Z1223,Z1223⟩,⟨(R u76 Z2281 76),(R Z5772 u48 48),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6856 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),Z4462,Z7812,(R u76 Z598 76)⟩,⟨(R u31 Z1564 31),(R Z5418 u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2481,Z5972,Z2481,Z2481⟩,⟨Z3456,Z6991,Z3456,Z3456⟩⟩,⟨⟨(R Z782 u48 48),Z4723,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1823,(R Z5515 u93 93),Z1823,Z1823⟩,⟨Z2706,Z6300,Z2706,Z2706⟩,⟨Z3716,(R Z7236 u52 52),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40465 ok40465)
