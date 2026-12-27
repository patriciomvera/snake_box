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
private def s27191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105557411561483) (lf 57349) (lf 57349)) (node (lf 12953329821) (lf 1117024657037197352) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8781532959386884407304) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 909834882237677636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 614411) (lf 136347495383051) (lf 614411) (lf 614411)) (node (lf 11068532865974057410602) (lf 9150449851752004452406) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48934106603593) (lf 882782498147827724) (lf 48934106603593) (lf 48934106603593)) (lf 17249018097)) (node (node (lf 14161240211) (lf 1117018060974129252) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 1117019159478976570) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195735) (lf 127553415806998) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 85232590957989897410068490) (lf 1008923974744850460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692805) (lf 9150666044325327929434) (lf 46734143692805) (lf 46734143692805)) (node (lf 1108016365720846502) (lf 882806693175001126) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461))) (node (node (node (lf 1597573) (lf 900814488306286603) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 7379562415175108132908) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 5682263784414951669772) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 127558247759942) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647185) (lf 1026926274868150283) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1008926175512969270) (lf 7449485359) (lf 7449485359)) (node (lf 123709622493385) (lf 7969687075554907602964) (lf 123709622493385) (lf 123709622493385)) (lf 3514795)) (node (node (lf 14295408773) (lf 123155771621404) (lf 14295408773) (lf 14295408773)) (node (lf 1581241) (lf 8412679173491640680512) (lf 1581241) (lf 1581241)) (node (lf 1013431976714764448) (lf 8191120065332397817882) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391803)) (node (node (lf 33537050976269) (lf 900814488306286632) (lf 33537050976269) (lf 33537050976269)) (node (lf 47834058006599) (lf 5460866824533992112136) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621449416) (lf 101166478835754) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473779))) (node (node (node (lf 4630683653) (lf 864791193341919286) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 102762974726248130400632900) (lf 675616914617319436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974935)) (node (node (lf 1695919) (lf 123159530496084) (lf 1695919) (lf 1695919)) (node (lf 62126769446959) (lf 981890277923356730) (lf 62126769446959) (lf 62126769446959)) (node (lf 12765561280206010400794) (lf 127553281507348) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293455)) (node (node (lf 14429905047) (lf 8043600157037493141532) (lf 14429905047) (lf 14429905047)) (node (lf 532527) (lf 8412670170690432434248) (lf 532527) (lf 532527)) (node (lf 15504007363) (lf 1071941381092065306) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 990879889489035404) (lf 125351036928040) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535120437257) (lf 6272586614173472079880) (lf 44535120437257) (lf 44535120437257)) (node (lf 893029) (lf 1071953475719970864) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 1122439) (lf 1116992771199516683) (lf 1122439) (lf 1122439)) (node (lf 162730472685576) (lf 954863182198292534) (lf 162730472685576) (lf 162730472685576)) (node (lf 47834326425623) (lf 747674508655378444) (lf 47834326425623) (lf 47834326425623)) (lf 136904835801273)) (node (node (lf 10805715081) (lf 1026940571136852058) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564863632) (lf 1117009263874179130) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 761947) (lf 828759098526138390) (lf 761947) (lf 761947)) (lf 3277083)) (node (node (lf 14563844233) (lf 8412580074508629049372) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 1117015867118256212) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 882793492593016864) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 14966579355) (lf 981901273039798312) (lf 14966579355) (lf 14966579355)) (node (lf 120410416439491) (lf 828759097586614280) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194343) (lf 111063023091786) (lf 16175194343) (lf 16175194343)) (lf 85765799510027)))) (node (node (node (node (lf 548869) (lf 125351036780555) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 1008906383632285740) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449747535) (lf 999873890375745544) (lf 7449747535) (lf 7449747535)) (node (lf 1153054011731837160) (lf 1071964470836330564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1663115) (lf 900825487919087680) (lf 1663115) (lf 1663115)) (node (lf 11068532865974057410572) (lf 1008916279908171830) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1549287205854937160) (lf 1071933684510670860) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 17248952513)) (node (node (lf 46731190509573) (lf 1080990363735162982) (lf 46731190509573) (lf 46731190509573)) (node (lf 828762948696850582) (lf 8043681241621995257920) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8265145767599913156766) (lf 6493974574551758274586) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522857)) (node (node (lf 711654513434574986) (lf 8855419025868775440412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 1117024664016584816) (lf 125908377182403) (lf 125908377182403)) (node (lf 136905372803303) (lf 972878685722574886) (lf 136905372803303) (lf 136905372803303)) (lf 3506533))) (node (node (node (lf 1204363) (lf 123156846141484) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 6493920523659648335884) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 999917870841004112) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 1080969471201902603) (lf 1187975) (lf 1187975)) (node (lf 385063) (lf 9150566945342316298294) (lf 385063) (lf 385063)) (node (lf 14564368585) (lf 720657309608706068) (lf 14564368585) (lf 14564368585)) (lf 3260681)) (node (node (lf 14295408773) (lf 7379472334386467536924) (lf 14295408773) (lf 14295408773)) (node (lf 3959775259) (lf 8412697187890150195264) (lf 3959775259) (lf 3959775259)) (node (lf 1153045214430691488) (lf 792718201510559770) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 1026915279751708712) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 7969624018563054534664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040878251) (lf 127554757902378) (lf 16040878251) (lf 16040878251)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 963870385144250422) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510599237829) (lf 693631313126834188) (lf 121510599237829) (lf 121510599237829)) (lf 16712130791)) (node (node (lf 2214731789) (lf 1117009263874179083) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 1080969471201902650) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510733439179) (lf 5903651740395191353366) (lf 121510733439179) (lf 121510733439179)) (lf 3227925)) (node (node (lf 10134659209) (lf 864776894657544220) (lf 10134659209) (lf 10134659209)) (node (lf 450607) (lf 1117015866312949832) (lf 450607) (lf 450607)) (node (lf 1876069) (lf 747685503771656224) (lf 1876069) (lf 1876069)) (lf 3490125)) (node (node (lf 270367) (lf 954868679756480552) (lf 270367) (lf 270367)) (node (lf 128107668906181) (lf 7969687068957837836296) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941733) (lf 8781623053369664536624) (lf 1941733) (lf 1941733)) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 105562444922938) (lf 40134925950981) (lf 40134925950981)) (node (lf 32438613270563) (lf 1026920777309962294) (lf 32438613270563) (lf 32438613270563)) (node (lf 103367511405016791359471638) (lf 828759097855049740) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1121531562716496056)) (node (node (lf 1204243) (lf 125359358771211) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1117010363385823290) (lf 1466531) (lf 1466531)) (node (lf 761885) (lf 8781442895090918227990) (lf 761885) (lf 761885)) (lf 3490077)) (node (node (lf 14564139169) (lf 7822320292945868685340) (lf 14564139169) (lf 14564139169)) (node (lf 13624713411) (lf 1026943874704900182) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012120989734) (lf 909815091028377632) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3277145)) (node (node (lf 35736342749213) (lf 123159664312360) (lf 35736342749213) (lf 35736342749213)) (node (lf 5436432453) (lf 7969786148149640167432) (lf 5436432453) (lf 5436432453)) (node (lf 16040911055) (lf 122058139484240) (lf 16040911055) (lf 16040911055)) (lf 954848891969896476)))) (node (node (node (node (lf 548875) (lf 136347495235595) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 900814488306401324) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449731143) (lf 999873890375827464) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731804336) (lf 127556905418822) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 95118293082253) (lf 963875879145439243) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 8043735279319965663286) (lf 11879686285) (lf 11879686285)) (node (lf 136903762043093) (lf 1071933684510752780) (lf 136903762043093) (lf 136903762043093)) (lf 3187075)) (node (node (lf 1243039678521843716) (lf 1117024657037197323) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1107986675685179542) (lf 7896161332227578953792) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1004422578034032798) (lf 720660608143589402) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309867)) (node (node (lf 981871590588432522) (lf 1080987066341130268) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 792710508083281932) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789388489) (lf 882796791127900198) (lf 132506789388489) (lf 132506789388489)) (lf 3244399))) (node (node (node (lf 1597587) (lf 1035922479140667403) (lf 1597587) (lf 1597587)) (node (lf 1876141) (lf 7822320301741961707564) (lf 1876141) (lf 1876141)) (node (lf 14698602707) (lf 7453151215494289850380) (lf 14698602707) (lf 14698602707)) (lf 991349)) (node (node (lf 1302667) (lf 954873077803057163) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1117015865104990262) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 101165002440724) (lf 16711950553) (lf 16711950553)) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 8412490002516081475612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 1035951072483262528) (lf 4094124061) (lf 4094124061)) (node (lf 6778806307) (lf 972878684917268506) (lf 6778806307) (lf 6778806307)) (lf 3162439)) (node (node (lf 121506572230797) (lf 864791188308672552) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 666607516339306504) (lf 1646665) (lf 1646665)) (node (lf 130857723248810) (lf 972878686393663536) (lf 130857723248810) (lf 130857723248810)) (lf 3539321))) (node (node (node (lf 1220741) (lf 123157517262902) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 1080987067414872108) (lf 127005875298467) (lf 127005875298467)) (node (lf 990910679573217428) (lf 828750301761896460) (lf 990910679573217428) (lf 990910679573217428)) (lf 16577781943)) (node (node (lf 3288473609) (lf 1026938369496236043) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 981894675969933370) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 720658408449245206) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 12416458903) (lf 123155771768860) (lf 12416458903) (lf 12416458903)) (node (lf 1441187618913386528) (lf 1008926177526235220) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1603345246266892356) (lf 792721500045443104) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3260753)) (node (node (lf 6375596059) (lf 1026926274868150312) (lf 6375596059) (lf 6375596059)) (node (lf 127557845983428) (lf 1044923083607244808) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906676909) (lf 972885284000301124) (lf 15906676909) (lf 15906676909)) (lf 100064886702087))) (node (node (node (lf 79791760605864921497911300) (lf 119852807700491) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 7379562420672666271798) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 122610110881943) (lf 882806691430170636) (lf 122610110881943) (lf 122610110881943)) (lf 761917)) (node (node (lf 10134659219) (lf 131956428636171) (lf 10134659219) (lf 10134659219)) (node (lf 1515699) (lf 1117012562409111610) (lf 1515699) (lf 1515699)) (node (lf 15101305045) (lf 127555698081814) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 972878685320429716) (lf 9150485866255372320796) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 1026943874973335642) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777063) (lf 1071944679627030560) (lf 131407277777063) (lf 131407277777063)) (lf 3440987)) (node (node (lf 10625612834976808796176) (lf 1117012562409111592) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436383245) (lf 101164197216264) (lf 5436383245) (lf 5436383245)) (node (lf 62129856716849) (lf 127557845844056) (lf 62129856716849) (lf 62129856716849)) (lf 123155772399644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94561892663307) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1026915279751823404) (lf 1368227) (lf 1368227)) (node (lf 16040845519) (lf 1044953869933281288) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 15569911878) (lf 974931) (lf 974931))) (node (node (lf 774704907479523466) (lf 123158188318784) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 8043744286519220420662) (lf 1433647) (lf 1433647)) (node (lf 15101272279) (lf 7231817312605183361044) (lf 15101272279) (lf 15101272279)) (lf 3285391)) (node (node (lf 117108525670547) (lf 864776894657396764) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 8486457142587358347328) (lf 16711622839) (lf 16711622839)) (node (lf 141302345490593) (lf 828755800259641370) (lf 141302345490593) (lf 141302345490593)) (lf 3522861)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670170696942895236) (lf 101166881873968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664621465828) (lf 972868784883367974) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408241))) (node (node (node (lf 872488965) (lf 100059450884107) (lf 872488965) (lf 872488965)) (node (lf 30239321546787) (lf 7896161321232462676012) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569875) (lf 1044916486805815308) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 1433735) (lf 1035937872303685643) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 9150620988537844842550) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 882786895523250196) (lf 52232909840411) (lf 52232909840411)) (lf 3162383)) (node (node (lf 12282159251) (lf 819740897981153308) (lf 12282159251) (lf 12282159251)) (node (lf 4362559543) (lf 9150620994035402981440) (lf 4362559543) (lf 4362559543)) (node (lf 1876195) (lf 882790194729222170) (lf 1876195) (lf 1876195)) (lf 3293511)) (node (node (lf 720662262378037388) (lf 105557411708968) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933703852103) (lf 7231799291609604079624) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 882802288686039088) (lf 1941613) (lf 1941613)) (lf 3391869))) (node (node (node (lf 73735) (lf 1035927976698888203) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 9150620983040286703660) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1761367) (lf 720652911562194956) (lf 1761367) (lf 1761367)) (lf 1693419988264583256)) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 1117002666804314170) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 1044926383081701398) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 14564139159) (lf 7379562406379015110684) (lf 14564139159) (lf 14564139159)) (node (lf 140750441873584) (lf 9150566961834990714964) (lf 140750441873584) (lf 140750441873584)) (node (lf 15638241477) (lf 101165807747104) (lf 15638241477) (lf 15638241477)) (lf 3391829)) (node (node (lf 10805829787) (lf 954873077803057192) (lf 10805829787) (lf 10805829787)) (node (lf 127557845983368) (lf 747672310303211528) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584211023) (lf 118759604551750) (lf 7584211023) (lf 7584211023)) (lf 117656804573195))) (node (node (node (lf 1138699) (lf 15033524282) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 1008911881861595190) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1108004270019068054) (lf 972878683977744396) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1941725)) (node (node (lf 10403111059) (lf 1035953265466703883) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 136354475212858) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1044942875756363798) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 46734143692867) (lf 8486529214475047567450) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394278) (lf 828759099599880230) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383)) (node (node (lf 123705863954589) (lf 136354475212840) (lf 123705863954589) (lf 123705863954589)) (node (lf 12249124504285802479684) (lf 882780298453483528) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1657386792527724592) (lf 107757508804676) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 1116978477548142603))))) (node (node (node (node (node (lf 90117) (lf 117656804573224) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 819749694074175532) (lf 15100813469) (lf 15100813469)) (node (lf 5436465227) (lf 909801896486158344) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 972885277557784644) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1155211) (lf 900825483422728199) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292748) (lf 7822320307239519846454) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 66526426882133) (lf 76971183226892) (lf 66526426882133) (lf 66526426882133)) (lf 17249018081)) (node (node (lf 7748434236364146507923) (lf 1117018059967332363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1117024657037197370) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245099727) (lf 1071939182068891670) (lf 122610245099727) (lf 122610245099727)) (lf 3408169)) (node (node (lf 120407194837147) (lf 1008926173768138780) (lf 120407194837147) (lf 120407194837147)) (node (lf 6778691653) (lf 1035953273654001764) (lf 6778691653) (lf 6778691653)) (node (lf 132506789404901) (lf 101166210400294) (lf 132506789404901) (lf 132506789404901)) (lf 3391845))) (node (node (node (lf 1204359) (lf 954857684640038923) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 7822284272944942678060) (lf 12013854883) (lf 12013854883)) (node (lf 5839167571) (lf 5903624713299868942348) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1071978764487606342) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1035933476472012864) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 8412697182392592056374) (lf 3154468903) (lf 3154468903)) (node (lf 136904298930389) (lf 828750302298767380) (lf 136904298930389) (lf 136904298930389)) (lf 3178761)) (node (node (lf 1745045) (lf 6715389547731715719196) (lf 1745045) (lf 1745045)) (node (lf 16711688377) (lf 8486466149786613104704) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 1044928582373425178) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506491)) (node (node (lf 51129237020685) (lf 954857684640038952) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630151028807) (lf 7231754255613330292744) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040960227) (lf 101166478917674) (lf 16040960227) (lf 16040960227)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 900819990092513334) (lf 9463472261) (lf 9463472261)) (node (lf 56628003266595) (lf 8043744281021662281772) (lf 56628003266595) (lf 56628003266595)) (node (lf 102762974726248130400632852) (lf 6272586616372495335436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679)) (node (node (lf 7600842271574581133446) (lf 1026937272601968724) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 123158187737146) (lf 35737416605737) (lf 35737416605737)) (node (lf 12765570287405265141786) (lf 972858889278717972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326223)) (node (node (lf 118209782145171) (lf 1008906382558543900) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873583) (lf 8855392028460266979400) (lf 3959873583) (lf 3959873583)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 1302559) (lf 131948912001064) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 693629114103578632) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 972874282441506864) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 1237127) (lf 1116992772475125814) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 963870381587251254) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 52232641372183) (lf 747674509326467084) (lf 52232641372183) (lf 52232641372183)) (lf 1153058410315186392)) (node (node (lf 11879456905) (lf 1035947767908483083) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 123159664312378) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 792716002487304214) (lf 6241869853) (lf 6241869853)) (lf 3293467)) (node (node (lf 14564139157) (lf 8486367050803601473564) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 9150611997831264501844) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 7453367399271520305184) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490135)) (node (node (lf 14966579351) (lf 123159530078248) (lf 14966579351) (lf 14966579351)) (node (lf 13893198019) (lf 7231916385199915925512) (lf 13893198019) (lf 13893198019)) (node (lf 16175194319) (lf 999910180299456586) (lf 16175194319) (lf 16175194319)) (lf 85771235573788)))) (node (node (node (node (lf 155655) (lf 125353654517800) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 8412535047308448284716) (lf 12953329809) (lf 12953329809)) (node (lf 5302214727) (lf 127552476200968) (lf 5302214727) (lf 5302214727)) (node (lf 9445818464107210014896) (lf 1044953873959813188) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1155085) (lf 954868679756480519) (lf 1155085) (lf 1155085)) (node (lf 11879686315) (lf 8412616117599299239990) (lf 11879686315) (lf 11879686315)) (node (lf 1549304248486510664) (lf 972854491232206860) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 17248821441)) (node (node (lf 1243008891726479364) (lf 1117019160485757030) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1107986675685277862) (lf 1008916280579260480) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008928926708973726) (lf 828750302701420570) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162411)) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377215173) (lf 8855473108646722584676) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 999900283486847014) (lf 132506789404873) (lf 132506789404873)) (lf 3539301))) (node (node (node (lf 1335435) (lf 123156845395979) (lf 1335435) (lf 1335435)) (node (lf 1417379) (lf 8486367059599694495788) (lf 1417379) (lf 1417379)) (node (lf 14698586323) (lf 828743704692031500) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 127557845057616) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 1116998269764829248) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1026943872557416502) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 7969714097152671875092) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 8486484164185122619456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1859683) (lf 7969786158045244817434) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 88521223397525) (lf 1080958476085461032) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217785703672605851654) (lf 1044912088490803208) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 1044953872214982698) (lf 16040681643) (lf 16040681643)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 8855419034664868462636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 16712130775)) (node (node (lf 3288473613) (lf 981902375571374166) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 1116998268757737530) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733373595) (lf 828747003898052630) (lf 121510733373595) (lf 121510733373595)) (lf 3277077)) (node (node (lf 12416376981) (lf 900805692213379100) (lf 12416376981) (lf 12416376981)) (node (lf 11732417493144888000542) (lf 8855464086054305038408) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 13134604257418382426180) (lf 1044926383752790048) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539277)) (node (node (lf 6375612447) (lf 963875879145439272) (lf 6375612447) (lf 6375612447)) (node (lf 119310502109321) (lf 7231844327605877866504) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941677) (lf 1071984266475061296) (lf 1941677) (lf 1941677)) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 109960491499578) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 1035927976698921014) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 103367511432038389123694614) (lf 792710504929165324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153058409375531192)) (node (node (lf 1543675923) (lf 126458870685798) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1026940568519524410) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 101165136658454) (lf 15101305051) (lf 15101305051)) (lf 3522845)) (node (node (lf 14564139145) (lf 8043681221830785957916) (lf 14564139145) (lf 14564139145)) (node (lf 14161584323) (lf 1035951073959657558) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 972865486348484640) (lf 131407277777123) (lf 131407277777123)) (lf 3342681)) (node (node (lf 10625612834976808796176) (lf 123159932780584) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5436432397) (lf 8781442887394336833544) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 15570763856) (lf 16040911023) (lf 16040911023)) (lf 954848892238331932)))) (node (node (node (node (lf 286739) (lf 136348770959400) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 954857684640153644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 127552476282888) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011597586608) (lf 1071967769371164742) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 6346382602072256233604) (lf 981890277923356683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15906250925) (lf 1008922876978036790) (lf 15906250925) (lf 15906250925)) (node (lf 14564384981) (lf 1044953870201716748) (lf 14564384981) (lf 14564384981)) (lf 3195139)) (node (node (lf 1220755) (lf 774704900767809564) (lf 1220755) (lf 1220755)) (node (lf 1107986125593821334) (lf 8043735284817523802176) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025212121) (lf 7969714100451206758426) (lf 123710025212121) (lf 123710025212121)) (lf 3391789)) (node (node (lf 1286173) (lf 1117015863360159772) (lf 1286173) (lf 1286173)) (node (lf 1026937276696404162) (lf 101164465954828) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835899593) (lf 882796791798988838) (lf 136904835899593) (lf 136904835899593)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1080958476085461003) (lf 1597603) (lf 1597603)) (node (lf 1876101) (lf 7896107278036934131756) (lf 1876101) (lf 1876101)) (node (lf 14430134467) (lf 666609716033650700) (lf 14430134467) (lf 14430134467)) (lf 958565)) (node (node (lf 1433739) (lf 963880280480464968) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 8486529194683838267446) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 101165002522644) (lf 16711885001) (lf 16711885001)) (lf 3260685)) (node (node (lf 10256777031044682629126) (lf 8486276978811053899804) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 1080987068757049408) (lf 4362575917) (lf 4362575917)) (node (lf 6913024067) (lf 999900282681540634) (lf 6913024067) (lf 6913024067)) (lf 3211591)) (node (node (lf 88521223348365) (lf 981884780365135912) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 666607517010395144) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857723052202) (lf 999900284157935664) (lf 130857723052202) (lf 130857723052202)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 8855464070661142249516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972894631594852500) (lf 7231844329804901122060) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577650871)) (node (node (lf 5435957257) (lf 1026938372113596502) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 123158724673594) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 1044923084546768918) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 14563942551) (lf 1026906483658801180) (lf 14563942551) (lf 14563942551)) (node (lf 106115288670369) (lf 8412697198885266473044) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241507) (lf 7969786161343779700768) (lf 15638241507) (lf 15638241507)) (lf 3293521)) (node (node (lf 253975) (lf 1035933474257109032) (lf 253975) (lf 253975)) (node (lf 118760746287240) (lf 828753600028393480) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 999906881764573252) (lf 1957999) (lf 1957999)) (lf 100064618266635))) (node (node (node (lf 9740205152083120300038) (lf 15032860679) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468587) (lf 7822284278442500816950) (lf 11745468587) (lf 11745468587)) (node (lf 135804653068439) (lf 101164465569804) (lf 135804653068439) (lf 135804653068439)) (lf 1711431637323710524)) (node (node (lf 10403094675) (lf 136354475335800) (lf 10403094675) (lf 10403094675)) (node (lf 1466517) (lf 125359358771258) (lf 1466517) (lf 1466517)) (node (lf 15101304989) (lf 1071957876451164182) (lf 15101304989) (lf 15101304989)) (lf 3277089)) (node (node (lf 972878684649324680) (lf 8043735265026314502172) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1017928978064244931) (lf 1035951074228093018) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805324288167) (lf 1044953871543894048) (lf 135805324288167) (lf 135805324288167)) (lf 3473755)) (node (node (lf 1297071879269629968) (lf 125359358771240) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6241787917) (lf 972878683709308936) (lf 6241787917) (lf 6241787917)) (node (lf 1657386792662171728) (lf 1071975470918910040) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 1026906486276390940)))) (node (node (node (node (lf 1106053) (lf 94567328596012) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 1035922479140782124) (lf 1400995) (lf 1400995)) (node (lf 7583965257) (lf 8781623031379431981064) (lf 7583965257) (lf 7583965257)) (node (lf 811091) (lf 130849266335814) (lf 811091) (lf 811091))) (node (node (lf 774704907278172292) (lf 123158187737099) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719403) (lf 1008923976489680950) (lf 3288719403) (lf 3288719403)) (node (lf 136903762043081) (lf 693635711173345300) (lf 136903762043081) (lf 136903762043081)) (lf 3318163)) (node (node (lf 1286293) (lf 900805692213231644) (lf 1286293) (lf 1286293)) (node (lf 12953526455) (lf 8855392024062220468288) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 7231889373497756303386) (lf 123709890961569) (lf 123709890961569)) (lf 3309873)) (node (node (lf 33537051025429) (lf 819749693805658152) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276495052932) (lf 96764875636784) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1080992019110461640) (lf 999890383050244134) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441009))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 1409359877) (lf 1409359877)) (node (lf 56627600613411) (lf 8043735273822407524396) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043744303020015894674) (lf 8781316788803793485836) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479)) (node (node (lf 1695879) (lf 1117002667811340360) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 900825483422728250) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 882786896194338836) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211535)) (node (node (lf 14429642899) (lf 7084369465202851627036) (lf 14429642899) (lf 14429642899)) (node (lf 532539) (lf 9150666030031676768320) (lf 532539) (lf 532539)) (node (lf 15369789635) (lf 909811792090808346) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 990879889489084564) (lf 109955995090984) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120453641) (lf 675614715594063880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194661) (lf 882802289357127728) (lf 7584194661) (lf 7584194661)) (lf 3416479))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232775721031) (lf 7969714092754625363980) (lf 52232775721031) (lf 52232775721031)) (lf 206716307161204)) (node (node (lf 9731940489) (lf 1080981567642140758) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880044) (lf 963886874261880890) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990912328639266970) (lf 765694405394120726) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162395)) (node (node (lf 10805747849) (lf 7822284264148849655836) (lf 10805747849) (lf 10805747849)) (node (lf 140750441873568) (lf 1026943874570682452) (lf 140750441873568) (lf 140750441873568)) (node (lf 15906676933) (lf 101165807829024) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 10805829783) (lf 963880277192015912) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 7969741112153366380552) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 122058139484230) (lf 7584210991) (lf 7584210991)) (lf 15033491467))) (node (node (node (lf 106507) (lf 125351036928011) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8412580088802280210486) (lf 1417261) (lf 1417261)) (node (lf 1108007568621101206) (lf 999900281742016524) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 17181802716)) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 1035953265466703930) (lf 3691307031) (lf 3691307031)) (node (lf 6376087639) (lf 82468741365782) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 50031738724379) (lf 8855392004271011168284) (lf 50031738724379) (lf 50031738724379)) (node (lf 5704851525) (lf 8855464095949909688410) (lf 5704851525) (lf 5704851525)) (node (lf 1071984270166999206) (lf 792724799251415078) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3277151)) (node (node (lf 12953329823) (lf 1080989262411497512) (lf 12953329823) (lf 12953329823)) (node (lf 12249124497688330010636) (lf 882780299124572168) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 132507192107241) (lf 972885277557702724) (lf 132507192107241) (lf 132507192107241)) (lf 100059182333963))))) (node (node (node (node (node (lf 155653) (lf 15033491496) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 7084369473998944649260) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465223) (lf 74772159971336) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 999906875724660804) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651596) (lf 7896107283534492270646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 66526426882121) (lf 972854491232124940) (lf 66526426882121) (lf 66526426882121)) (lf 17249018049)) (node (node (lf 1220629) (lf 1117018061242564708) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 7822320312737077985344) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245099679) (lf 1044953870872805398) (lf 122610245099679) (lf 122610245099679)) (lf 3424553)) (node (node (lf 120407060603027) (lf 8412697168098940895260) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 1080989269927788644) (lf 117111478853827) (lf 117111478853827)) (node (lf 136904835916005) (lf 909828290939273254) (lf 136904835916005) (lf 136904835916005)) (lf 3424613))) (node (node (node (lf 1335431) (lf 963864884028997643) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 130857453862982) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 385067) (lf 8486484158687564480566) (lf 385067) (lf 385067)) (node (lf 15101272277) (lf 7231844334202947633172) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 10537312389) (lf 774704901707366428) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 9150548936441364922432) (lf 2039993) (lf 2039993)) (node (lf 1153045214564941984) (lf 8781415875692177211418) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162431)) (node (node (lf 85837127663781805736280076) (lf 981879282806915112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630687899719) (lf 630578719320277000) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906463915) (lf 127555698245674) (lf 15906463915) (lf 15906463915)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 954863185889493046) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 8855401020266358947884) (lf 56628540137507) (lf 56628540137507)) (node (lf 102762974708232082422267924) (lf 828747003226963980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798647)) (node (node (lf 1187857) (lf 1035944469373550603) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1026926274868150330) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610379350219) (lf 127553281589268) (lf 122610379350219) (lf 122610379350219)) (lf 3178773)) (node (node (lf 7896026205551422750854) (lf 8412535038512355262492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483383) (lf 1008923977697640520) (lf 483383) (lf 483383)) (node (lf 1859779) (lf 1044953871141240858) (lf 1859779) (lf 1859779)) (lf 3440973)) (node (node (lf 2214846491) (lf 136347495383080) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 7453178234893030866952) (lf 48933703852041) (lf 48933703852041)) (node (lf 892973) (lf 127555160637488) (lf 892973) (lf 892973)) (lf 3359103))) (node (node (node (lf 1368199) (lf 105562176487482) (lf 1368199) (lf 1368199)) (node (lf 162730942472200) (lf 981884780365168694) (lf 162730942472200) (lf 162730942472200)) (node (lf 65426780905495) (lf 1044926382410612748) (lf 65426780905495) (lf 65426780905495)) (lf 1153058410315186360)) (node (node (lf 11879587985) (lf 1117012562409111563) (lf 11879587985) (lf 11879587985)) (node (lf 3691405347) (lf 1026938369496236090) (lf 3691405347) (lf 3691405347)) (node (lf 761941) (lf 792716003158392854) (lf 761941) (lf 761941)) (lf 3326235)) (node (node (lf 12416458889) (lf 8855301932278463594524) (lf 12416458889) (lf 12416458889)) (node (lf 6644342851) (lf 9150621005030519259220) (lf 6644342851) (lf 6644342851)) (node (lf 13208400242012121219110) (lf 882793493264105504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178841)) (node (node (lf 999887088878043286) (lf 1117009263874179112) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 14698504387) (lf 792708305905909768) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 127556906319946) (lf 16175194287) (lf 16175194287)) (lf 864776894657298443)))) (node (node (node (node (lf 155659) (lf 126452897726504) (lf 155659) (lf 155659)) (node (lf 15100813457) (lf 8855256905078282829868) (lf 15100813457) (lf 15100813457)) (node (lf 7449731147) (lf 909801896888844296) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919587504) (lf 8781623064364780814404) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3020136461) (lf 954868679756480523) (lf 3020136461) (lf 3020136461)) (node (lf 97318390292621) (lf 8855337975369133785142) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622509781) (lf 999876089399083020) (lf 123709622509781) (lf 123709622509781)) (lf 1157561459784024256)) (node (node (lf 10182981046450943836164) (lf 1117019159478976523) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685277846) (lf 8855337980866691924032) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1008928926708908190) (lf 7231844337501482516506) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)) (node (node (lf 981871590655615114) (lf 1026943870812586012) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 9150621013826612281444) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 127555698212902) (lf 136904835915977) (lf 136904835915977)) (lf 3359079))) (node (node (node (lf 1597579) (lf 1026915279751708683) (lf 1597579) (lf 1597579)) (node (lf 1876131) (lf 8855301941074556616748) (lf 1876131) (lf 1876131)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 1071975465952673872) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 1116998268757737483) (lf 1433745) (lf 1433745)) (node (lf 909359) (lf 1035951071812173878) (lf 909359) (lf 909359)) (node (lf 136904298930377) (lf 828753600833699860) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 47830836371475) (lf 8043555121041219354652) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575931) (lf 8855419045659984740416) (lf 4362575931) (lf 4362575931)) (node (lf 6913040483) (lf 909828290133966874) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 88521223397517) (lf 1116987273641295912) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768226848774) (lf 828743704423596040) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15235375275) (lf 101166881488944) (lf 15235375275) (lf 15235375275)) (lf 3473785))) (node (node (node (lf 1155205) (lf 123157517230134) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 9150566939844758159404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510330671253) (lf 693631313797922828) (lf 121510330671253) (lf 121510330671253)) (lf 16712130743)) (node (node (lf 5435957261) (lf 123159664713814) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 954873077803057210) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245066955) (lf 1044919786011836438) (lf 122610245066955) (lf 122610245066955)) (lf 3326229)) (node (node (lf 14563860629) (lf 954848888547131420) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 1008923978502946900) (lf 1581121) (lf 1581121)) (node (lf 1603345246266892386) (lf 828759099197227040) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3178833)) (node (node (lf 2080595991) (lf 981890277923356712) (lf 2080595991) (lf 2080595991)) (node (lf 128106595131529) (lf 720650711867850760) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 107764488126532) (lf 16175177957) (lf 16175177957)) (lf 85770966892555))) (node (node (node (lf 9740061023700435124228) (lf 116553870163979) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 1080963973643714614) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311441748119) (lf 792710505600253964) (lf 119311441748119) (lf 119311441748119)) (lf 893021)) (node (node (lf 1812111379) (lf 126458870415371) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1035947767908483130) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 101165136740374) (lf 14832853205) (lf 14832853205)) (lf 3178785)) (node (node (lf 828750302433935496) (lf 1008916278163341340) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235326147) (lf 1117015867252473942) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643239) (lf 999887084515360800) (lf 128108608643239) (lf 128108608643239)) (lf 3359067)) (node (node (lf 1297054836638056464) (lf 1026940568519524392) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5033730061) (lf 882806691161735176) (lf 5033730061) (lf 5033730061)) (node (lf 1080995317645164718) (lf 130854232637520) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963856091224653852)))) (node (node (node (node (lf 548883) (lf 819749693805658123) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 981879282807029804) (lf 1335331) (lf 1335331)) (node (lf 14966972619) (lf 1071931485487497224) (lf 14966972619) (lf 14966972619)) (node (lf 958515) (lf 118753162035270) (lf 958515) (lf 958515))) (node (node (lf 702640716170477700) (lf 981890281211904064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15906218125) (lf 8412670160794827784246) (lf 15906218125) (lf 15906218125)) (node (lf 123709622509769) (lf 8781623033578455236620) (lf 123709622509769) (lf 123709622509769)) (lf 3252619)) (node (node (lf 14295408787) (lf 819740897712603164) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 1008922877649125440) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490649) (lf 8781370839695903424538) (lf 141302345490649) (lf 141302345490649)) (lf 3440941)) (node (node (lf 18143888236565) (lf 9150611967044938924060) (lf 18143888236565) (lf 18143888236565)) (node (lf 954873085387358340) (lf 101166210785318) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803273) (lf 91264834388006) (lf 136905372803273) (lf 136905372803273)) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641295883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869618308) (lf 8043681230626878980140) (lf 125355869618308) (lf 125355869618308)) (node (lf 14430134419) (lf 7969660049559096819724) (lf 14430134419) (lf 14430134419)) (lf 958549)) (node (node (lf 1695883) (lf 123158725189704) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 8855464076158700388406) (lf 11745452199) (lf 11745452199)) (node (lf 9150593986187843240136) (lf 972878684514615316) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3293453)) (node (node (lf 10256777044239291965446) (lf 8855211860285916020764) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575901) (lf 1117015865776078912) (lf 4362575901) (lf 4362575901)) (node (lf 6913024035) (lf 127555698114586) (lf 6913024035) (lf 6913024035)) (lf 3227975)) (node (node (lf 121506840682637) (lf 123157516566568) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964805) (lf 7969660047360073564168) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757540335786) (lf 127555698294832) (lf 129757540335786) (lf 129757540335786)) (lf 3219847))) (node (node (node (lf 1613957) (lf 1026920779927552054) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 9150611975841031946284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990909030104334484) (lf 720652910891106316) (lf 990909030104334484) (lf 990909030104334484)) (lf 1117028512710705334)) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 1026930672914726970) (lf 132504104607917) (lf 132504104607917)) (node (lf 999920078253867210) (lf 828753600967917590) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 12416376969) (lf 1035913683047759900) (lf 12416376969) (lf 12416376969)) (node (lf 141300197695665) (lf 8486484175180238897236) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789637) (lf 1044931881311010848) (lf 15369789637) (lf 15369789637)) (lf 3342673)) (node (node (lf 6375596055) (lf 1080969471201902632) (lf 6375596055) (lf 6375596055)) (node (lf 127556839309448) (lf 7231871349203642138632) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211047) (lf 127556503666756) (lf 7584211047) (lf 7584211047)) (lf 105562176487435))) (node (node (node (lf 13490069641) (lf 15033491514) (lf 13490069641) (lf 13490069641)) (node (lf 11611234467) (lf 7896071254737473241142) (lf 11611234467) (lf 11611234467)) (node (lf 1108007568621101266) (lf 909828289194442764) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105581)) (node (node (lf 12013707411) (lf 136354475212811) (lf 12013707411) (lf 12013707411)) (node (lf 1515669) (lf 126458870415418) (lf 1515669) (lf 1515669)) (node (lf 14832803997) (lf 882787995034877974) (lf 14832803997) (lf 14832803997)) (lf 3326241)) (node (node (lf 972878685320429704) (lf 1008922875233206300) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 1080987070501879898) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 8781650066171335786528) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 1297071879269613584) (lf 126458870415400) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 6241689613) (lf 999900281473581064) (lf 6241689613) (lf 6241689613)) (node (lf 1657386792662171696) (lf 127558248497246) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 864785695515344940) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 1080958476085575724) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 1044957168468213768) (lf 5436416017) (lf 5436416017)) (node (lf 811059) (lf 999917870841004102) (lf 811059) (lf 811059))) (node (node (lf 139275) (lf 123158188351552) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8412679167994082541622) (lf 3288719399) (lf 3288719399)) (node (lf 14564384969) (lf 7453178241490100633620) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 14295474325) (lf 954848888546983964) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345441441) (lf 765696603746287642) (lf 141302345441441) (lf 141302345441441)) (lf 3359031)) (node (node (lf 18143888187405) (lf 94561892663336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404100) (lf 15570763893) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117020816129425608) (lf 127554489548838) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457393))) (node (node (node (lf 4630585349) (lf 864791193073483830) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 1008922876306948140) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 5682272791614206427148) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 1433759) (lf 963886877550231636) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 954868679756480570) (lf 35737416622121) (lf 35737416622121)) (node (lf 12765570287955625000986) (lf 81369229738004) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244303)) (node (node (lf 12282224791) (lf 7379517370382741323804) (lf 12282224791) (lf 12282224791)) (node (lf 4362526767) (lf 8043735289215570313288) (lf 4362526767) (lf 4362526767)) (node (lf 15369789603) (lf 84667764621338) (lf 15369789603) (lf 15369789603)) (lf 3457353)) (node (node (lf 990879889489084556) (lf 119852807700520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 675614716265152520) (lf 48933166964745) (lf 48933166964745)) (node (lf 925805) (lf 96762392526896) (lf 925805) (lf 925805)) (lf 3441021))) (node (node (node (lf 319495) (lf 1080963973643681803) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 864791188308705334) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232775720983) (lf 8781370831999322030092) (lf 52232775720983) (lf 52232775720983)) (lf 206716307144792)) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 981901273039798330) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810525) (lf 1044928582104989718) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 14563942549) (lf 8043645193033766928412) (lf 14563942549) (lf 14563942549)) (node (lf 140750441808032) (lf 1035951073825439828) (lf 140750441808032) (lf 140750441808032)) (node (lf 1062977070778040516) (lf 972878685319921696) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473749)) (node (node (lf 14966595743) (lf 123158724673576) (lf 14966595743) (lf 14966595743)) (node (lf 6107521091) (lf 1044926382142177288) (lf 6107521091) (lf 6107521091)) (node (lf 7449927727) (lf 15570763846) (lf 7449927727) (lf 7449927727)) (lf 85764591550475))) (node (node (node (lf 221195) (lf 126450682773515) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 8486367065097252634678) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568553951382) (lf 127555697999884) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 909407)) (node (node (lf 14161207443) (lf 1080989262411497483) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 1080989262411497530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 972859988790263830) (lf 6376054815) (lf 6376054815)) (lf 3260711)) (node (node (lf 85231410240267290920763402) (lf 9150539909450900865052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6778593349) (lf 9150612001129799385178) (lf 6778593349) (lf 6778593349)) (node (lf 1108013067185963174) (lf 1044931881713664038) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3318163)) (node (node (lf 15100813471) (lf 1117018059967332392) (lf 15100813471) (lf 15100813471)) (node (lf 12249124504285802479628) (lf 7969876220142187741192) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507192107185) (lf 127556502732868) (lf 132507192107185) (lf 132507192107185)) (lf 3892641803))))) (node (node (node (node (node (lf 286725) (lf 15032713227) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 8043600165833586163756) (lf 123705863938193) (lf 123705863938193)) (node (lf 6376005711) (lf 972852292208869384) (lf 6376005711) (lf 6376005711)) (node (lf 141303419314353) (lf 127556502814788) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400971) (lf 900825483422728203) (lf 1400971) (lf 1400971)) (node (lf 11068532865973856059404) (lf 8043681236124437119030) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 66526426865737) (lf 127552744636428) (lf 66526426865737) (lf 66526426865737)) (lf 17248952545)) (node (node (lf 46731190509587) (lf 1080990361923141643) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 7896107289032050409536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008928926708973774) (lf 1071984264730230806) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457321)) (node (node (lf 120407194820755) (lf 8486484144393913319452) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571876035) (lf 1117018066946818148) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 101166210482214) (lf 128108608659657) (lf 128108608659657)) (lf 3457381))) (node (node (node (lf 1597575) (lf 981879282806915083) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1008911881190506540) (lf 12013887651) (lf 12013887651)) (node (lf 6107619411) (lf 6272559594774731063308) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 1071967769371213898) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 1080969472745799744) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 8855419040162426601526) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 720657308937617428) (lf 136903762026697) (lf 136903762026697)) (lf 3227913)) (node (node (lf 14295474325) (lf 7084324429206577840156) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1008926176184057920) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564909216) (lf 828759098794573850) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3309887)) (node (node (lf 85837127663780156267462668) (lf 123156845396008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 56630687883331) (lf 630578719991365640) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878283) (lf 93463857643562) (lf 16040878283) (lf 16040878283)) (lf 3408249))) (node (node (node (lf 1122437) (lf 963870384875814966) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 1008926174841880620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726246480931749908) (lf 7231817308207136849932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986667575)) (node (node (lf 1140957193) (lf 1080980468130512980) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 1035933474257109050) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610379350171) (lf 1044953870738587668) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 10805764245) (lf 8486322014807327686684) (lf 10805764245) (lf 10805764245)) (node (lf 483359) (lf 1008926176720928840) (lf 483359) (lf 483359)) (node (lf 1859747) (lf 828753601639006240) (lf 1859747) (lf 1859747)) (lf 3457357)) (node (node (lf 2214846487) (lf 900825483422728232) (lf 2214846487) (lf 2214846487)) (node (lf 12101460473106039095304) (lf 693629114774667272) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1974509) (lf 1044953872617635888) (lf 1974509) (lf 1974509)) (lf 3383707))) (node (node (node (lf 1122313) (lf 105557411708939) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 123157516599350) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 828755799320117260) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153058410315055288)) (node (node (lf 792721505079361672) (lf 125359359058020) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1499315) (lf 1035945568885194810) (lf 1499315) (lf 1499315)) (node (lf 6241820701) (lf 1044931880639922198) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 14563942537) (lf 9150449837458353291292) (lf 14563942537) (lf 14563942537)) (node (lf 5033746499) (lf 8412697199984778100822) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 8781532972581023940640) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3227993)) (node (node (lf 1318945) (lf 981902372551442472) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 792708306576998408) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192058063) (lf 118759604551760) (lf 132507192058063) (lf 132507192058063)) (lf 900805696441352220)))) (node (node (node (node (lf 286731) (lf 131950724382760) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 864785690750566444) (lf 15101075617) (lf 15101075617)) (node (lf 6375989319) (lf 972852292208951304) (lf 6375989319) (lf 6375989319)) (node (lf 1153054011731837104) (lf 111056043720774) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 80999653353768227677749252) (lf 963875882433953856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9150485880549023481910) (lf 11611234445) (lf 11611234445)) (node (lf 119311441764553) (lf 127552744718348) (lf 119311441764553) (lf 119311441764553)) (lf 3162371)) (node (node (lf 1243039678052057092) (lf 1117019160754192486) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 720660607472500762) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244331)) (node (node (lf 981870491076804746) (lf 1035951070067343388) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907571875973) (lf 9150666050922397696102) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803301) (lf 1071957877524906022) (lf 136905372803301) (lf 136905372803301)) (lf 3457383))) (node (node (node (lf 1335443) (lf 1026915282369413164) (lf 1335443) (lf 1335443)) (node (lf 1417349) (lf 9150449846254446313516) (lf 1417349) (lf 1417349)) (node (lf 14295916691) (lf 666609715362562060) (lf 14295916691) (lf 14295916691)) (node (lf 135255098540210) (lf 1071978764487606352) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 1080987068085960758) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 1044926382947483668) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 47832447049751) (lf 1008900885000323100) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124077) (lf 9150566950839874437184) (lf 4094124077) (lf 4094124077)) (node (lf 6778806339) (lf 101165405175834) (lf 6778806339) (lf 6778806339)) (lf 3547567)) (node (node (lf 86322065875085) (lf 100059450884136) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 7231790284410349322248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723248842) (lf 101166881570864) (lf 130857723248842) (lf 130857723248842)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 123157516566539) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 1026943871886327852) (lf 100617059360931) (lf 100617059360931)) (node (lf 990910679573217476) (lf 7969687071156861091852) (lf 990910679573217476) (lf 990910679573217476)) (lf 16577781975)) (node (node (lf 2214731785) (lf 123159664312331) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 963880277192015930) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066907) (lf 828750302432985110) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 10805764233) (lf 981870486714007580) (lf 10805764233) (lf 10805764233)) (node (lf 4362477601) (lf 8412679184486756958292) (lf 4362477601) (lf 4362477601)) (node (lf 1603345245797105732) (lf 7231916398394055458848) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3244369)) (node (node (lf 253979) (lf 123158187737128) (lf 253979) (lf 253979)) (node (lf 128107668906121) (lf 720650712538939400) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177901) (lf 107764488208452) (lf 16175177901) (lf 16175177901)) (lf 9060024331))) (node (node (node (lf 9740205138888510980100) (lf 117653516009483) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994520702001000833034) (lf 1116992771199549494) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 135804653084887) (lf 1044931879968833548) (lf 135804653084887) (lf 135804653084887)) (lf 892989)) (node (node (lf 1812127763) (lf 131956428824688) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1080983764853276730) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 999900282413105174) (lf 14832853149) (lf 14832853149)) (lf 3211553)) (node (node (lf 972865490509791368) (lf 8412616103305648078876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 9150611998930776129622) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 127554086895648) (lf 135805726957799) (lf 135805726957799)) (lf 3391835)) (node (node (lf 1297071879269629980) (lf 1080983764853276712) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 6241787973) (lf 101164197134344) (lf 6241787973) (lf 6241787973)) (node (lf 1974385) (lf 999917876880851032) (lf 1974385) (lf 1974385)) (lf 981870490002604060)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 123156845510700) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 8191327221019652587528) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 122052099571782) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 123158187737095) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693907596) (lf 8855392018564662329398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 828747003763834900) (lf 136904298930391) (lf 136904298930391)) (lf 3260675)) (node (node (lf 10537312403) (lf 85765799608348) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 8412670166292385923136) (lf 1515703) (lf 1515703)) (node (lf 123710025179297) (lf 828753601236353050) (lf 123710025179297) (lf 123710025179297)) (lf 3457325)) (node (node (lf 18143888236557) (lf 8855473069064303984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026930679425286276) (lf 127554489851942) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 127554489466918) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342703))) (node (node (node (lf 1089541) (lf 100064618299446) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 8191020978444014092300) (lf 14698569923) (lf 14698569923)) (lf 991351)) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 9150611981338590085174) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 127555698065428) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 9150359765465805717532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 9150611986836148224064) (lf 4094009373) (lf 4094009373)) (node (lf 15504023779) (lf 7453367395972985421850) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 121506572181645) (lf 1026920777309929512) (lf 121506572181645) (lf 121506572181645)) (node (lf 40136939708425) (lf 1044916486537379848) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857051963562) (lf 1071957878195994672) (lf 130857051963562) (lf 130857051963562)) (lf 3375485))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 8855473077860397006892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990910679573102740) (lf 7453205258689818394636) (lf 990910679573102740) (lf 990910679573102740)) (lf 2039929)) (node (node (lf 5436088337) (lf 1035945568885194763) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 1080973869248479290) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867162) (lf 747680006213517334) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293463)) (node (node (lf 14563860617) (lf 1116978477548388380) (lf 14563860617) (lf 14563860617)) (node (lf 106115221553312) (lf 8855419056655101018196) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906709733) (lf 8781442900588476366880) (lf 15906709733) (lf 15906709733)) (lf 3375445)) (node (node (lf 778271) (lf 1116998268757737512) (lf 778271) (lf 778271)) (node (lf 1044953874296242312) (lf 747672309632122888) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856897071) (lf 12348686406) (lf 62129856897071) (lf 62129856897071)) (lf 109960223064075))) (node (node (node (lf 900799099506311300) (lf 15032860683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452195) (lf 8043645207327418089526) (lf 11745452195) (lf 11745452195)) (node (lf 999917878962176150) (lf 101164465651724) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105565)) (node (node (lf 14161191059) (lf 136354475368568) (lf 14161191059) (lf 14161191059)) (node (lf 12349489300) (lf 131956428636218) (lf 12349489300) (lf 12349489300)) (node (lf 1008927827197329564) (lf 882787995705966614) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162407)) (node (node (lf 972878685320413320) (lf 8412670146501176623132) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 4899512387) (lf 1117015867520909402) (lf 4899512387) (lf 4899512387)) (node (lf 1108016365787996386) (lf 828755801064947750) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3162463)) (node (node (lf 10805829789) (lf 131956428636200) (lf 10805829789) (lf 10805829789)) (node (lf 7315431437) (lf 127555697967112) (lf 7315431437) (lf 7315431437)) (node (lf 1657386792661942320) (lf 130857454469230) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116978478555529244)))) (node (node (node (node (lf 1204357) (lf 864785690750451723) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 1116987273641410604) (lf 1859747) (lf 1859747)) (node (lf 12396716465226540187664) (lf 5534689831825006821388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 679987) (lf 127557845057606) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1026926277217255488) (lf 253969) (lf 253969)) (node (lf 401455) (lf 8855401025763917086774) (lf 401455) (lf 401455)) (node (lf 16711885015) (lf 693635711844433940) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 1220741) (lf 981870486713860124) (lf 1220741) (lf 1220741)) (node (lf 16711622839) (lf 8043744292016778559552) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564942040) (lf 7969759136447480545306) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359035)) (node (node (lf 51129505521677) (lf 864785690750451752) (lf 51129505521677) (lf 51129505521677)) (node (lf 47833655337027) (lf 130854232694894) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117024664621465800) (lf 1044953871946547238) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 864791188308672523) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 8855392013067104190508) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933972254741) (lf 828744804203675660) (lf 48933972254741) (lf 48933972254741)) (lf 974951)) (node (node (lf 1695903) (lf 981901273039798283) (lf 1695903) (lf 1695903)) (node (lf 62125695688745) (lf 963875879145439290) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765570287955624935450) (lf 972858889278636052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260687)) (node (node (lf 14429708439) (lf 7822239228152575868956) (lf 14429708439) (lf 14429708439)) (node (lf 532535) (lf 1008922878185996360) (lf 532535) (lf 532535)) (node (lf 1892579) (lf 127553684160538) (lf 1892579) (lf 1892579)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 15032860712) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852101) (lf 1044917586049024008) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194605) (lf 127555160555568) (lf 7584194605) (lf 7584194605)) (lf 3473789))) (node (node (node (lf 581639) (lf 1080963975456096310) (lf 581639) (lf 581639)) (node (lf 162730942472230) (lf 900819985864540214) (lf 162730942472230) (lf 162730942472230)) (node (lf 48934106488855) (lf 828753600296828940) (lf 48934106488855) (lf 48934106488855)) (lf 141303956185305)) (node (node (lf 11879456909) (lf 1026940568519524363) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 123159530078266) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6241869909) (lf 8781415873493153955862) (lf 6241869909) (lf 6241869909)) (lf 3244315)) (node (node (lf 12416360585) (lf 1008911880116764700) (lf 12416360585) (lf 12416360585)) (node (lf 1153027619828400288) (lf 1080987070099226708) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 127555698163744) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 10671579287) (lf 1117002666804314152) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500754599946) (lf 7231889363602151653384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503521126143398363182) (lf 130854232637510) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 819740903416971292))) (node (node (node (lf 352267) (lf 131948912001035) (lf 352267) (lf 352267)) (node (lf 11068316686594672508940) (lf 8855301946572114755638) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1777753) (lf 882782497476739084) (lf 1777753) (lf 1777753)) (lf 210014640652382)) (node (node (lf 12013756563) (lf 1080989264223535204) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1117018059967332410) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 127553415725078) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309863)) (node (node (lf 85232590831888008332066826) (lf 8043744272225569259548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 8855473103149164445786) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365787996326) (lf 8781442903887011250214) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3514795)) (node (node (lf 10805813393) (lf 1117019159478976552) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285399777292) (lf 1044942874816839688) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 141303419363561) (lf 1071964470836248644) (lf 141303419363561) (lf 141303419363561)) (lf 105562176487464))))))
set_option maxRecDepth 524288 in
private def p27191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef433946218f42188200cc69700311a4e34980188d1f1a3c00c4f0b819e01647854f5b8652073c152834a9eb301640e280d104ba00ec0ca8f0a9d9303bc02d8ec89eaf07147ab4ef180ca3bc2112c64b04493a163408e849cbf015472f43e781120f9a04dc0830135025e041809684a70194129425b80ca096a12bc06504ad0956032825484b3019412c4279810e09e2727c0871c9d05160318144812b020c04a40938106024a04cc083013101de03080769c7b021471e418b810a062a0c4c0850311063e042818e9cc3011c7304f0b9e1601b27abc07d01da06540be4f2b878a3caa7aac54500693b6e01d80d11e1a3b6a38bc79f0e2d3d4e0688eda9ea3192c33146d38e1e1e8c3698f07839e017417d8f069e9f15641cb4f4d8b960a5a393c77d0e4d3d2e33b83589e93052417b473f8e521cfa36dc7b30db53d1e07581309e8b0d3c0f94f4383b6030a7a0c21904691c36386827094db01847a046bf867629b2052c6bf01493c5602e8f14935f26bc4d8493992720cfc4a44f41808e01da365c7930d953cfe1a781ea9e7b1d3420f4f3b85f61a6279cc7310d453cde02c80810d363c7a79ac4590a213cce1b383de9e63021c15780c28e6b01541cb471b80b23cc235ec0a50e3604ca35cc0a50d721af43d987a30d461cd4798c06f00120ea272dce5b083d3cbe2f8841e9e5b019415880c29e5701cc794cedd03e53c960e7807d1e493c7602c8f1c8f931f2433f4f2784ba1aae17d86aa9e4b03bc17d81369e4702bc16f4f1f880601641b38f1e9e43016478fc3bb07553c76004806e8d871b0c0524f1b80b204ca78cc6a70e9d0b361a782cc9d9b1ae40524ebb824e11524d7c33b135d298e19f8a628dff29dc1a28ac08daf1b8403946ab80b21aac3be86ff048e004c0038eba8d57016435586d71d993c5e19d8a649d7f029475f81f29e2b03bc0e6807f06520bec0be8f070dbf3b2c36f4ec38032029476186928e231df43884f138c02397239dc7290e751aee35d80a49d8b0ca40528ec502f93966052841f1cb21ae2788c2b30c113c3e01d8059019e06540378f0d8d8e042a785cedd03d53c2602c80c7011e01bc35386b09e0f03bc098426b865209aa755c0651d553c1603f826a9e073ba4780c25f1dff1c1c3d64ee98c623ba277ec33305860d42390c7bb0e413bee02c80cf038e07ac0988ef99d961bc277bc31506191ad6388877d0d693bd606f829105b13b6604180df05223b62779c20f0a513bc615882529ddf196c776c6730f4e1eec3dc47078f3e1c1a23ec47d02a611d2775c14706b51a86350875e9d570ac47554ee98c6e196a3b7c7bb0edd1ea63d587a88d831b040524ee7820a0bda3acc7bb0eb13b9608d82f69dc70c841ad46c78d8e1ed4352469d81b61a72756c0ab01623ab2770c26d0e1b0294761870c8e171ecc3854edf842e158412646fb8f461bea76ec6f10d4f1e8c3534edb80ba097476d413780b6029438d81368e3f1f1c38f4edb807601b2357c7b50d5d3b6602680929d5f1be437bc7b50e191a76041804301251a6e39d80a50d3a1b0a348c6f70dfe1a4434d86a30e723aba76bc6bd01493abe75780709dab0d8c769c0a507561af4768c7a30e693b3e07786989d9b01b40028130859b0b3405246998d320292765c7a30da51c6e36987a30d791a6634c86be859b1b04166869b0e353abe00483aa8d9f1ecc36746e1814a3abc35146d58f261b8234cc6990daa04c2764c1cd02613b1e3d986f68dbb1ed436e47318f661cc2762c6dd1d871ed435d4ec18dda07b275fceaf0dd90636042818c9d7b02ac16c46fd8daa1e4c37e4ebb826201b436787b30d453ae60f58eb782163ad63778eb38f6a1b1a758c69b0dfd1a5635886950d92042a0c8c08501f20642757c7b30d713ab602580929d570864129479d8bea1a7e34f879c9d5302140c842258922199a111c223044a18ba753c58d0cc51a8635087ae9d4b05041874ea38c721962750c1e706bd190e32183a508cd3a7e17382f69d3b193418c86669d371934342831d0ccd3a6610f80349d2f0b245294e958436013411a471d8f8e1c72749c32505ed3a4621484931d1f13d408e84509d1b0c8409182f69d17192c24f86851d130c8c333475b8f561d6a3b6c7c70ed93a1e07282d89d0b16543314e83841214a23b0c75705af1f1c3b042d185ae0b4406145fb8bf619ea740c55d0cf2113a73fc6350902108c2204e7d80a60e7273dc6830cd51c963d987249cf30ee460540018012001400084050772117c1d481331cef1cdc73ac7930da939ce05a80bb006939c631985511cdf19cc3c287ab0f79087e10e821f0c5d39b63048613056610640614e6b83ba1422734c6850cd5399e32486688eef1ecc3bb4e65815202dc1094e63895a19aa730c06101c601da72fc061079a01da72ec0e506a60b7a72dc7311cb31ecc3a64e57822608ac01a450b856617b223dc47b0c4a11da283c50b017e141a72ac433086a394e119822d00693946339876d0f8e1eda727c22104f13936318865b0a9a392e3d387838f761e0a724c2811c8f19cc38b879f0f7d3916316862503be0c323e2c7c70f89390e3128e418d060c7c71fc4b10ccd38f6080818a9c7718a4312857d0aee0ae41294e39866a0cdc5164e3792ca0ccc49a4e35885a10bc01a4e33884e12ea718c2c70b7e0a0232cc6310cb1) (q (ReplayFast.packedGroup 6 0x1d143a0875b0eda39fc10388d711c63e4c476439d90b223b21c9c39300420e727fcc7a10d3e17e27fbc04f1f9f0da41ca485991722164462877107f624343418fcf0cf53fd63af87bc9f9f22e442c88c50ee2020403e8fcf040e238c27283fb121a1a0c03d85b906f60ffc3a2875b1cfe235c7f9c5010a3d3ef67de87a09fbb1a0c33d4fcf90b223143b8863509ca1dd41fd890d0d0619ec2dc85cb1fba1ef23b8c3fb121a19dc26e88ed1f721dc43ad837b1cfe235c32583250ccd390e3258e8890b3216427888ec90b3114431283fb121a23b43418e430cce21641938fce9fe313b4215845087f70fec43ec7a71dd10fee1fd88ed0d0e1dbc7dc8fba87f71dbc1fd8fb911d90fee1fd88ec8c3f1d643c1854b0c3611021fdc87d11f2241c2dd87430c3e020403d83fb118a3fbe2728fed87060ffa1fdc76f0e86020403d8feb08aa11441ba84a107f6106c45c4feb80fa0204210842b0852238c46b84c389f6130a7f4c5c90cf53f36215845490fb1724476887d09d23f3243ecee90f4e1dbc4768fb90f5218c47ea86970cf61a2c452832d10f93f9e2c8855c9fcb194c1864fe387163f8621484529fbf0e2c22b4fdb8d0e14a27ebc42908a1187e30f8fd71fb313944624fd78c3e1ebe093871f89d21fd230fc10500fa01ec7eb866f0c3e069c7ef46e78ca60504186461f8dce1c7c7eb866f00fa01fc3d788e301021db430f84c09faf3f5c08d8fc79f8e1fd27ebc7af11c60414318807d010201ec3db87bd0eda1ba410381a71fb11ebe3d78fd711da13ac0828fdb0cf61a2c45283351fbf046c3fa4fdb8c621ef4374807d00f6069c7e6c7f51f9a21f23d7cfd70c6e18c47778fd70f5e1d247ed4fdd9f7a20c27edc08100f617242e588f910620ffc19b83831fb31fd409388c48f5f18dc3d7865a9faf16e447684eb1fab16f44838fd38d0e19ea7e8c5390b5d3f3e19f88a49f9b0d1442c833b114a0c547e5c68b04120d6a740c38b1d013f2608e87f49f8f0cc443e4fc58f5e19627e1c75b0885187e30f8fc1865621f27dfc7a70cb13ec6344867a8a7b14f429d8034840f137c7d841f9840e07e40614fbd865e21f27ddc5c70cf53ee603e808109ba13ac27888e31f6223127dbc4dd0cf53ed60b181ba9ddb3bb432c4fb38d1619ea7d8c42509813ebe76b800f04911036040840d0e5d3eb604180dd018518862b2878f0c411abe0f586af011d3eae02780949f530eac79c80709f4f06740474fa58a7e16ba1a5c29f069e1b04393834a9f4713cc0e04fa1807a0edc1d58d639e7201ba62bcc5707e2358a71ec1df01f20622267c4cf1c79149e25785218a4e19dc2904f9f811e1abc0f64f9d81fe06227cdc0e31cbd11b60a28f9102ee11b426a4f0b869e07247854f99862e05127cbc1d305f604c27cac559072e0e6c1e484ed08a13e4e21884eb0a0213527c8c14508e205da7c7c0f303b206ac0c44f8d846a0ba417b4f5d8b923d727c5c047079e01da7aac5471ea93e2604181be9f0f13d433d4ec580fe0a94762470d80fe0a94194870c86ab0d5433d4f6b81be3daa7c2c2dd0d120d6a7c1c4070e5d3e06303867a8cbf181c32f85a09eff14e42ae4f7d85660b627bdc2b30c020b727a1c0631e853de602180949eef0a9c76b4f6b809a3daa7bac01b01293dce19482a50db61c2c7b7801304e13dc602580949edf0ca40e7817c9edb0a4c2da862b05ed3dae14880969ed317b47b3c53f0b693d961b183a89ec7178c0614f6181e20512357c6af0ddd3d7e1b583989ebb14e42da4f478a7e15f279bc5c70b693cce76e81ec9e571b6c0bf4f0f9e1e042a792c0ed02151bf609986fd0499006673a80189e43087c11a4ef988ba07b477c81329e3704cc787c6cf0d893b063978ec09e1310fc0864eb79d6e07b276fc1330dbe05fa766c363075539e6737854a9caf037404b4e398ab20e6234ac6c502150db634a808e86d70db41b5862e852b013414a80969c6f064c04a43118d0219aa184c3090c4e0c42718c0591e551f1e2058f368d23017c34847c3823e395a135c07f04d51f06203841e8f7f020479947bb85523c923dcc05f1dbd1ed60768f0e8f6701ec78447ab838e3d1a3d1c1c71e351e7e2028f208f2f0f1473c407180b201c2036c05900d901be02c806e80e70164039454f8c66153a0bec07d02f9091e02e824684db01fc136417f80fa05fa0c0c07d03010eae02f83aa811f01ec04743a980be0ea21d7c05f075d0eb602f83ac84970174125424d80ba0932124c05d049104ce02d8132826b016c09a413180b604c2222c6350889111e31a8446888718d4221427180fe09c21efc08107bd196e318865a8cbb18c432e44418c6a1102137c07f04dd1e5671c8e368f270ccc71845518c6615422a5c6330a951536319854c8e0b1eac38247858f561e123bfc7bb0f711d0e3dd87428e271eec38947678f461d9a364c7a30d911cbe3d98ecc8d1f1ecc347472d8e5e1cb238cc72f0e311c2639787088dd71cbc37547758efe1dd23b1c77f0ec51d7e3bf875e8e931dfc3a446e98efe1ba23c7c79f0f1d1d1e3cf87468e7b1e7c39e47878f3e1e1a3c6c7c70f191ca639487968ed71ca43b547558e521d523bec77d0f291dee3c9877a8ed31e4c3b446f38f261bca349c7b50d2519ce3e186728f7b1f0433947b98f7219ca3dbc7b70ce51e863df86728d2f) (ReplayFast.packedGroup 6 0x20c03c8087010a05ec33987b70dd61db4103808d07ba310c61e81a7034a09a4084810700321eaa82cc895109605ec82bc083010a023462250558f4e196a829c20f06bd414634583211061413e3af8440a09b173433d502d81060214816504b8b6a16dc2e385eca093178430550478efe41163d3865c99470d1440b4c979946325c0cb8c2a905f022404385c11eba20ba821c4a1089d390e041808705aa390a820c083010a13d409381be8413020c0428208a07f18f432d503d8c9e11e281cc4f1091a3f5a817c63d0c72216a810c0b501620224042902f0a1e1362777c6311ddd08262798209037922762128442912b022404284ed0856136a2b5c56b0c5d148e81088410a46408401480b1028a40e444e849f112940e63428894913b40840588029028a148c44e4e438b9e0a5a3cec79d0f4122767218895868a218a291d0392042227429188950662137433c83450c620224043881720621e843c38f5d0b6a14fc42a88d710b540e62919021207a40e4420503d8a4619e47b4c087016a02cc0448f68a0770a5c05980a705bd3da67b485b2a07319e4041808705aa0a5a291c89d2042148c44ac3450fbd148e8108523029a056444a81532071225601480b1028a40bc44a90208a47408429180b1005205148178895868a212a291d0210a4621061a288408a4702c40148145112a3f5c44e902120761a2c107852309f20d1431887df108a0cc4271817b084a12f43ba87bd1fb616f442f503ba0420d14428503982f6020c0428d0b188a067464b50379cc20d7a81ac2170d1d40c604480870b8640d244ad031028e052c33d835b0b72048c0588029028a40bc44a81470c62227481083450fbe211419884e302f610943de8775097a13e42918850912b212c19f8894a06340841a288510d16210619d8840a05f0224042843109b522768108083010a40bc44e8677206140b6100902ca06b3d7442a489d913a40ce100835aa06306f40a381be913b40c44288339113940c6041808509e6080c0de502f810602140a8814b037140b608d81b88d431a84221502b8c96199a814c19d032a3132810d02110d321a43458878a04f02cc05382dca04b1a7c3d04fc39f861a5a7facff50881408e3188eec90d321a4810835b041e21e2434c83b06420cfc4344c5b8332316a810c869067e20ea80fc2b50442095280ed01b04323bc432882e705ee051c186501b8562404a80cc04f012d405e30b861b08cd08a611382290c5d405603f829b0d81404e10c8254a023145c287500f8ac20eb2806c0ef0d79402e154900983ae3b5a803c0df051a025a802c0e52007077406150019ba20f046f34fff855e0a2c7fec21b04f13fee63e803f196d3fb62dd88d69fd71544725865a9fd3018c23d4fdd87d60fa46164fd98bea3f5634f87ac9ac7358c1d44f0587ce16da363c10b0d8e01ba35ac27d011e1ad47824fc9839a03bc0be4f0980823c227e0c3c3087e3f040374fc781d603bc6104fc18d8e04327dcc0ff1d511af602d86bc8dbf03ac0cc81cd02fa1b7c0994e7d80aa00d273dc5410ca218ba486c1df01f20512170c0df012d0b6e17080ad05b5241e20c850a91f31f1433f48b9864e22e2476c4b11cf5238e4a683351579235e296854c918b17542fa48b9841e1a141ad48598aca1e343c04831841e0d6a3fac6850cf51c7e278867a8dd313c47d9461589e2113a251c64d0b1e1a0433243fd8862135a1fdc0f303110e761fd890d106239f41ce87750dd21c7c1fe87f500fa01ec0d281e7094623b47dc8528873b1c7c30a88c50c6a0e7441887bc873b0fec48684a3073a22e442c86810b7a241a42cc3fb121a216433548b987f624342c9859511f216ec48347af8c4e3a4a3a5c6850e9518561fd890d095618543d783fb121a0e742e085bd11f2241c29c858f0716157230ac71f10621ef439186148e3f0ff438f4615906201f403f86151f8120c61fe8fc68f5f0ff43fa85b90b9223e431984e90f7a172c19b883087fb3f2446b85b9117223e431988ed07f6243434183fd11c613842e587bd10620ccc3d74fc991ae16e447684f309460ff4471807d010201ec3a48775040e23147f5844f06ea13841ff4fbd89e63f7246bc8ed09e60fec7ee890c917323b427983fb121a1a0c7f448a58b823fb23a0c44f0c521572251c3fb121a12c447643fd823623b41fe83fb121a128c7ec43fd89de0fec48683fd120e1a047dd43fd89de3f54476874107f9128e2518ff087fb16e41fd890d010201ec2e488f907fa0ffc20d8383117223142568ff08e8316e43a385c911f2172c3198fbd10610e761fd890d1cfa23b41fd890d0e8220c41ce833706661fd43d7c8a504121d2e191835a8e8322e43a5844d8b9619ea1cec8b90e960e741fd890d0f5e23e431985c3089a2314272837f10b23fd43a0444d889e3fac3b98717089921661fd832512191ebe45c874b1fd11dc631a84e50f411d2e278877111891d0673f86670c96235a226c5c300f601fc143439d873a1d043d7844c8e8b1734309444d873a1d043a2844d06ea020403d83ff0e961bac42c88310b963f5242cc10500fa01ec42c83371f913f5633d83fb121a39f634188ec90b3069c7e44745889a0fec48685b90b7a241c340867a8e830e7402983751172020403d88c51cfa0e543b884e506d217243a083ff1faa23b23a0c07d0102))) (q (q (ReplayFast.packedGroup 6 0xf0c6e64bb5877a0ed45f64bb1a1020bd45d88bb5197e0f1465e4bb5877a0eec6614bb180c22ed45d85081a102421c1de83bb1bcd421e6ec83c51bad42160309083210a0ee46095083877a420a842c0611831420e1dd8e2aa10301845f78bf307722fc283fc5cf0cf541f60e381f2a0f702e405482de913b137c44e4d619ac20eec6b2507997da0ecc5f8507782c63ea247cc65911f21e9283ac3b10fb141ce1dd8e029c2b301c6fdcdfb07823852838cbef20c2375a837c33b10e941b670c83c51c3d41ae7f88510a0cf009c00d9063894a0e5282fc027003640e41ca4bb5976a0ee45d9505b8e6e3b4473a8ed7001a04ca80bc0b9015218142d085d105b91aae296854a8aff0aa4355457b8afe188c2bd500d877a375a7d4cdd71d770edc6e74e39804e006c71c4d0f9d76343c0cc8c549d7706740ca8c489ccb18dc33f4e2189a2143260ec49307292f8627a8eba91ab073480647d9804e006c1ca476189da19ea222c6bd09261f62122c8d51cca09143b08445076219840308027003612ac24f88cd17c216242c78c1c97c3201444c80b90152018447782df05922f841dd8dac983b23ac1cc83a520c22fba5dfc06117ed2ebe00b80071f5122de2878c1c8faf018c0308bbe8ec323542228c1d1cca02ec05b849f0a1d11161228e65064a40cc3b0905f08891d862598e64848b0c8c73284ab0d0a0914332905b1be911162598842874f17342ae4245a0660914732849f017602dc0328e2120c5091612281051cca12cc1d384448ebb170c2a846438846190a3abc2d506bd1116732847f116a230447388ef093e0dfc2c488cd11d6108c321876108890e9e013801b11aa399412284b30732041423f8061116a2304473849f06fe16ec4668423088a1d743ab878705ae152c80b83bb17d9091673284b3048a399446a8027003622d446c83990b0a127c46688eb074a32c2122cbaf1cca12cc46a8027003609142c2839920c222d2122ce65175e00ec8338063093e12cc46a80d300ae41a46ed8cef077603ac3eb806f116622dc35183a70d1e09148328842a0d302ec05b850ea0cf399424f80bb016e0194831c50f1b152fd60e3872e975f399405d80b700c2127c5fa48d991b20eec1e08cb891b301845d883b3175d211e46c8589108d41861dd83c11b99388683188049c3b193418e87e2983b018471083bb1839305e0308c170776387282ec423088139964028e6506461a14333864920ca418482e4e6580c60184192817502e6046c73250658c9a0c647e7505d80ca41746c5435185920d42831c58520c13e861b18fa0a0c3213412088eaa0b702ec05b864b0a1d2356192905b20ba37a2423c8d5108e0904401505d817602dc031850f0a1a192c218847897eb143c5fa505ba0b6198405d80b7093e143c6f4505b864a40cc426905b016e02ec24f850f0966376c82b905d20be0e94466505f867e221282ec33f1145416e03290598c923d1a82bc7e30c4e1a141ad815d1d2540ce0328063061140c627a8394a05f0a2c16c502d89de19ea7e7c06500c60b9c1874f938a6e15f238dc06117de09746d646918d521cdc1dd871a8b5b16ac2d6857684931a441244f6789de07026aac363076a0ea26a5cd5504ba352a776c36907cd1c46076819902fd1b8e15080cb1dad1ad6111825282fb0ca413e86e302fa001400986b48dc71b8c36a87110d6609ac003808e8d6b0a6c35a4edf8866328e1b8862e8c230a8c126460d8c1a19d43084c3f835e0fea61ec4b7032605ec0c68bc6921f073407781951dbd242606d807691ff06f47d188fb81e63aa246dc06300c2083c0b748c780ca095401580c290c7194c31748558b82215242fc42d072d216e18b8e9e90ab0df42a544d98a6e1362428c55d00aa3f3a424c65308e90e3e1c3838f0069206e2e1833305860a22409c4a51fe1202e04480871ecd126e190801910d2202c24d881310b6212442a8fed06420064434880b0936204c42488550b76206c34287830f320c84425c359057617d2424c2310031204e1a28868901f12cc2cd449b8d0a390c044808710be203c48482e30482191411888ff0c6614b42e587d10b661f8c33385d30b36126c253862111b6108c463480b8032390c40582310b31202e059802b04a6006472183211016217c40788451211202e00c80890106021c40988491eba172c2da880b052e16cc29585bb0576174c2fa879b0a99212681780191092196c3d387830112021c7ae85cb0b6a23ec29585bb0a992126059802b04a600641908089010e21147ae88490b762152424c81b0112020c0438f5d0b96215414b82bb0bea3fb43cdc7850f35206e04480870ba6206a409c0b30056094c190890f10c6204c422c2411b19206e2e585b2902f19243f1c6850cc9082634284ab0ccd006600c8879003220ec059802b04a60c8440d8523010608243f1808d187e0bec62f47df9b4a31f413e8db48fa302d40598089010e188c324904a89b3161c2ae43dd8d120d62134c41b0be5069e1908685206502c6324866480330d14428801910c60c8405882090fbe05ec82b88168213125c81540b18d0a0c8405a80b10112021442584eb1f26136426d86250cce40441ad40198642148c044863119460cbc816834520621f7c4289059108a139c00c884b1f262124083c63b09063bb200cc84509ce40c43e8832f0c62) (ReplayFast.packedGroup 6 0x2dc46684631c5214247f88e388427119c0b1810500c2084c1dc83b508be2fec32f88cd076202ec05b8063004e006c23d83950dbf3fc4286465f88ce084c1da83b900c22fec0328bd9210a058c22f8519020a0ec405c8bd70cbe1f3434185290dbe236c18f888f108e200c2f782c91cba2f9a3e6c10520be237232fc3b108ce084c1da83b900c22fec842816308be041424388bd0cbe1b7e81c8e388cbf041405b80a900c60184011801b119605bc10187ed031630f45e386df012a2e9a20ec7a91dd1084e0b1810500c601840b7851908ce058c1d88061210a303c1d9840517fa10741098bd70fa62efc32f80eb00c2015c09886990da201ec0018eb30f9a2ea25dfc061017203645f48bad975a330232fc3b100c2119c60783b317fa084c5eb8163020a02ec05b81d50cbe305a3e9c06100ca0bec5ed421380c2058c28c80eb08ce303c2028212883b01940308bdb01720a741558be91e26306a109c061016e02a43e98213177e01945ed805705520bec0e9841d0d312efe03d807d175206b45e447d380ca01845ed805706a62fa414e80d905f6074c34c831b0fa5197e3ec8ff11fae144228cc0610a320ec45f8846707662fb48438bbe8a33119c1dd81630762019400d80250a3242047d48d871bd63d4c6d78e390ab2112411a82930cbe19ea28cc6a50a32058c23383bb00c633b407583b11d6600ec05b80270046006c1ca87cd087a31dc0868cbb032606246974bcd80c605ca3b1c1d508c604ca28cc46707763aea233c7630a32058c0318ceb01d6119c5e68dd701a6301c28b8ddb03aa101c0318ceb00ca360c02b830905520bec3e98698980f1d8c0318ceb00ca360c17d830910992f360b180630ec601843fbc10502e51d8e3fb8763179a14625f7c6a51d661f360548027003602541ca81930f992f36844906c97973d4c3528eb3174b38e421e810e8fef05a4233476388ce14640b487628fd337f41e08e188ec737ec1e283c31bf1119e28c816308ce35643b18d510fd20a44054801b012d1fa601d8c55018e1fa43fb86b1011e09ec5d24bbb887a0e525d2c0b901522e923fbc06319a203ac0328bcb1a911fa605b802303261fda3b1c16308ce146405b80230ec6064c3f487f78312343a3f4c1630a32119c5dd876380c6334407580651db63522233c76308ce072428c8163019e00ec03287e91b2a36f412e8cb08fd314640b180cf00760ec40328063078207b437886a70d921fdc7a98cd71b221fa46cb47f780c636e46df8ce30fd338e407587cd887a043238dc0650e36360a233cbcd0f9a14641e283c108ce1d8c0b180cf00760ec43f480eb038e3ada3f4c063004e006c67a8cfd19fe19848188f808f9b119c3b1851902c601940318dd71b2a33ec07587cd069a0bec77d47cd8f9a34f405c80a905b20b7c2e78e19016e008c66084ef1d51119e3b18163020a018c030816d02de2fbc2338d3d0f9b018c67d80651b2a3ffc78a8da688cf11fc3e6851902c6033c01d83b100ae0f043f884a5093212c423387e90fda1fdc0e58407084618ec0f686590de21bb43d286a71d961cbc16b806d08d21eac11e80651b22365c6618c038cc23e025f7c023016e06225d2c32105b11d8e0b180b70046064c0ca8763031234f23b1c163033a064c054806300361d8c04a8c408ec7064c0b1819d0152019400d8763012a31823b1c1c702c6064c28c83c1078a067406783b1174a31cc63f8c87190a19846618f8118d60aa4793446788fe129424c84b10fd21fb43fb84230c76119c3b18fc4979b058c0828bc380c601840b64bbd817202a41aa82d89777064c5d2c0a91ee9146603080631776058c5f78bbd0a322f340e380eb02663b2c3788c0501ae07b40c980d700c2018c5dd81c701d604cc76586f1016e008c0f68189032a2f0a28cc0610a3205a460343138ca60c4a28cc0610762009c00d8519087a10fc1ca8bf88a330184031847f020a02dc01188bd19722e9428c8bc3031606b40b7451980c2041445e8cb9174a02a400d809500c2018c5dd80eb039a04cc3688eb30dba32e45d2847f020a02ec0c9810d02fe01045fc8eed180612e4604816f01520a5405d80b7036a19ec28c850c997301840318bbb01d632e45e181cd1e3632ea65cc0b700463aa245ec47f00c63fc445e847b0a0223025dec16300c2018c5dd83b108b230145de8c0708ba0efc6048cb917f132ee01f8199021932e608280bb016e41ac3ec4bd7804e006c2788394977b058c0308bef02d230145e680d700c62eec0e380eb00ca2f5c5de81ed0de22f2e7658f96977b01840b180a90036064c0ce809517492ee60308bcb179e0ecc5e64bb780c2302c5ff83b318252ece5d383b317452ec65f183b317cd2eb63028e5c82c72edc5d6806102c641e45f748d980c601845dc83b31779058e5d68bb71762058c03088d917652f565ea83b317b132c6799806c976f32e41e08bb7197632c465e4cbb99720f0465d4cb9976e2eb45d88dcd02c632e265dcbad1f512ede1dd83b7175a2ec483b8cba975b2ec41d8802700362eb41ca844b21122edc1dd8cc4976f01841d8802700360e542258bb69f03405c660c3551f0241ea5d6cbad198242261d89087804e006c7a74bad975a32c60b18bb08ac717542b14bad9762018483a844b175a32c41dd8cb29987009c00d8cbf88920e525dacbb517de)) (q (ReplayFast.packedGroup 6 0x2fa60f18f9097bf072c77c4bdb839e3b12386c1cf0e192f660698e309477010451d480381a6200a1cbc40f072d158e31f85628d23034c34846e380f61b8a5ebc05d20152f5606781ec8f8f034c3e344698c7611a25e7c411201d2f2e0ee9010979300fc7d344c3884e130a5e3c6870c2509ae152826a8f83035c3e04bbf88161efa3dcc2a70f711ece01c87b2977b13c482147ed80aa1fb2357c1e10d5d0a560f0829484130c9c1044bb98d06398a5dbc5c91fa1088e2b6822282131a0c0844bb38236216a484c0431211133e0f084ce97630ad472742498ac209225d7c419056e030a5d6c5cb0b9220b25d4c21904a52e9e250842b0c292e9624e847a9747170c46b4b658562096251dc43f021d1ae635c80030022358a487c3bd1b2d242e10c8256920316ec2a548f98c5a0c3a471c6a300dd237601d8f0a91b73d840bb4249975e0922308c2170c212366471832d0662256a465c5c5147511a6241842308d11f363e68c5b1a2522f62788450916f039429047e987761fa2447c6510a6e15da42cc0e305bd1e5e42c8c130f2e306242cd08320d9211e1c18b64901b1e6c2fa4803878a107a3f8c0db1ef11fb614585590fb3086c11a47d78856135a3eac54300691f4e31b88f88f571a2430746af882a388234dc681064a199232fc4f30a331a1c83f44678076034403644458a5a3fb42ea88588447188c314822307430ac412a439780fa017c22d81d10d3635521aac8c1090623320b1c5c11c99009e0b18467072e0ec41dd8063004e006c1aa8f4f1a010e5e0b1846706aa42243eb435580c623641db83bb19ed08f60d68094847316ec2f942138cc216820b1c3b1047a009c00d821320c6084c11e8163092641d20b1c16308ce14641098239047a0d541d083b1017602dc013801b119a0e9423188eb08360e5c4778583116d0e861d8816900c22f3c66183a117ce300c60943a187620184606840b010201945ec80eb053a090c22c84631822419c8344355847a08e4109851902d2058c0758467020a0ec405d80a900ca0184013801b072a0e5c1f3843d08921294249865f17b22f3c0e3835517ce0e8414e80d5174e02540dd84d11822103c231844486ab006c1d8823d004e0e5c1098395094a124c32f85c9089208e428c80b900c20d543578ef5174d197e23380650cbd1abe00d83b1047a009c1cb80bb04260e5424984a5087a0f9c11c851902d2119c0b1806500c20e8432fc41b119a23bc1d288eb0b060ebe2f0857a874300fc25b80eb179e071c0ce810d0d8a1b3c36d876302fe30442688bc6852b13440c54243838e035435e423d88ce08e41218061047a2ec414e82130a3205a45dc80d5038e058c0758057074207cc14a83210fa90e860308239047a119c5d882130a3205a41a78bb8852b1bc43768ecb0e5e0e84099423d8472084c28c816908ce058c0308bb9038e0a5411e907b04f60d341488bb3007e0e7e0ce80c90d5d0a5623380610472058c28c8213176e180432f8411048605a45dc81c701d6006c14a8bfb01ae0e7c03f807b17be401c5d1439f8556015c79d429588ce018411c81630a32084c5db86010cbe104412185610cc20aec07583b106c63e041cf8583052a118c3b18e77075d0a5623383b30472084c0308c110a26201411c829506fa240232fcc15076630021cfc467047214641098243176e198415d8561101a242c14acee90f5a1c1c132424380ca01845ea423d817202a416e423988ce0eec1db81630076084c28c816901d60ec405d80b700ca197c12187d9019e08e411e8d9d1b26198414a806d1f0235ec3e98ba509261b1436787630a1e366a14ac3bb076e01946c983b1007603ac5f7423d80ae0e7c1dd80a9047a0a546e2829117790e7e0e380cf01d63d4c12e829d0d461a9c3678ec70f460e941d08fae847b071c06783b1076e0eec07580570cc242247c08dbb1ea6097414e86a30d4e1f3c76b86cf07421e8a11cc3b1076e0eec01d80eb00ca08e46408c63191e2e9433086cb0d523e047a98c6c84730eec1db83b100ca08e46ce90871b2508e60ce807b019e00ec07580570fda01b478781c7019e00ec07587ab0f4608f411c839f07423b0a3f6c19d007603ac78647d987620edc1dd8d61210e35ba121c16308ce1464109865f076e05a41d880270036090c65f8d608487084c1d88cc30426146423383b70776381c33080651b26071c0678163007603ac1d880bb00ae009c3ec84ef09ea0f9c25a8e0108b2020420583670f461af436886d90d261cec12183ae8fb3119c1db83bb02c602a400d8095190206743f8465f87760edc0b483b1017602dc01380230cbe13ac5eb84f30a26062c1f38d651c0a34e470084630972243a32fc4b1094a0ec41db83bb0cbe1f6483a8e0707623e023eccdc51c7236ea32fc4a507760edc1d8865f0fa7019412e8d9d1c72364a32fc4a507760edc1d8865f0fb2381a32fc0d1007601b43528eb30d4612641dd83b702d203ac1d8806500ae2e943e788031b2635941d0829d17e9084e0b180eb0a32119c08283b100ca018c0308213077a00ec1db83bb0cbe42146cc8e0317ae05bc3e98bcb1b851f4e05c8bac8f9b06740ca8c4e8dbf3fa4466465f82c6084c23383bb076e0ef408283b1210a380c32f8e3900c611ec05d80b70dbd197e233821307760ef41db8e03210a058c08283b10176) (ReplayFast.packedGroup 6 0x417c53c4d5da10e13cc6ae908b1669357627984dd1aba18c45618a27065e171443e50498b9a160c8244ebd817a3af284bc0af05b1421e10090858d123b8a81cc36900693ebe1b48c7f07cd3e66569848715bd3d664f1824116b93bee0758132836f06dc1008231009a1a2404b80df06b915561b783e6836f020c2aa81b71c9f13d4093845508ae18b4215842d085e0bdc7298e4f016e3aa26d8c8631fee3bea5f9cbf31b6209746c441b78b9a3f4c0db4edf81563eba46ec25d11b906de0db82310aaa173429c855d009a025c056853909de1734116867b04f217fc2d848d588c623526dec47f08f62cfa6aecbb3209d06de0db8231009a357465a4dbb867e299a6aec097015e0f9a65ac5390b9a42145db41b78aaa173429d855d036e13bc33d85ff1091218e173886290930f945db41b7836e2cfc2198b0b0462008404b80ab015e143459f847f1092413a0dbc033046200842e685550a7615740188d7b1212025c05680ab015e037406f827904aa3aa428685b11eba17fc33d81b71aba12d465a8f99096a05ba6aec36f1aba2b0c1a28a7905ce421c4244d5d9aba3b7c329904e9abb0b9c8274be797ce36ec1db8dbc9a6315847d04cb5996a34c45f98db11b12357481c8f58a12b394c83c9094a0231944836862e950340445405095822e0bda849c33b14bd424601d806ea11f171414449b9838e1af24d7c9b9135d42362e69083176d422e19d8af8a1132c7419d8ae095bb2b7419d8b128aab013c11882e10aa9421e18984b49fef194c60a45558462013c04185cd0ab2183430986770aaa3fdc1b4841720323bb405481271ca6061470250858b6a086c84145558ab21734118860d045a1554841c5b50bca09e2840c117006941e617482eb006941de3189046a0db0bb4836507583c605d2836c2ef006926e619f8345137136ae15c82549a8b36ac1948d4495032b2c1a28a80a0d7054c184506997ee36d4833c25d1b19418e329843505de18ba82fc3451585046627a8e35006a04642284fd389e63f4a0fbc1c1037e07dc754504f867e0cec5334ea58ca63a92531c33b14c52c2e59a8b15090e2c2a822c2030a41410e2438acea07336c41a78d5ca063034c35cc05f0d71405e32a862ea0230cfc19d8a6ea01f29cc1a28abc81ef03d407b862ea0171614324857c98ab077428741ff83fe31527fcc67703752e6e18f830a8e1b085c38648ff97363fe2048c1f90186024447f50018872135a7fac2b305bd3fa62de8eee883b1074732470b8e161bb251cc4f31f6528ce0f38528946328c42438483146528c651c848514613f9e582848516213f6e486816e9fa324340dd4fc5895e3f6a7dac2030a5112f625e87b69e4f3c9c1444ea78c921a0c2568ea69f5f02bc2884fa786fa1d727cfc4e516b53e5627a84509f231a24168835e9f13193c31787d58a821f526cacd9500693e0601982348d2b1a3c34a4f79886639ea7bac6a10cb93c2e12e8f0a9ec30cfc5504e8589663a127a9c7851fd90c9e2ca8326998b1a04326831919893d460288f409e770a1c793c7190f153c6e12085649e2b052c0a881ba8a131054284443b806610ea61ecc3d0aa10fe620d83f89e270ae435a4f11815e143a77dc4331ca53be616382c513913bd61648a209c0316fc2ea8e009dcb0b1c16289cc9db70c847724ecf858a17d2763c4330c5d3b1675987329d6f0c6474f44bd8eda12f2193c4b3064e39a2751c2c9134939be702804f037d399e1c7855c9cc70c7c3344e57858e17d2727c1691f69392e16382c5139d1f263bf87c89c730dec73f4e318f5a1e3c2b24e298b9a3f9a710c2b904a52d462728b509c0b06ec72b81be862705041894b5189c22d42700c2c51b390a061628280969b2a4c2438a88967f2cfc7028e00967f2d345b08485167d38162418487168938065a4848116d937ee0428f889bc707fc0e080db02dd376e31e863b14e9374e06080af05b937360868eb503d9370e02d8ece9b4f13d408e84a908ad31ee6f18dd307da31ea6cecfd91dd1366e2598e668ac714b47f687810f0e1f143c687ad0cfe158c22d8ea29b332aa419f8b2e9b2b19442a1862e9b2713ec5b6499396ee138c4c94b6989f62da26c8ce4b0cb135ee2e685370b0615726b7c64f0c5d358627489929ab312a42284d4989d2257a69ec4e9124134e6274898c9a2713b4215805500a2115267ec5c30efd1e2682787888c3f0e0c30f4cfb8d0216543354cf78f1a1e9267ac52d0c723932671cf110c250c3e328830e99af127c7a84cd18c6a3fd2662c5890cc9330e31c865a9983013404d4ca386de328a447c5830af618344478eaa997f120c5b44cbd9c8e0a1a65dc08d0f7a1d241ff4cb989ca13a44ba4cb1809a0252647c4e912f9321e274895a990b162c2bd4c818c3e411263fc4170c1d31ce327857698db39bc2a64c6b828e11ea631c6490b01318632785809177009c45d4885804e221262dc5bb208d31560fb80c2989f193c23a4c41888e30f63af878886e30dc41b4855c8f9719fc20ec41d0f95306e21a8034982f161429b8c168cff18fc2ea867e982f19242bb4c15886a18ba608d00117e53036343852491b7236c0ba4c0995ee3fb457a4c0786762bfa43ec77f10f9300e18d8308980318dc77747e7804e1f9a457c027115d23fe27988fe82fb0a7c0be4bf580aa3e525f7c0c91f3d)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac33d480b8b96202a687c6270c5615da628cd0f18a143a627584daa09702d40598089010e412a873c19703d9439676883aaa19f14dc86750e392be138c59350e189d2254286fc08701123d723cec6310f3943762dd85f49fe712547f950db8b76408a86cce430031435e10784b49cd713447354feb8b763faa79ccf39106d39e62968e78a1ab034c6b150d38b963c6e29f85b08c8b191478d50d184b22d9430544a38632128a867cf750b01026e07b80348097012c04d50cd883617e27fbcff700690d7620c835ca1970dec27285c1190142be2188554a1530164068829b0149373607581c71b99343602190ae9a1714fc8544c459a1a342c6224f4789ea1152691c5e11f4934360ce8c44995701fc03e8d2294fb2b1c1a28a7c849310441244ca7818e01c2652c63509ce1dfa623cc47033206546294c47988e06746864c5198a230ba650cf470bd9326e61a8ca1032e32aa64ccc99032e3292628cca7032e326a622cc51032a3112685c1991a1502de05b85f898cb097463250c981de04ca114c22904f1431e20a84d11dd941be3648110a0bb10547764221844215c412a5059853e3afa82ac56d0c5d084e2ac8212a08f00e4037503189e21294294500b80fe01f46215009881210446414fd58b963ef27e7c6830a513f0606b81ec931f250c4908241131d3dd611082b504a53c8e7a08dcb85ce0c5402882f687e70fcc1444db785663c8c285471b8b921c6a12cc2b904b1125e34184969aff41e401a811305ed35f621184831ee91b9e17386e69ab3048c25484529aab10541f3484b8baa235c3c1879b8f32212a2f9c41b06fa17cc3cd854e99d32bcc1a28aaa98ff0b9c18545798a7e15e2601cc7f0bc616ba5f5c23706152e961f284d491e710d423c48ef862a3a7a468c23111a123ae198877e90fb18c419884e910f9239e31884e9066a411a466c05520711b9e18b86e686cb120c1b2865c918315846ee48b583b2062244cc0d9054e100c03e86bb0dee0ca4137487583aa117477d4863881e3552426c40508be355241bc40b06ce0ea2414c0ed038a05fa402c1cb17a91f6e07c82948faf00ec7e0471b8a7216c236fc4ed0fad15a612085688d433ac4126467f867620da2fbc3db0b5d173e03280631805047627a811d1ab10d562968162864f0edc70342cb871638a205bcfd50cb5015e40280b711e6419402b8899067e213202bc057016e23cc0138327116909163508658816f009c45a8057016e164447385c1059633d447540b7859623ac31c90550f060b2c475805706aa02dc4738ba3105217dc27c841d0ba602ec83788988177173c34482d50c1502de1aa85390bee02ec05b850d08620914431884c8bef009c45a806317490d563ac8027116a015c2fb88e70a720d522fbc783059623ac2fb82cb11d614b401388b500c20f5c2a78383095223022fbc52d0f060dd42a74355919a38a41ba838b11820d54272905c85970b2c02b43658f4e1d6482e42cb804e22d42c582cb0bed08fe3288fce80af08fc33f806500ae4164479405786ca213402b88ee86cb08fc33f82cb80ca14fc7f3423f8cfe08fc2b782cb109a0c5c7e742cb91de19fc01388b50b1a23cc02bc6df11ce16ec11f85d30c7a196c3d6869f0bea0b2444c832111de08fc2e985bb0cb61eb434f85f30bea0afc16582bb0f4e1e0c01388b50cfe157c3ed806100ae1c6c2028feb0a9a0dd41b283d3075611fc76890090fa51b7e33f86df11e608fc2e988ef0cc208c441446df8a6e0194805467f847e02ec05c85ec847f08fc032806310ea0d14601884c8cc30b142df8d9c8bef2134122c34510e908fe11f8065218e14fc42686510b0108fe4778899059202a405c82df11d635f46bf823f048a23cc2cf86390762196c3d687a50d3e1f1403180610cfe17546e08ce917d617dc0e98463081e40c2122c2c91afa018c12284f90baa37046db8ce908c6198436f4d7f91d623bc44c82c9015202e416f80650baa35fa6bec0651b9636fc2b08d7ca18f0cfc44c50c587161362222c63f08891a462028690892f192c24b50a98b8e42a25e4c0c91791400627790009c831934720469980b61a62861c68b10610d2e0e4834a9edb0a2c7b6505b80b6416a860c1c71df5358e1e0803d00dd1e8e34883bb1cea1e8c00a80051ac542fe0238e9899fb18cc67e50bd8c661dfa169c2d3059e030a85dc4e10d2d125e24b86629c73139471c50b980a60e5285bc14505d60bda85ac4a511790d761599004842308441ae50b385160d727fbd06d1fed42c63128627020542be06d8096a15714ec1c4855c82fb032c0be50958c56188c1864fe78ca215f25a6cb4d1561046611881189d8f10cc1b94dfb8ca63b1a6aec233212921261738e7a836f3f9c2418487160d04664249087215635740938dfb215e42b40db81c1072208b484a8169023142be8568455085e394a856c389085a1152855c885004e0cfc5d98842a15317842d84c158c9e3052853ca1f067628ba850c4e516c140e60449038909314e42e6884910a232d2424c5390b9a357433d85ff0b62021c5db81b7045a09e405c80c110920f9c018811b03ed212685088491ca5429619f833b1405428e05380b305b1428608b8185037d40060c29000a12f030484b509f855e0acc2d8509d8a7217342f0909b9ffe16c284cc851176d422e1578278a0bf) (ReplayFast.packedGroup 6 0x116c27f85db096e3b541cb88cf1842064423d43d5985a30bc1b1840500be02241d8879d027e10541ea8c3b0f76308c698806101c63cb47988c25184e15840e490e5223d34c604483d5187630bc6168ba11a62157c89e4d31880a1e747d047bb985e1014616879d027e44340728ba11e5a34c461243d5882a30bc616813f0566446c1ea86010f76397461147bb827e1054159911b1742101402f879d0b56309c03f81c9054a1eea8a7c0cf00dd3c760eb8411054e01fc8a78f1d227b158489e4f1d80fe0a9c208805f0f3a1b0c39d872f0d460eec78e514f80be1e74361873b0e5e1a8c1dd855f1e3b3c743cf4ed58f3a017c8868f9b184630b40e583b31da90d1e15882dd04f610544838c311e3e1ccc37b828b184e0a9c3e3834704dd451e153826c920f157c483913da0363092483c55f0ac2241c61d505ba0b60ea289dc45f18dd3f1e09f82990542446c614413f827e30ba3ddced70d4e358a3cec0d301ae451a0e1c2a9184904fe619913b184a01740e180bf017a10143ce8c1f03be078c0ed8c21186e308c154807d01ae3b5c7688fc717420eec89485ef0f7604fc22d8c35229e30ec89e83ab06c630e41e48c2ca29f30cc7e38ba1077644ec612805d0f3a307c0ed8c2301ae10140ef8c2100fa070c1548ed70d4e3b442b0821380de00241d5413fa27630943ce8c1f0552070c0ef8c2100fa30cc0ed8c2301ae078c61b805d1f8e2e841dd91290bde101476b8ed1027e084c2b0914f1875084e1d58363185630e41098c2ca29f30cc3ce8c1f03b6308c06b81df184201f40e1913b184a017415481e3186e3f1c5d083bb225217bc05f80bd227b157c2f647bba27630943ce8c1f0552070c0ef8c2100fa30cc0ed8c2301ae078c61b805d1f8e2e841dd91290bde101476b8ed1017e02f43dd4fc78f3a307c7e38157027d445e1d98f64827f30cc3ce8c1f03b6078c61b8c350a420ee422d813f16893f1e61984050f3a307c0ef8c2100fa070c89d8c2500ba076c61180d705523b5c76881e3186e02fc05e83b1225217bc8a78c3508b61eee1d68bcf0abe445a3cecc33080a44ec61281c30f76308c06b879d08c630dc0f08c211f8e0aa417d913ca29f0f3c61c479d98661eec611840501ae1e8c5d0879d22111eee61984052276309488681d903ba2e846108c3701a6118c3dd479d9866101489d8c2508be1e74611910d03b22e8461080d30f751e7622f8c330772101489d8c2500ba070c06b914f0db23b2c39d87550ed61bc41d48bcf21f212242458fc103e600442de84e5066a3b5c14e879ca29f44ec61282fb21f545362b78ba0a29716ac618514981aa03448a3cc23221a2e828a2c67d1875450e22f8c2ea2831b6439d83aca25744ac12a513f882230ba89ec07d0d3144ee05e913990b62ea289bc28b05b944d617c8252a267117c0988c35038e05a46115131882a30da897c36301ae101402f874f0eaa3b441d5855f203e309c03f82a703921b0a394c55f18660ad4613807f056230a415c8c3b00b60a6406c84090be21b0c39485de8dfb074c02d82fb001e3b5c09b86fb00260932007c00d001e1bf2393c34f0e5e1bb4360872705f20c047ad8c1f18421a640f580e9224544b622c8463220544ae2b88c38a253101c72c5127811230c461c8c331fba30ba892c55f0bda180461c511b80c2038c06150ff986e43fc22d911b1869448e0c98188a1ff30dc87f8731223203141d48011001230ac03783010d4e2f5c612512183920a7c397511f80fe0a9476b511d82a230aa88dc159185544666198405185d441e6158301184939f61b58e7c9fbb444c06b805f080602047ee8c290442441c0e48ed69fbb3e6c7ee51178bda30ea883d107038e15bc60f51078442017c040840301ae1cbc3a683671da20eac2af910701ae30d487c8fdd0bde17c41e68fc51876445605680af0bd9088614c829b053a0a846138c25044230ea889c3b9221144460a98c34a207051460f4e5d9cba30aa80ac35318551e461dd83b91742059c61a477d8ea6309410c80d90f223b443be841100be440c2af901f184e40540e98c1f04ae443e1808c2aa207440c3cf502f855e40ba886c1651855442e61987538556158420880d90be209245d08c2b02d630d487c87530efa177a884cc35220f05ac615424981b20aac12e83bb049144160e78c20a2070d9c6188363185a0d8461c867d186e41742668bf4a203407c61350ff985642960aa815917420ef461a4c978392325a839c0cf192f05446114c0f8cfa30da2b7c155185515ae2b7856a97fb303c8398bfc981f0ecc1db8c0e988b311464b4a7d94fa29ec1a28ac494fb0cfc19d8a6894d729f419f8a6aa0bf42945028345141d413e827905e83d7033c0f550fd827e05ca87dc1c708be04d287cc4050772107a78cc0550735352e06983c5083e3c6403745798bc215e2637c6bd20b6319600a83a8975731bc6328baa898f0784263818c97a3352c5e850f78a1a40840615093867e424a87ac5c5050d43ce7ff85b4a1e3067c40d49bb867626ea877c333066a24a2535c33b14d52ffe1dd83b317fd3f160248076898b131482e4d6f885235ba435c33b10d51c5e27982031f890a1638b8284a1db02240438f369937108c24184428e3f1a1c38f47cd8f9a326a7efc4f109423f7a7a6c4a11179210604180871e9920ee420883aa1d7)) (q (ReplayFast.packedGroup 6 0xb7612380c118723dec16e8c3b1866425c2b783d5184915be0978ba1055630ac1a98c2303921f1c6188415181d0f5680d8eab0b063c8a1cbc6011fe9091e1238c2518720f54300839687ab091c6128c3907aa3dec1cb43d5985e091c6128c3304f6101448383d50516309a1eacc370f3a04bc5d0805900fe0a8c10b81d71dc10e5e61d8561185d091e2af901a825f04bc61c422185423b5a0f5d131186104be617812f185208842b78c1f18664434611879d221201c620281c70772117c038801118dd01c61dc8070825f44346119127025e30ec0f58c2a825f30cc8868c23027e04bc6178fdd186107ae7cd8c2d221a308c893839702d6091c6178c33186a0efc22c84090f3a4434611856f183e071c7ee836320b607ac23d43979f3630b4619910d184630bc1cb8fdd186e0f5461842479f3630b42b78c1f02d630d48a18c33186a0efc8868c2308121e742b78c1f038e2d142908c2f1fba0d8c82d81eb986210547e3412f882e0acc88d4071838e117c82d4037880a0ecc7664007985e309414e805f0f3a1004057800f027e1d4c61d8417083230c461b808106ce444c01b86c10e5e3b5c75886a31da230e41d4912d08b60be461a80071f162e8201bc1cb03aa308c60f910d00e22e840978836804730ac0118c29048e30ca011c2a500fe072406782f900ca0164007813f18561c9c10c81eb006e01bc35e8c2d00aa008a01bc065001e00dc01e8c2d004740e401141eb869e07aa35ec3b7185d07ae007813f0d461aa439286f31eb607ac8918c2086bb0d745b243df97d230da1aecc33060330ac123c2f906023b5460f4181986a0ef44858301183e117c0e98c6e826f07247a24101857215c446340fd857215c4809407188b64442011cc31081630ba007c031185e01c4610800f0802103c2058101186d003e619800f01fa308a007c02322a230bc88687911742003c097c73b0d5a01ca007cc2f0f22060461d800f186e04bc20c8071184200c441b8101826e30c2011c18118760404612800f186e008c01480fd184644341ae8ba104ba30a207ec1811876091c8a8812f01fa307c89580e91371060609780fd183e04046129151225630bc2b086fc825f454461780fd183e117c61a8459020230940078c3700e230840748181038e04bc611910d0a2e0f7c5d08271187630c42b0836718661e7c39b8e75226630aa0c0c0fd183e11640808c2505f6060407e8c1f225603a434c800f186e01c46108023005204fc0408c31082a134476f80c28303003c61b8071184204fc0608181010230c421ac4d10a21060607e8181183d0406080800f186e0ad4613807f22560ac4614914901fa307c02d81d30d861cfc21a80c101d204fc79a86bc886b01c46108c2f096e13445df8c30820301c461081010062007c0118029005e094c12a90110ada30e21efc419179509c620a8e6a84b7105409bc4d107cd003e8a88c2f01d203f460f800f03aa118c8958137048e4512007c00f184a0be407e8c1f03aa00bc12b872904a5003e07e8c1f05f630bc12d8c3b0ac203f460f81d508c644ac0749151001e04da12dc0fd183e07546178463225603a48a886bd048f01fc040914b184d05e620788d480e301c461280fd183e073403e8c2f225603a48a88c33080a0bec34c41519e3e30c2038c02f00e205448a483a1185105460bc807104b600bc0a8824684b730bc07e8023005200bc09f84010822103c61d8c370572096c06182ef020610e421a8ede80e3454461c856d0ae201c46178c3b0822091e07e8c1f00fa07340c0c0e922561a62038cc2f1876104407e8c1f039a01f402d912b01d200c401782f904e230a48a482531eea1aec0608c270dba0ca40c084b71e09001e0388007048d09c6158802f2269054617c825681fb30bc1ef80fd18760acc61482b9184a09c48a4870d185605545d090a502a201cc61186a9069e1bcc0f9427184ba453207ec27107be03f461482b1184a017407c8c210e1a01f4895913f0d7615bc6159073174109c607c8c2107be03f461482af184e0ca41588c25042e44ac37b827081fb1efc612802f01f603f461c8c2b0602095c2b990548f7f442c617470d81f244121efd12f184a017407c8c2100fa44ac0e7913d22a20f7c2008419082e1b0c6178c3718621cfc25c87be87bf44f48a880f9184244bc612911907be454c61843dfa27a4554617915101f2308403e912b039e44bc612805d01f603f488c86c30e7e0d9c02e813f07be12dc8ab862f0b521c328abc4730a21455689e915101f2308403e912b039e44bc612805d22321b0c39f8c3722aa30c425c83df06ce30ba8aacc2122a701742d5870d8e1a309a89ed13d22a31e74619513d987644fc6178c2b225e30942b0805d01f2308403e912b039e3b5c3538ed102aa42941098ba0a25f443c0178252a25744ac1568c3aa2270eec8898ba0a257070c14c802f225544060e591289dab074c02d879d1daa44bc35186a70e621b3c0988015185e10143cf911f0abe4402897c79d21cb01bc1dd8c2e9dab074c004800502621b6480d873b0abe1e7c6174e5d88120ab476b4d3180ba309c03f86a30e5e233e61587bb83a6325c60f477b882215841d54397985e0ec41cb8561184a44bc1e7c5d50f810e5e0e581e709f230bc1b1840507621e7409f83ab0e6e3b443bd874f0f8230e41e78c350a42) (ReplayFast.packedGroup 6 0x284037480d887e04423fac3c3100a3b748a747ed9f823ad478447cf81da1f5a369c051009a06fa135c2170da609aa3abc6870642083c3ab47bf8b961fd23ddc2e7109236523dcc6810449062e079818a8f3b35a41f68c5883b303cc0ec818a8f2310e421b8e528efb1a1c7dd4753a0f218ba39fc49d08f11ca62c085d30fa51c9e5318a748e4b17142e08a488e1b105c77646fd9b22154236bc02f003e08d2360c5bf0baa20345d146bd9e4e15322d6c5c71a4616b468546078966193433445df8cb63bfc13045d18bca3d8a2a7c3830a9d15de2a085768b6f13a42de869686270b9c189457f9b4a0ca469a456f85ce14dc6d8450985ce0c541ac835b203a0c2a220c20d0a4d0f7e19a832d129d0e5e273896a86bb022420a9002868f19d41ac43078ca20c32181c1e10a110c06312862d06190bfe6d585b085bb0b541ac42b589263f5a158c3370b8a32ea138c3370b8a02342748cbc848f174c38d4107820e0cfc1a282468177162c05d4249868a2b7a123c6271db62b0a110c625024e3d1c0f5c3750aa1041e328810715563ba43d387590c9e2a6c0f58a93090608820f5c62503d60dd45f041eb8ca2041c5558ee90f4e1e0c2e08550820f19240838119048e17441248f8703d61a32124c1070ca22a243278ee90f4e1d6454d8e391525091e3288649020e046477487ad0d3e282455785bf1512106c2fc82c51369041e77487a70eb219443278a9b0c4618942c3810715260e2c5f041078846120c31884e508820dd41c18aab0aba16e42e8810714120cbc53342239ff20d7a110c423070613942204213866633f20f5c6271db5070e00f81171c09060631586230615054620381d70e5d04be06a8220804b19dc0e0402381ae3e0a00dc2b11d5623bc16c400f809e40e2003c5ed082e16d2002c005038600140978ba1053e30a461983011d55001688c801b183e001c062812f174201640e9800f185230cc0128c2505f6001461c400f801e04bc5d0815104ba008c10c8c2482a3001c062812f1742006c60f81d3004a15fc6124025801e009209fc0ad04a5008e00380ad025e2e8412e82531849003e011800f1849040628b8270801f003c03e8c21010230c403f8c27000e02bc61c901f185615b432882ff0c5e134c2aa400f8036307c0e98007018a02b40978ba100b23b5c7688c33001e30b48098c2f0abe00da007c0070152029c0078c2b05fe0c0c10c8e7c80470be400d8c1f03a6001c062812f174201642bf825d187230a4619800580461cbc34c86a3000a4392011c0071866006c60f80c5025e2e8403f800d184e04c43f68e75185a1aa46b1401b8046050400d81011849006e617813f0e62001c00d80e5184630cc0118459018a04bc5d0800f077610145e78837187630c42d58c2705461ae40e58c9707bd04fe0118007025e2e8400d813f184a0d7432786a31866031405480a7001e358c6168eab04320c1c73e413f8d46001c00d8c3300461164062812f174230e46158159186a0f146b18c2d0fda309c1518c2f080a1eec35c401b825e006c003410180460504012c007015a2ea2011c00f027e05148838023185230bc007813f028a001c06280af025e2e8412e8c3301ce0eec10680730d46143c87f4023800e30bc007813f028a446417c80af015a008c61280250ac2449461d4025800e03140978ba101ca308c0e480591f4230b461c87ed03d6309a011c00f027e443c0a2401ba23a039a003cc2f1866006c0118c25053a04bc5d0825d229204fc12480070776101461d8025184e021c15b80c300c6307c0e987cf00b21b5a012c023184a01fc202812f17420eec00d829d04ba452402c88cf0dad008e00d812f1742009414c82b9187630cc20485f1185e1df4011855f0bbd008e0978ba1003645240128299057230ec15a8c27186630bc204807f1216008c6118c2b02d20602012cc331872006c0978ba1185e1014809855f0ae230ec15085f10efa177a00dcc2902a230bc123813f1866006c6188025184e021c7988f2d184a018c60f812f1742074c15487c6804b30bc123812f174230cc00d8c3102020094612410184ce006c0a88c39027e088c08085b6804b0a8c46787c6803730bc6198405025e2e841dd879d02a2091c61c8059001e04fc0448f2d184a006c0128213184e0e5c6158c3b0f76447c76886fb075a1ee422c82f905f6440a109c13f20f63cc2012c151027e02247968c25185e091c0128c3b0566030c0318c1f042616ac6134213880a04bc5d0879d00b230ac3dd82fb03d7447c37d8610804b10140978ba107761e741238059055630ac1a98c23039200946138d31223e3b441094025855e44da00dc151027e02247968c25185e091c61c8601185607ac16a82d1004a006c0318235183e0bec447831510ad07ae61c8601187630cc30286070cf604bc5d0902f184e3c7461b84050f3a091c2628fa1185905466178247187204bc5d080c1080205441cb82df187630cc2f781eb1862105461b8f1d205e309a0f5c12f17420eec3ce8e5b1e3d054616e8401048e04bc5d08347184a405461180cf186607ac61d8419082e054461b8c311da202045eb41eb825e2e841558c2b0516309c3dd8f1d0f8e07aa0a8c12f1742105c0a88c32868f0b7416a8c39203615c461d834718650f562ac8392868f04bc5d08347186e3c7461383011ee9))) (q (q (ReplayFast.packedGroup 6 0x17c28084d10a0643dc6f08299010220dc2058ed11a1a3b5c14880d51b5d01b617b82eb043a01046ad8e9f032632cc5f8803b019e0724036825d19da1b1c291819109de0704026837720f2020c0d8819117d237a44868dd7081e11646ad8bf1019e060c23688cd07c2373c06183b705321ae212ec1c901d6042c75c86c5069e1b3c6d78f971d56361a036ccb317e200ec031802704b90106020806c86ef32cc05680df01ba036c6d78d5b17e200ec1bb81931d3e0bdc31686270d6a3c2c6c3437781ba356c65980db17e200ec06f8daf018a119c6768e3d1a5e03b40ca81c506ed119e06e8d5b1966036c5f8803b01be36bc06280ab038e32cc07582f71f3a34bc0ca8377869e3ae212ecbf1032601b412e80cf1ab506fe06d8f8b1bd5043e0c987f0811f1fc423f812b0fed010665981931d3e0bdc0a78ced02ce03ac6f3804118ee043c01f827b02161b1436486cf0d62023c04f8efb08be375a020c1671bce053c67680eb00b6038453683b105d60874023819300c2020c0d680351a5e0d84686828f1b4601046e788cd1bc2375c22f88371cee2fe2020c07d008228ec36286db0d1e0ddc10b8d8680db2fc40368cb300760bdc175821d1d3e064c03186c7121a06b40a9845918ee379c8068d630d461a943988eb3101a373c46681bf1bc101b66598bf100763a7c0c98ced01d601b40858d2f0d8a1b3c36d83771e0e361a1bbcf751ede368a036ccb30076064c075810b0d961aa436486b10d8a016417b8e9f035a31dc03d80c71ac6023c13d806d08ce36bc6e78fff1d560ddc6d190351b0d1b1e74f852300c632cc69780ed00fa00ec02c82f705d608740c9810b0d8a1b1c06280c701a231dc6d7804d0522006c7ff80351b0e368c1b090348d8f32cc01d81931a5e03b408586cb0d520bdc03780691f52119e10e8055046a15646f5425d97e232cc67680eb0d8d06fe41b8dd6821f0bdc175810f037e09746598c77007e0874315819301d6119c6ad81c10192071c277806d1d723ee46d7834d1d79119e042804700c2064c11a838f040238a403682db1b5d06fe0878c7705ee087465981b9037e053c33c867719da011c0c98235040201b46d78e8705b61644671410f98ee064c6598467021e06e40a78cec88cf31dc6598193021e0976676814f02233d9c0c8410f9cc236bc036c0eb019600fc08586c50d921b3c358808f04fa368c5d88f971b0d01a674f82f705d60ec4034843d046232cc0878bf102ae379c21f806c821f0bdc74f82eb076201a421e82311bae0edc036c3931b9d01a6659827b076209745f8803b00d20444087819301d603b46768e3d1a5d01a613d83b104ba2fc401d86c90d961ac4354806d1ab601a463b80c7011e064c0cc88b51a5d01a613d83b104ba2fc414782911b4636bc034846680db1b2c35486c90d6209ec1d8825d17e200ec0678bc900da31dc14782911b4601a46d7425d9212391c63b8d5b1792067401f906f0d6101a6034825d1bd6361c12c8ded1bae0ef42088de716ca073c0eb81d31a5e37a4676847112192d960688059053630d45b286cb0026043a735c07f05363b5a733c6790cea3ed235ec3330b860b0c35e4a558b82171452a4e5b8c021c6a42ac52d10a9395e31985bb11d5136e26d87a69c8f03845364e39882e0f9a23cc65308f138762f58fa49a8b16646a24479860211e249cc93906760d1449d46158852185226dc75911390bbe2748990855318ac1778e66854b0aa41528d7688ef10c41fe8e3d08ed135626a84da9c2b03fc0c74db186762b3a090c115024200d25fdc1c517f5366e2df8e568c3f170430f473f8c9e1cfa3fac03d0fe901c606b80709b2b035c87c4c3580fe42a2601c5c7180505f60e7817c984f12a461a46078d0a309a18fc31f0c0d364620291168aef193c2bb4d69851e3a526b1c0c7208d329e01c8ca690c7116c4314829832a20a2247c48f1fc507660d581d89a6317247bf4d238b8e348a66bc07b201506460ef8190997b018485f4cbb82d241aa64bc5c721050d2e06a834a980b03747d5423d81ba08f2181c4d106052ff60288e9897f703248734bf9839a432247cc62511f12abe5578bfd077a0ee41da8bfa955f385455783c3077e3012557cdf9078a2fe215ac123056912462e0877e844b124455782249877192c24886628c8f191c1d2852d0482159a61cc58f1c39305e3248c171f2630de15c8ba8902f163440b4c3582420e342294c338d02335a618c1190b3915a632383a50ad130be31a8fc2889f0e1422744bd89c605ec25e4c2d9fb2196a615c4f31d05187e272861e985316fc6004c278c923a22322c5d50a5a1912612c3370b7e1a5a611c3350d2d30861208d96983f121c8654c0f8b1a366a16ec68905b90a062df828097c30c5c6bf8bd7823e3a7a5e7c337011a13a472382888d830b143604bbf8c6618d45a04ba18b6a16bc15b85ec96cb01fc7704aaf88523f5c0a5847895370b9c6d84a75823605da4dcc241088925ae7a88e9e924b0c7c24f902a920f3d5479b48d58d123eea122c4230c7609123d1c4050f45233e0e381ec8bfb180c2fe867a84b315c412c48c7918e249c1968924918f0ccc1978948911f0cdc19a8a2690af0cdc1988a1e89ab06240c781e109a91d9e0298f5e8147037404c40a189121d943b387310de20ea405180a103d91cce39986a50752) (ReplayFast.packedGroup 6 0x119c23c86c30d321cec00a83ab1a760fac624447980f60204625446780fa370a04dc2b904322304179856d0ae6026a201c40318ae026e044862f06de026a201c3eb07d2314a1fec3fd1aca35b4317834b0f390ff60e383fd190640246468c8b08be252431780ef099e31321fec1c700f603241fe8e031bf2104489d43fd80f60fb42338e171c1e18bc1a5c4cd082a15520dcc8c111320ae40ad8155060e0ec40dc85730ada15c408d82f30fe20d2c7178e2d1c3635c47048c910c5e117c0e3836301920fb482d8e27080213342aa434b86960ff40388e0d07e232521fecdff07e232221a5cd6707e231720dcc2b902be22640ad815502560c1c02382190742242c80f82551b5602cc05e80c1060211e46f6834b1be6036417c815f07fa06e40798ea909a235d40388e228373036409581b9080624342028dde921b016c34c8ed701de3b2c6a090fb1a29100e03f807d1a490ff60af812b212a0be40308373080600d407480f303720ff434c850f12190d2e1a58dc88317021472286b90315272e06b8d50935b021435c818e92934504099490d80fe01f4690412f80b6104422f8f65025e35920dfcd29037e3422460c30711320f4245ac73b10c522660b082b8875b10441d642b985722302406c2c30592296a3fbc6330c6a2d8a2efc8491ee9165e25084f108ad15de0aa812b109115d671a845488cf0d8c44c42b9860e119c15c816b07a1119e42d859686db37ec7fb434b88ce355a0bcc07d02f10ae602382b90b0e3d042b885de8573086445a41558432011c030834b06da05240aa87f705ee03ec17382530a4635fc05e82b90aee05121b6c34b043220341b683a11216407c12a8dab017a24340ad815f17660fec679835719ba33342ba8329158e1754564490d86da230642d890a8aeb334c1a78ce686db0d2c2ba88c102ca056c1b648c184320c1c1a588491d56094c14c8f750aea157c1d88cd30392339c68380d519f233fc66e836300fe226602f84111da515d615c85750d962ea2406c34b043220340b0816b113222d617b885b1c42343a44cc219074236ac30648498ca21b2a406c34b060e0f423fbc90b0f6b052442d434b8696242c42d82190696095414c8dab203e0e841d8815b0292057c6758ccf00be1fdc3da8d0319ca336c20880d500fe072482c47f7869e33823dac40500be035c0e481f30dda1bd4397875500fe0e7420f85d519bd1a3e044850517c10d2e2cb868f062e15cc1a546cb862e0d2a2cbc0470b0e3d042b885968d8f38d46ac46b98c5e1a5621c86948d631cfc2198c1a8d2b10dc01a468f808e161c7a085710292177e42d85979eea434a282c36f10910c1e1e6830688db0c841ab4403880a10242018e1288cf01c46e043fd8a4e43a428843b7940226b416389d686db343c17b4307860e011c1db836d1eea242c38d83e1a1a63d021dbc2b922710dde2048f2e86db216c183c11306ee0c1c0af83e102560d2e173830c860f0ddc023831f02be018410c88cd06da0f840e3805b05f20f2c3138651060e407c12a8dab016602f414c860d071e3d0413d811b0fe20fec6f58cd7076e0ff420280711a8a0d2a1fece251b52384444c8d3e876f0edc6df43e182920bd4678437786da056c1e583b1043208dc03380611eea3aac129890b029238ec14c82b902be0d5c607873f06ee341c6808cff19ce337420480d70be2017c0e4807f1cb10dde6ee83b706ee117c6f843b79b8a01c46e34377869e272c5928ddb0bbd0db60ad815f1abd0c1e80d8149060d0a8e29c8e1d174109ae10680e6842f085c151826c84bb172c2a382750b6106fe0388d2a8373074c0e781c9199106c60438bae830711745fc413f827e01da04dc061008a026a085c1870a0a0ff2036c4e909ca25a2034c5971be101766fb88c11b1901062728c8e803732cc020801b1c7a34bc0318e9f05ee148c10e82eb00d236bc76c8fff1d5631dc6d18d87007e066410b805d00da0d8401a80551b9e0d8c6eb408f817a02ac0ed8f851d7901b6076807d0d2901a66598041003638f469780ed00fa0a7c0e78069011e31dc01f8199019605f46d18bb11ffa361c15b805d1bda042c362872f0822375a034c041003632cc0348e3d1a5e073c15d80ed00da2fc40a78d5b06ae065406a834f12923ae4194803f1b460a3c63b406d81da00ec06887b500de356c3528eb3021606640498c7680370104036801b01270374658401b996631dc01f806d19da03ac020801b04f60bdc17588b51a5e06640498daf01960db2049c06d0082006c17b82eb116a34bc74f827b19da0a2c7558da304d6361a00dccb318ee00fc0368ced01d601040498daf01ca006c6c38f970da23acc0c1810a812732cc63b803f19da024c5d88ffd1b0e02f417d81b11a5e06640758f0f1d9106c60208f9d05ed024e63b8cb300da01046d180930307066469788b501fe0bda049c27d019632cc01f8ced01d60db2047c041009a0ddc049406d996633b46ad80411d3e01b463b808f1bce06fc0b6406d807e06740d840419966064c74f80411ab6060c676806d18ee00fc0d8c0c904b901b60c1806d008206fc0b841838082060c088c1110371060e0208d5b03920bdc036862d0c4e3a7c1bb890902ae060c69781bb0cee13cc1ad8d0d051e0a446d18daf06520d3c5614183876201840c881df121a06c422c8dd708ea)) (q (ReplayFast.packedGroup 6 0x41e23a0c02720d902460138090871f009c1c746fd804e3cc236cc02720091b1e0138fac83f3009c0fc42d1804e0b42361c0271cd91ad601387c28d33009c729467f804e3952061c027018500d601380348cc7009c71a4625a1de256419b8a208c3319c41c185df0c2e18643c489008be7334430c90228bbf187c7df45cf9f322b621cbc4df072d15de06c8ec2887700bc21d45758b7a17045a54573804e1a545d280348ac7009c7aa424787062c12092c267048d018e2e3860e80bb009c092908080af1a1c304402780ba009c191802700c6015a291c423185d0e8625783d281731a243a240618b8242ea013c0611176015c013806100ba083c45785230171009e030805d004e0e842e78842874301741a283a080c3018402b41f58b9616c20f7c1f5013e07ba030c0610a470c8402e4061895e0182031c4b100c301740318061041e05d2267c2c921b91336275877c88cf13b47e64457880a0ea2122c12704a90176122831700b90ebe31e8eee868f13a460042b98b7a3002149c5c11cf10916819805d80ba0cfc33f423f839607b205ccbc3020a009c031806102ea046c23f84990fce22cc27382448153139c1b240658c92199a02ec885047e228c1a388ab0c7201741498599114e1ffc05c80a905be0ae40328231103a16fc1628dad1af215846164347852601743ff823f1146229c8328593107a26e444f429380ba0ae405c80a900ca01843ff82df20d108fe15c823f0525017602e88a300ca22142c583ae80bb221402e8591113e10441a344558d0e183a208c63906a9017615c841100ca0172208c34700c60ae40328309107a174c31c8885082216443ff889f0482330c2968e308823018c15c8065061220f442287fe87c313c428f4347910a22ac15c85951772015a183c12310250ae618b8293907a0d144324229865e0cc449b42098526104474682eb0c5a0ae409183210412115402a8035215a3e32104c20905260c1c746862d0c4e18ac15c867909da11242ae8235004208a41f38417018209e42d8432787c2304c1938e1884130a4c18384a902463a34316862704120bac315832105720d1c22b908b119a115433c867706b6082c7bd85b088af0ae409183211d3e3a34316862704120c1c25483471de21044175862b08ae16842ce86010b01115e2ac83731ca50d1e7a5835908aa1a242ac85a085270d1c746862b08ae0a4c84d434786423a3431584110246115c17582b9045e3d2c1a38575119a16ba22bc12306423a7c746862704120c1c25484110462115c24d890b08ce133405580af04163e4465044cd88ce048c1908e9f1d1a18b43138209060e12a41188457092642d453685d30936242c31382dd1942105c7b69069099a28044ff89fd13be16f429685f2899b27a44fb89f30ac627d2233c12308220ae41178321015a0b3c15b846706ae0d1c14b857504023eaa24dc62b0c4e18b42be8f131a1d115e16e85a088230c1c2548e8d0c4e0824315862d02460c8474f80b300321ad424d82311c86100e2d0857c860f3a3431586270c5a048c1908e9f1d1e114c22886790cee100c18380870166148c00c84110d6a126c0b98f9b0af9100e0308bcc860f048c746862d08a6015422883211d1e0bac7f8818f0742189c10482b9060e00d41c4840308ad129e02a8f8c88f30cbc198892888cf0acc7a542298b5e16d415b822888af19dc2d083591ffe15fa208c35f180a0a5a201c05505ba08d21d0c32121860e821fec37d0df90f863f48bff18150e8615c83a106ea048c1908e8d05d6015c74f886900aa00d41c48af30b82189c1048af9075715443c387ad1dd10e861908e8d0c5a048c02b8e9f10d2299c313820915f20c1c569863d08a611fc1d0823115e60df42e086fc87430c8402b81231d1a18b474f8a670c4e082457c8869060e2b4c1d0857508a63d1c4a8847f09ba18f450b85c5066e408a1d0c233045e01540268af3142e3d1c1be8951011a31c2183cc271afe0e1436342b985d23a32134c5930716129c33186750cee1d0212ac4f508ad074e3118625094e3a020dfc5bd04d106e61a28a08808b011403b417d82fa06640cb8ca882fb00140ca8c5882bf260c27d898082ab065c0be413f896a2cfc6f8412f98fa06746af405b969a0cfc58540118432011c008813f00ee02b4809805b1091026e7058e1f076638aa02dc047002208643da813e8023004414c90130aee2ea2008c155025600442ef901e8023230402380110b0e15c41f0401182aa026c0ea82b902be22640ad8307076208641d0890b04aa36ac17c80bd07fa04bc203805b08c6004409a80d901ae1b646a988b51a9d016e02d80d91395016e20381d500b6119c6a081bf1a3a17c403f9128825f37b46d78dd7082607542318011026a027406a86d91d9635ac39d812e81370ae40af889902b605541d882190372026c1d0890b203e09541d581d31b5e03546ad43fd82360fea0e9c1d31bae379c208845f002331bc008905a8757074c0af815b0756036406b8d4c8757056c05e83b10236102417c846700b61fc41fd8cd7037e1cbc2f88f3c8137230415c8047043201842b9856d0226046c17989ad0372011c1d8830702aa0ae40ad88991182157c2b9856d0432046c17987f107fa10240958403038e026c06b815f00c20eac17c8253016602f406086b10d72144463d43ab80b6) (ReplayFast.packedGroup 6 0x462123c37d048d30ae27484e112b924f6615832d127930be10184f302363e8c61781ba894b13c409182031fa21292617cd0d1fb526365b884e313192b6e566848515b5241e069806e89bf137c4ae44a589e6080c25282551bc6241a1c2c59704560e12615cba9144d14662758518984f164408c4c1b8b8a13942f9c37b0be5304e19a83331255248e19a833312450dde06c837697d3035c5f447a3819e1e8a605d0411c9d2ffe3458c2a96cb41045b241d38b26074a3fbc6310fed08963258224856313a415845858b0a305a5fec0d52241008e0e5802297d3072c0f84a139426288c1978abc94270ccc1968a1297c324ec19b8a04979f288c19b895a979b0cfc5304bbd8c9e18ac2c04ba5870a2ef24a9cba5067e35221c6c38d09ce137c4a0438d9522138c49f4385871a0e1409086631e9924c64988953066e2862498c32f066224c24b0c96112a60cd456249e386620cdc50e4961865a0cc44b04431892a10c225ec4e513c50b8614882e0884f109c27d84bc969b13a45a64bc38d163bca218c4310a02313a4c0c4e913012efe27484e1123d25e62728978930313944c0497b89ca25ea31dc63b0c7a2a725a9c17701e205d24bdc4e912f5113e33184a908a212a42278120968713942708b5292032d0c480497789ca25da5a5ccbf16b50ba631582e905d62d1e1c78e2892ef13a44bb497989d225e251dca3b169625824aac95512660cc450d4955866e0cbc4aa4913968e24641998912975f2ebc499833312c52ebe19a833714552ea61978ac294bb1394549405d80ba1e2417b4a0394ba0ccc1968a0294bb29741978a04974b13a44a14ba189ca321a48ec4e512392da6274896087230e441c4803496cb13d409390ad08a210bc34c419b8cae066a5b1c4e909c226225a6c4e113092d2e19b8a2895932b24196833314392b26516832f15912d1e19b8335133d2d1627584d496870cb41998a1885a31a241ac835b03f60b425a0c0f1212908461698210967b013402881c0964b17145164ad589ca2d72567c4e516bd20c633a831b10612476274891c958f08b41198a9b8cc63562547c53920c52a362e28a2285ff407c17f4a8b8716369a544c5e31dd92a1e09e830892531714494429799620a5a542c209096929c6116886494bf0c5c0b94a3b86660cd44984a0f80220f5a480ca29065e2b12463c8c712020cc419b8a0e940300cc010823493972da45b849c386b63c8c4dcc147061126b61738ef6930313844b9496f81563c424b4c5c70bc218224a5c42b0c5d24f61998a16921b3d4417b49079f8a05ba480c335118d2336079818e91770cec4e148b38b8a2f3a457c10510b5110676f8440913b09447f347bb8d2a1eea30ac6b510b5173e19a8ca4886710cc421448d9176066e4538209033511e62468614833722cc0cd88a7115e227423c83450b9d1d5e2758fb28b9f2b5456685cf09ce170460083370eae284223cc96912de252c4b684e50b8230043ab8478913b22cc1a2819b115e229c459889d0cba1e9c56a8acd09ce2334508875715a5233619b8cfc913b18f444e48b3914e22bc5458209127a2a0c27388b31183170460048af91820d144578ad2918322bc54448bd865e33f2457c8a709e623540cd461f87ca16ba30ccb4709f62d122bacf750af5066e0cd8209114d088e3459052833722ec1118619033615d445e861f0336088c30c8575117a120c1a2847f169a2a1427588ae917b11fc5668f99090613ac56788af8a0211da2bacbbf115e19743d38575117a2d0c4b485bb00da23aa2bacb4112de15d465248af95aa2b3456b894b0b76139c83b4223833613bc111847f114e080408d8321038224240bb4223844622bc30f88bd8c6e177a111c223033522d61908fca8c3f0d14541422395aa2b34111847f09063e64567839784061404290422394be18f42ef419b9176066c1118397117a0d1445382230336187c45a48bd95aa2b5c2dd8c00916b0e5c45a863d068a2b5486d8ad68337088c453819b117a0cc4828896c8337088c459863d03360cc444ec9690bbe25ba0cdc223116618f432c87a70eb2229c566894b15a22274082819b06420bdc70a85a11a6922ce52f83311279088e45d8619114e22cc1908222916722d431e88b30cb122d65df8a8d151622d462d422388fe080408d817702e239840c882228c33186445dca8f068a2b6230cc8a71dd21e9c45d86190c3e0d1445ed0511f31187e8288b4c8c3318641a2861f159922ee56a88af868a2a2a1cbc397115e25a245aca8309be2a1a459c7a90f4e2efc2ba877f09ca42ec59e46199506186454648af89ce138c59e48ab8bd217ac06148a7a12629c484983451575228e18b8898913f048c7f0489982463a7a442c42f085a08bc115803490bf049c12a88bd00aa217a253c2f1094d06c616d8db4804f009c0d8418b804e062a35cc0270d711a56013869486db009c1b6468f804e1a3a358c0270d610826013820890d3009c5fe4121804e0482154c027055121960138be09093009c483456f804e15ba3c8c0270f210d76013835c8fab009c3ea4843804e3e223a9c0270ea51eee01387ba8ba3009c2e8400f804e003a41ec0271cf9207601388cc9027009c808453d804e14f23ffc02721ed0b4e01382d28fd3009c6bf41ff804e07fa3f3c02720711f0e0138d5c8f3b009c54d4789804e))))) (q (q (q (ReplayFast.packedGroup 6 0x381c1dc8dfc877f0efc1da8e1886e70f941b94397872e2c4a193c031064d13565408487094f403c19d8bcc8937171441744518956114433b866688fb304c5e74433866e0ccc4b344038cc62e921f1c63318d90f762e38c970b5d0dbe01884ed07ca13521afcfff19150d6e13c8006864f0f945a242eb83aa34ca170c9b906ad0a5e825836c841715142b58e730bd908161b58a0f0af904462de85c10b8a294a047cc8d011e2ecc105408f8642044416e8231011e3a2c10485a1052d05b6115822f00b90446105820106420d5c00c820b064208143e18021023605b41708110840b08141058321123508161029087041508161058edb05e6129c75586270c56082c19082eb0b42166c6318f7b040a1d2a175c7e306dd082e828820a845308a442b895685ab15642ce420b84161b9c047420b811e3a2c105429787260dba105c29705aa0c84104820b06be0bdc1758fff064e08cc1ad8c7b1eb90d7e14b820b05aa08240288113064e08c46e9850b06be31ec5db435f864e0d6e2cf8d30864f0e4c4ec420b852e0b54190832705ee126c19082f7011e3b6475585a10ab208c45de8f7b0156082c7ce8bed188a25b2193c29705aa023c193853700a20bcc1168231204e10ca193c20905aa1684246839319210a5e16a8321052e0d6c2cf890b20d20c9c4ee435b86420a5c17b820905aa0d6c24d8259011e0c8414b82f70c560b54104862d0c4e0d6c119823100321e2424d8cbf1d8e2ef420b8bed06be11fc1ab847d09f21ca45a4435fa1fa11d41f2850c86b716841c983e2852f0b5414b83210b3e242c8348c5d13b90a5e16a8321011e044c08f82f306b6021c0538019052e08c433a85a1091a0d7c0ae879686b7193c3ea8843086619fc10c8402864f236c00d42d5811e3a2c344808f05aa194c28442d585aa0f74344832106b60824047847d0a060c9a23eca8505ee18b4313847c950b051c0ae847a8c0b1f542c042d587ba0c8416a801905a10c9e27b904d1f6212341c98605064d29d619b808d211d276e29f8433982a10cc01a49a187820eec6dc47d1934217143e849d98b3a0c9c0cd8b4891b7106c4fb408f8642236c0478e61123708041ab48db811e069c46d808f116a2a1246dc08f0642080453a483184023b8a047c209011d15d62f085751a151f464d089df123613a437ec337180109667ba82590e350e661cc8bd28b67406c1ac45738f12316a1f1cbf109190196342806485a72ed4608413f9bd637541f88c7c811f023c666808f05a631dc190813e85a7023c63b85a121be023c63b832118e2011c536822d0ab219dc34587e912de12d459f80310ae60b4c0fdcde71bb20ecc6e8408f811e0f8c4ed8113023e0c842e386fd041607ec16e85b30ba200ac86f82348dfb421404745b38ad6021c3ec856321310f8e04785b306421a24842820b03f6435c650805102260d6419085c705aa18042b5808704361f6437e87e907c62eda2d9c3210d12171c842820b03f620c40ae86670c461f442d948318b8e23bc74990d90c5616ce2e885b11ffe1eaa1cccd830776361a1a9c6351165001e00385b085a718646f742b7856e09e2047c08f05a60d4c644408f864216cc1698353011e088c643408f8b660b4c1a98ed91ffe27647ff817700a22d4c625808f1e820e6411a85471fce20c484f80070ad520c641888da98973ffc02885cb04560b3c6258c8b8ad6142c00385451ce5312e02882f31016333c62587970919276629c85c910a23d722d9c2d306a612d43458ee28ad716c42d980890ac50dbe193848c86a70c8c82b8e6885a70c84645835321ae16842ac8233046208b486f859f05a607ec10787e919422cfc08282f306de2ec45f98cb913b10dbe7ae871b06de15aa1a9cc8b05a60c8c342835885a703947ff835305a616821a9c23119a10b4e072835303f60b4c0ae8607192a166c668cf7b0e350b4e4778e931d5618ac1698f7b0e36318c2cd42d38b9608c47b685b10b3602242f482d2991711b41908fff19161d2c2d0859f1eba08b4118868f011d322e190874b1915333e29f85cb10161ad41b785b493b32abc4ec4ccd86421a2463849db86421a2417b86270d36276a650ce9f19410f7619083dc93b73a7c828835b096a07ec65049d993b627646be89de99933bac1844cbf8ab20e62659c0c91d7d32c619082dc99530fc462f42fb99de0bec6c54c77864231da650d0b702e532561908e690c0e08c42cd4c8b991612d21cccf810731109e198842699230c845f84c8f9d560d6209fce61044604fa646ce611c8e11b2047c08f06ad322e345835a9913083c25a8c87967e0c846f848db967e324c70583f11c55023e0ba808f11b5320e328830a98f720741b4822d073131de3428c719c8e40da5f2c03b007200125f1cbe307662f92637c0cf03e52fc66f58bf7078237525b7cb6f09f62df25f6d07117da3aec5f84c5d97ee37ac1dd8ddc98b7048417b4beda0c20ecc5f64c59858a22ca2a5c6350f421e1c1bf854b0c36334262bccf70cb5260e27084e91305314e274892a96432c5c2418b20989f13a4270892c9627256c2718b1291c322543f984e311c1313649084e313d5312e73d87d5102531261c18b1491cf17144734be18b8a3002491c92317c1177e04380832075137e24185de872f139c26f416f9f4606ec686816f032212641cb4c358e2e) (q (ReplayFast.packedGroup 6 0x58a2d4c71700c50f5e0ff87d9009a01440238fff1762182c344802507ae05a465d9069135d0f5e0ff87d9008e01541eb806283ff018c2c8821b1ffe16a4306406383fe018c2f185e11861178e2f185c71ffe1eac632cbb3209d178e031811909e6178a527c6870c15178e3ec820316790abe2e08a4e83ff07fc2f282af0c1907fe305867700c604643ec8b3d0d12021c743860d0bc607fa305c21b04f23ffc2f285c70c15018e632808f0d02086c81782790bca018a632c0ad1ff924de2dd89368b5f158c2d742a39eba0a8c7fe4c538d3e1dc21fac6330b8a1e0c389877f0eba0fd414449c784063e8a325c64b0cd1032e0658e6a800f407c00382fe9377023c4dd89c698a31a042cd4b258d9e1cc4231840f18ca1d8a21dc43b043d2b6e65184cd07cd27ee84f8ada93af02ac7ce490588362942470cd83081e362a469c1231fbd230e46988c3120a35f43f9c7f309ce2384461453b9d3e0144116853b0f3926a64d482c31d2d26a64d482c713f527164eb833b138928e64b88a370e830b0c459417d98a63a7a002c00518a20ecc0be8d1102fa40a464f453b8a76050e3298741028600d234ec5bd164905de2e48a3881471a7405181768b5316a42d5908c98e316fc2ea8c7098ef164c18f4c738b7e31c68128ece98db086417f4847808239c41f1852d108d24fe10c893e98c70b747914177809605da62dc5c70ba218222bcc6511a162ec42bc4c538c9a1a04333814d0d952a6e74d8a838966023a4b5c96b0625255634085950cc90a4e31984e505251cfe2dd854a8d63139451e41fd827a07f40ba425182821cfc358825111f1210e2e3884292a7172c2828fa4927f36ac80d860e8aab434c2da85e90aa9129674884a48493092454948419082091c08d820110620094148846c90831524123871f82360c8410088311f1a19dc59e42eb8e3e0bac665471f839a074467745e7841a183a1d5c5c307c5091e2a483ab0bce091c117822b0b8218dc77481630f4e14ac3c1855106ea0df40cd871f01662a6a38fd0ed1535091e12383ab0b82254c46386168bcf091c1d585c11972314a1d5c2090b82091c65c8c011dd21e9c3c1855107060eac49f85e710fa2b7a2f3c34512990eae65883aa8177178405d43ef8bce32121d5c8d509ba023c2e08c0119ea21044aa4247a0a21c7c1178247016608ac2e083ef0806066c1be83aa87df170431b8ee90f4e1e0c2a8838307de236430b43ef974224744bd82c907dd1c7e82888c71505091e82886870b8e091c83f871f09ba1704629c6170c6e196c3d387830aa20e0c46c42478b8e1c7c1234a838b82185c2748938848f41442e08cf5048e28744bc8baf1181091e2e08ee90f4e1e0c2a8838306fa091c19f8a8284470aec111493f8b823ba43d387830aa20e0c49f465d87b6099c2da44db89b619725ffc383088d0fbe2e080b707de3faa530c4e90c2d24fe338893f14c1293e2e28a4e96cb1394629436f88560dba151c5c9054510ce3438bfe84d3162c21941d383a609a20c5c62d0315212e2dd884a8423029c108485f81ae4402176cb6510bd0a8e06082a285530bb415442238642088a625c4e506f60fe2623c5cb0dd1185e30b8eee988317540df4c15892a40f2609c3830aa130465058345143109ae03a826a83cb05640f24bff89d63fca56dc2df1dbe22da241cadb0906410a5f8c8950856204a2f9c4e5090e17ca0a1c14306190fe60df83f90ba617da544c5390b9216d4544871a849f0c6c1114007849e001a531c5bd14c52f9e107852697c7140c45383a514d52f3e27483fe841b07f410685d0979b04ec32a417382ee05cc0ed81448153195c05444d589aa229a5e3c67b0382080c3464bbd892a2ffa5dac68721d52e96652891896a708244bb4b4f918e417c49c83478b8a0d1a5a4d08b1cb52d1e8288cb8943b171c2f0858b00ad21062c58574901b0444600457d8e362edc13c80c11dd907de2e285bd1439070e0e181f7009a15f21dbc80d076d02ce05380b305be21025a2c5cd0b222f1a589c36b1e31085e7578216950f124c7f0480d901a2cec4068a86957f044c08f8034955b16fc4dcc2c505051b4e2df89b883871b4c702418589de06140e147278e4e3bba54ac5c117152a1e1628a2e950b09045764a638b8a283252dc4e909c2262a529c2f117e524fe54a893f1cae2a5a149c383052515ce117822b0ae5283e116853c935716f42e289aa8a7b14f45a349dd874a30824ecc663216926e61628c2c934317142de8a5a8cff07dc33f8e6e90af215c4b38331159525b65f389a117c524de7a98696923713a44cc437386e600d200dc41b0035236e520808d12f900166238c990009215e19a832d12ad212607b803487130e2409048438ba216c21b9c69506e520be543851087cb00d41f288488c3f15ac04385630c3e00d23f1cbeb0889185e30b83e28e9712ec7198425169d1ca656f848315c51c9e31c863d155919fe027857c8bdb170433944338bc214fc63943bf886628bc21983be8b4706bc7b845a192f217544bd450d870631042a740a99272129c28180a91501142e286850a8a1300cc28441298252100a105c5470ac6082c043856a8afb07dc04b80ab1d51143619783331595142e50f832d145d082e2b185a90b4602cc10545098a8a0f72281c727068a298c55f43bf866a24da04dc09b077e) (ReplayFast.packedGroup 6 0xf403786ad0d4e1d542f085f11b1e072488f83e91aee16ac6c245e19b0e101430680c5083d0a3e2ac83c90e6907461f58c5e8013362c6c1800918be17ec6a3801701cb190c6c24017851e03946bc80e117a6361c203860d015e0fc42d58d811aee3bb400b80cb8bc21c3a00bc27d05360da402f826d042a005c40e84390d2a032c0e881d51a2e03e466a46959da21a9c1d4866508c62fd42ffc14719a917ee03d805f1b0e101c06281cb0bf63b5c33c8bd307d60fc46c28d81009236341e685fe8cff0fac6c245fb851e361c1f58d850b560a92147cd8f051e35e40718bd301ca351c02f860d1b0e17ec2ed87c10e9e19e630685e08bf72f4c6a3807b1b0e183401183778d46358a147c07b00be361c30682a10be20ddc42f874f1a8e1a9c07085fa8013360c02f8d8b0c1a361c06f80dd1af2351c0048d8501020a3c6c782a10be2217a147cd851b0e362c1f48d811b0a020406e8d470396037c6bc80db17a6017c6c3860d051e35dc14d87c70cf2217a147c04f051e1f642ac8d8c8cf3157c2f79114801303746a381cb01be35e402f8d87080e183406280090d5a1a9c3aa8e6b06ee19e2004c0dd1a8e072c06f8d7900be361c203860d018a19fc1bb8d8f0b5635dc73580091da21a52004c0dd1a8e036c5e9860d0012453a34ac60d1b0e037c6bc83771b1e101c062841f0bde036c5e9879f0abe445233fc0dd1a8e036c5e98d870c1a031432580df1af20a8414d86799b1e16ac6bb4665a0ce329a325c0590e9e1d343538023000601ba321c3eb1b0d18ae6c486138772360a306c3b11b0e0e646c183b31b02180e6c68d8701b6180c62f460982ae3352301c04907d636142ffc3691e9d17f63ec8d768bf7358c5e945e589a2064228fc44b07a912f631985bb0f6d069e3a686ed01a207cc164880281631a0405841178a3e17ec5678117097a0b140d386570cda17943d387ad0e261a7c1f985f88bf7137446a41a7a142069c65c45e38646205c04741178a3e1ac426e87bf2142178c5a88cb909ba19b481082311b9623bc7cf822b022e33d43dd8ad48bc721041188f9e8a3f178c28f45e59dd242822f1cbb3197116b63268b9a8a3f29741a2833f1585123634a881287c3193418c8665101e3a721e8c4810c8508362c88a891a61012e580804b06762ce20d4c63318b1012e580804b068a2ae2025cbb316022664198804b04622e342e08209108d012e477810513fe0c5448d8b0113320cc452c804b011a2e4c62c8b8f0d1202342e2867311661bac15d8ea1035105960678ec081271a1c106816501263a7405fc08f114d024e0498165041a02fa0b2c16507c20f4404986870a3e19e4309859517ce0c5c54043d181261a1c28f86790a420f442468be705ee051c343861301fa0c2434386130b2a2a02246c68707a2024c31382e712aa0d6454043e18c020f620b2c0930a42056c72381651d3e0bdc10786271d0a2a02106c68707c214841d8820d1c8e178a106c3b10d0e0f842908e47046208cc106879681271a1c1f0852101260ec472385e30f2e08c411983b1041b32fc557409381262f9c04740938d0e147c29080930cf2184c24680fd062e08340c090ec891b13cc123848d168a29f2246c657091a437c10640938a421a1c28f84f301260f8430088b707a2023c7be82310726066c18b813e87a3180429086870a3e13cc04984eb07a21c341ec81650b59178e1d88393155d17863538d628b53116c2d445ad9bd637941f58c7c8b530ed443187370ed2122a285c07f1eed13be37786dd0de23b2c0778bf902fe116425b850680d32cfc25a8068893f433c38d43f38ce20fca228c49f0c95061e091818708a1134e3418e3e899716fc7674477829a2fca239c3251d6e0b9c4b58f790d690eee324859a874f0c9444c4371811e2c3419d8ad6817f023c05f421f9b62087a174c6490b121a6a16cc3190a7e194474f825d12a60144424421f811e2c1a0c3c62d1d2504861dd84c88217292c16189ee817f2c3c19d8ad8817324a46004075811217341b8807507ce34c406080af017e105c5448c5b0c1a0a2c34482d880eb1734174860d0b4e178463685cd05d218342d383a700aa0dc42f087450d02022405c818700ea10ac36f822d0ea61a64090865508e642c203ac187017217341b882e90c1a169c20b85e50bc210bc04483a700aa0e543a286810cee1e443a9869909ae1954085846f0ffe01d41ec41878b9a02241b88a70817317341b880b9011229c205cc42f05d21d1433b86810172046430685cd0bc2169c1d384d3043e195442886af092611da05cc2e90c1a17341b8842f0d5e02e404486992002061c2e88231198201d44d7905f127202345d544c997ca01ba174cfff05d2132c2fe871a85d314e427786030b9a0dc44b4876110a217f426483a700aa0224285802f0ea60ba42d48abf216116a607882f7060a0c945e6450b81121a62277c5cd0a72426a217c5cd0d0e182420b85a7074e2ed4776421f8c5e087c07f881c87c7033c03943dd8b2217341ebce610c1d0e8602f808108163b5a12ac4f51fe23e5412a842f0cfd07fe2ff85fa808f293c2c887d900aa011c1d041638b1616b4328857480c716a403184ef11aa3192031c1ff00c60f5c2ca87d900a2008400f821b04f2070c06084dd07ce0f74295862b1db62ecc53e816314aa142c1f141638c6e))) (q (q (ReplayFast.packedGroup 6 0x3ec6c480450196016c5e940cb8046064c6c380450762360c06f80168047361c07d8d89008a008c6a3814719aa054402dc3b11b06034c0ea8001164a238a011c0fb026a3604022802303ce05d401cc3cd1b19008e0e58d8701ae04d46c080450762000c0a48bd300b201cc3e085ef1f56317c03d80391ac6032c351834d00b6008a039c1cb01ae1d3c3a8864b0d4e1bcc6b1807318de317c15e8ed91af104d607d8d891b0e04d46c5815d1a8e060c66a814917a608743fa418381ae060c68b80ef17be08760c980dc830703740d78ca882bb361c09a8d8b080e03ec6c4814719aa11740ae81d51a2e076425b84ff02b61de45e986a721a9057609a8d8b01f636246c3814719aa060c73a86a921aa05460ad8bd2826b05746a3815b01f605746a3814719aa361c5e990d50d461b3c09a8d1717f211640a8415d86ea03ec022815d19aa05241e9415d9b0e057406e41a780063dc20cbc84d1b0505760e38d8703263f041f88c5f035e13bc68b40fb9b06011407d80ff8792363207dc14d19aa05746a38d8702c22f4c20280d700062e546c0803d21aa0d8c7d086a30d4a1a9c36783f118be03ec2d18d1681f71e8c2308465038e016406b807d01de3b2434982e50a6a397431040df81ae2c9437688ce81bb000c1f88f7118bd011602280df01ba03ec6c080031ee2147a06ec04501f636046c38ca9032606bc68b81c502c2035c5e98f3321a9016e14c82c105be35e2022c123008a362459f808f0626016a022c0fb1b02000c07f80dd1b0e01140a8c3e91b0a105462a90750a1d037607d8d8108b2361c06e826e81ff362c32b8d8901f636042d48d8281f7048c1ea8d8c81bf05746a340dd8006011206dcd630d521bcc06d845b08be362c66a81471a8e2fec68b83eb04d5036e3488769091102be79c8d62802f056c6a3400f8566105c7a1400982a63352001c0090006003c68b801718be06640d340178012003c68b800301ba351c0ca81a6801f0024001819313ad000e0578d47001e317c0018d8b0c86360c00b8d84815f000c6c581cb001e317c06281ed0006362c0e58d8700f6101c06286ed0cfa0fac6c78d850b560a9439780a780be360a007cd870006362c203860d018a036c06f80dd17a635e46a3805906ae0d3c14f8be90dda17ec0a885271135000e0018d811b0e0fc42f08c5e8007000c5e980db18be00240578d470156003c0c981971f3a345a007c00317a6036c62f8d87014e003c07ac3690cfd029e0578d470392000c5e980db18be038c6bc821d17dd003e06d8c5f0012189c31680a7007e32b407a8cbc800702bc6a3800319aa071c03380590012361c0628d83080a19e406f8d7904f21a9c7358d77044e03ec040807d1b0a345c07f800e84f3002430680c500de00ec0d340fb80ce02bc6a38d830cf2037c6bc8d87080a000c66a81c700b20d3c5fe86ed18dd000e0048003015603ec1738144815f0a3c6c080a7015e02b436c8d7901561b1c62f80e117a60024313862d0c1a361c1f58d8506d2096c68b821d0f66066465680f510d1087600480ad04f609f46bb821d04f10a3e05780ad01561b1c28f426f97a6435435181f18e6236446c1413583b213441f48d848007361c05284590c1a361c05780ad014e000c62f81351a8e038436c8bd31af20a7c0f881cf1a2e360c6b186a30e62115c41b836104d7096c6c241f197a6016403d860d018a1cbc1bb41a785e632b209ac1e7026a2f4c0718357026a2f4c0718d79069e0a7c0e4800318be183403d8cb3112e09ac44141358392000c62f807b08b2183406280590072032c8a786a30d521b3c39786f3067a2fec5ea81351a2e064c09bce3d19a9000e3068d87018a036c06f80dd17a635e46a3834f039204dc6c48bd90006032a09bc69b1b05032e794914e814b10146c140099b0e360c202800918be0a3c6c480a517a603746a380df1af21834065914f07c6000e001805903922ff40d340cb8012317c06e8d4701be35e406286a90de604da004c0a7015e002405681f11a8e1b646bc80a517a601ec02c860d1b0e03141f583f11b0a36041b4825b1a2e032c6c784090542358c35181cf0e5d032e0048d8707d636141f88d8106d2096c68b80a7015e02b40f88d470db235e40528bd30c1a16ac6bb829b04fa0ca4065826e83e302945e98039001218346c3914f0d521bcc35640a59b06036c62f807b01c2351c0718d79051e36240048d87018a169c6c083eb1b0a0da482e825b096e345c0cb81c5014a20a40bf8cad01de180a052c40500be1b9436a86db0eaa02943768d95058207c2332c45f0c07052466a45a781b6147e1a58c5e851f147c62f828f08df36041a5c3f11b0d0a3e14783cb0c050a3e05380af001202b428f86791a8e1b646bc8bd318be18346c383eb07e236146c0836906961a9c14786648697002428f8c5f1b0e0fac6c283f11b020da412d8d170696029c05780ad1b0619e46a386d91af2101402f8bcb08de11c43178cd50b4e07343718d8e8cf3317c5e98d870cf21bc4356c3f11b021a565fd83eb1a2e431c6c2451f8c1a031406d8bd30bc2360434a806f0076363465683c90a3d1a5634a86a28d37116423887a319a91a5606e85e11b02351c06f8d791b0e360c202805f0c1a36341e485fb869e2ff41ab88868bc303746a380df1af2036c5e98d871b06101402f860d018a) (ReplayFast.packedGroup 6 0xc0c1ae8d17053201f40e68ed68093000465680eb001100fe0b38038802b002c6c08039002a1a8c86a8052802b116400581f11b01002e01c8001195a03ec62f80151b06361c00580cd033a06646a38d1702ce2f4c1cc84c90d46054c66a8b250202362a01cc03f18be00e40218003012a01346c58d891b06000465680491a2e03b401f8c5f0326037c07d8d80807301346c5803f18be0f6c5e9803901a20322026c415000232b40248d1701da00fc62f8d890006016c6c0804d0132025c686819300422f4c78487cf07ce1b1404f84b71e55013601f8c5f009a016c6c08001195a012468b80ed007e317c6c48003012a064c78486c5018e351c0da80a0818f00046568d890092345c07681c50fda361a050c1931a2e000400181bb06ba09cc7b98d7680b700fc07d8c5e809301246c584d103c2016c0c9818c80b7361c6c480491b1610542688eed1b020004656805b19aa03ac78486c50e62065a02dc0490bca362a024cd87007e317c6c483db000232b406380e501de06b46a381cb00b6035c0f686f10dda1bd4765875510ea33540ef80f90c261f0402480890006028406140ef807e317c1ed8d870fe2031a072c03f18be0f6c6c3810f018f2f4c069803881430a640218d0d006a09ec139821504ba35dc136870b01dd016e0008cad06c20da46c08d83087e0ed422d80a0807f0004656803f00b6351a01fc001195a00fc68b8199001500fe1ed810d007e362c5e98d891b060ef40638001195a361c00581930342068c3ed80e4821b36246c18d870772360c6c48001195a361c00580cd032606640d081a31a2e053c072ccd501ca362c074c4d1052a00c46aa40e588be1014592874d0eca107c15c848a81170004656805b833a002a01fcbd3018e00e66c48d85000232b45e9803b1b0e0f14203806f1a961a8c3988049007e00e2024c7311b0a105c6c18d8f08b617541d6403f9dda12dc5e98d891b0e0f140008cad007601bc3518777080e360c22d81d709fd00e66c088631b05003e7928d16801736340058d79007e2f4c23780550ab20e643d9827b04fa17f2005c03f073200fc5e9846f00aa0004656803901da345c04280eb19aa002c0748d87019a000c6b183eb0d4e36141b487e704b6086c6c58d77080e016c6a3800f1b1e075c285403f88de000c72f8d8c8073361c0008cad007e022c6c4861300722f4c7868d628073361c237808b1b1203943098001195a00fc6c18039021a1b1436686db0ed601246c5845b091101261b48001195a096c82e8d17096e073c388403988de01240728369087a00e41ca408b826a2f4c6c380cd000232b401f808b1b063c34090413588de361c0668001195a01241e581671a8e055c66a83eb1b0a0da401f8bbb1b9904ce00183cb1f8903ee0018fab01120da40b69018802b03fc6c3801517a6124c07d40158266016c00a8d4680b70004656819d00b5005622c83691b0604cc0668001195a00fc03784050d461cc41d4801500121a4473a8bf90ec6345c12d8d8a81f70da407d413386d2360c1d883b9073236240248c1c81f701241ca40f5964a04da077c2b31af2035606a8f3e81bf218c7628f0881bb3354075876281b7116c23186091b1102960008cad03c607740f08cd51a8e345c0ca88ce80a7059c5e94017807a453a000cd87000202946c0400181ba362400b80010006014c7d584eb18be360c06f80db1b0a13143868d871b1614844708d8f019a116c0ec81471a2e0bac66a817901de032c4a4874d0bae107a06fcd8301ba36241dc8d8681b703d46c340539b0e360c06e8d89002e000c20283b900a61d3c3a686a71ee2317c6b18bd30292056c66a8d4708be071c065405381b603ec06e805301be42e41cd855907b1037e6c180dd1b120ee420280010292056c66a8bc31a8e14a422f8071038e035c6ca86870532032c376907d0582037a07dc017000603ea07ac0f503a1036e00b800301b603ee1b48d851f56074206dc43d1b0603ec0998bd301ba36241dc80f501b6317a099cd8301ba36241dc86650072087a07dc43d1b0603746c483b90002116424487650e6220dc6c280fb0a02355207dcc6b0a4103d600180171ee1037606e8d87014a360422580a51b02005c0018fab217203d462f40dd895e0002052c0dd002f005c62f81b31a8e06bc68b81c500fa064c6c380d703da1bc437a86a70eaa360c02f84051d8202945e9839907c6107c15f80c99ed635e2052cd871b06101400b8c5f0366351c0c980d702c236241dc80c8802f064c1a58d81002e2f4c0528d471b0e0e6402dc0c71ac6016c3548d8b0de608fa052c017032606ac68b85ff17a6031c02c807b1b0e03ec052804481f72f4c35183991ac501160e686cf0db61cbc76483431f91005e00b8d87000201140b08d890326360c1dc84050193180c0e388cf08be032c37640458192080c6a340238dda0af40f940019b0e008c0a38cd5014a03ec6c4800108be360a000c0231b0600040e68f8f1a2d000607d8d891b0e01141d8800101961a8c099890717a504ce0ad8023826a360402280390045037e42c8d7881971cc436783a9002a04ca011cd871a8e008c6c581351b0201141d88bd30236069c62f805b9ac61aa43798694804703ec6c48d870046064c02d8cd502922f4c06f8d470196116c6c140df80b617fa065c8050de61a446c1405b9b0e)) (q (ReplayFast.packedGroup 6 0x195426a89af14a6328a057c3170611028627884eb00ae2d14557870d0141029e02b8b45011d029602b85cd0d0e14e42ae8b450efa13ac2788faf01430e54118850880af015c3008fff0e35015e21785390b9a43ca001c5390b9a08c465a80030b22015c71484330e19000e1188cb50b9a1a1c29c90df0f3a0294047842f0ab211e424c800307ae391c29085d309f22a0426a87d2800714e486f879d011e26bc05285cd1fa608c4660853921be1e7434380a118da32d4047842f0ab208b45a48499180611e405382f5099a0f9c018818f015e135400140af8d0e179a053c4d517e502962c7849681434274824409f9a6a357c6d28db502aa31f204cc11b040613cc59e8f8c812b0e1411581288117090400040898c9a398a039c63918ae1592037d0af08e901763bd85610d421ce202dc681205500fe1158e9f05ce19340be8113007e12cc33386cb0cea05242ef883d07a500fe0be864d046200fc33386690cea166c2ef8e9f05ce016c16c80fd190500fe74f82e70c9a00fa02dc64d0cd200fe0a6830c805300a401f824880a70b242dd90bd0e0601265f5825e8073242c000402980522d6c5b08045108217045498b15022e00e41d74029805208c451e404596c2012458a8029147a011401c804f822e2302024c04915be0cc44ba82e71db501260148a3d00922d7c0278b5d0176023a027cb610c7200a451e823106aa2d6a024c029147a2d8402485bb008b08c45ad4029822e014c5af85bf15be0cbc0228029007f00fc54d8b148053013c0298b5f0b7e045c0148697007e2c540478a930c6218cc5b08b5b0bc6242c2c98f59172d00a601f8b1515261ea481f8b610bc63d64485802880a7045c0298b5b0b86016c5b0804f0c2d016e01f8b150646023c4aa864d0491014e01f8b150d121734029858f18722a4c2f18f5921a200a202cc08f062a372c0048a0e80a72d8431b81170b8a3bbc027c32f15bd01360928e488093045c600404598022d82021c52d075500fe19d8ade80730cb456f402f96ba2d7c2dd802f19ea2d82017c68516ba212c222831d1eb22a4a014c3230001009e31b8fea80270fd43d3400f864200260188029005e1fa2001c7cd127100060098d470006053c0098d470006360c5e98001077a054c6c44001800232b401d80390326009c0048d851b060d9c0098d47015e1ccc62f8eb3035a003a013c0270073361c0098d47001236141f48d8107d6301462f40278026351c0018153004e1164000803f003e00e40b9403f88b2004c6a3800303b600e40a2802f005200c402e403980023a7a013c0131a8e053c001ccd51b0e00246c280131a8e000c1f583e918be36040278c05203208f40c98d17004e03641488d78804f07340008cad01d6360c0098d470012361401386d11d961b741d0817f053212e46c581dd0d8e10646c782a1054e35e41468d76804f07340008cad001236146c1840b00be004c6a380811df6117c6c4816717a60e6401d806f008a1a8a009c001195a000c00981cb1b0e022c06b8c5f007236047d5819303da1bc47658d8301ba361c6c1803f07320ee4013403f801236141b386a71da2361c06b8001195a115c01f909117a500fe06d8012804f055c6c4401380123614009840b1b05004e01f80530026363c0e48d8b001236140408001195a000c0218bd30076033c8a7804d0d520a9437980a5004d010e0098d8f007e362c0f38001000601240538043054a009c0f181708087000c0458c5f008638dc0e480091b0a020439786ed1f82361a009c0130116317a026c0590099014e3158d86809b1b848a74013802636041568d8300be361c0e480091b0a020400180d71d82064c7d54013814e00fc6c480130093035c6c340138012361404081c9055a005c5e98001195a3b5c35d840d0d921bdc37683ed18be010c3f88d0d032609ec06a8f091af2004c80391471aed005e02c83c3019e1b8400b403f809200fc04583991212317a01fc001195a362c0268bd30076033c03786a30db61b3c353803f001236146c1840b00be02040458c5f009e016c66a80eb038e04c4397805303c2345c1a18f5680b7362c01f808b18be013c6c18001195a01345e9803b019e01bc35186a703c60724029c08300123614205805f0102000c3978299053e030c6bc84191b1e142c8038d76809b04cc01f404981fe00fe6c08039801236141f48d868017162405840098016317c004808b1a8d002e0048d47001636046c380d70072100420a84171b06362c01f8d8f0766072c0f681930fe22f4c7d08073079d00e66c380091a8e002c6c08039000232b4024804d08b211c46c18cd5080a0ecc7b28e77218101366c18049007201345e98d0d00a61454289844c80a701345e98d0d04f61fc40c980431b0e101402f80490012351c06b8001195a0c0c68b807d01da07145ed8d770b56401c6c78d79055a17c4166404d9b0e002c6c090d50d521bcc202805f009200246a380d7011200046568003014a030c14c804d086a345a026c07d038a06540b240498012351c6c380d7001636040008cad1b16072c01f81ed032606543f88d1717a60f0486a86a301ea360a01fcd830016360437886a721aa2f4c7688d8b01b6364200ac7f10cbe3432004cd871b0600e4004840500720054024800b1b0200fc5e990d50d461b3c35380d300b2000c3b18d8b0a2e) (ReplayFast.packedGroup 6 0x1534295815d021a438c0aa8b30821b043477e415d822e31344fa81559a262fc2009c1550b820574009833714c1004e0ae81551242257c19982c300263ba20aec155125e1704274888f0c2d05560aa8a29067628620aac5c51a7228ec600415391463a4409b8a80829700cc2e5854704ea04ee2d88e390b69022e2a7861b01f100be191802e80cb16f42e08ab4805f1a14335802f0b2a023a017d0510276052c342802f109619ac047859300ca3a6c485808b13e504ee0a58685005e212c335808f0b263a6c8288aaa805f00bc342866b011e41442c98b84805f08240a5852d02a604ec0329051005e036621180d882a7052c342806520563a6c54f890b0116033a0a8c77f0f35052e82886850cce189c17b814b024600a20a5c14b0d0a40ac032814fa0a22daa0a5c13b0d0a19ac0328423011e16542c9814b17162a540a2414b80ca052c342866b011e164c8288b82829704ec21185bb028b0e0c61e80f882771a1433386271dcd04de1238a7c826b3ba408087a6826726ec1b882c51de90176155805c82630b241618a508253392c4d34121864a303a08acd051be2052c663410f91da0eec269410d8666170c38990f12179040e26e8a32820317043c18c12807f0c6401f40ff83d60912067c0cf13ed03ee31e86d281f313945ff40f5a1da210a077c437064d03b65d984a481571a2c05540e98a862272073c419105d03962a0820481bf121c60d40dd976630ba06dc233141d0366272850c81af14fc10540d580aa32fa055c0ab0421033e82888bb13a9032618c817c818f160c2ba40c3993600a2060c65b0f4e1eb4389869f0f2604946cd40b984e2197415840b5870e1362035c0c107cd006e2e3811900c640b41064015998e371c6cf8c19192635cc0ce88dc8013005443c801b158601ac57c800915e6210447783151b963ba408287a70f0602d460482090052045c6be825115c502d600d8ac300d62be40048af31082029e47783150d1201666318cc8801300240358af91dd21ea43d38231142e1714318801b158621e45d9820912a200a408b8059184a278c6524009845a08cc00d8ac3002a21e40538af50b0e0c84004838f1a6102c619b80b0814f26fc533822d00362b0c2af824104ae0296190800080d7006c56185e315ea0c8c4df8a9b14ce0136485808a803736ec4df834d002a006c57c8ee90f4e1ec4389872d009a2bcc1188a17127a0b0c77e85c518020a2408b819f15162542026cbb312a20cd44df801b15f23ba418b82e710f2013450b8e9f0d6a041409185451bf600a408b8d7d15c5013616180128037005418c801b181e2bcc00a83190c9a255457b82e70fc62bd200dc9bf002a0c64326895515ee0b241a682310b2606c200ac01515f2013457b801b022e030c0478231142e24f4614404d937e005457c801b1f322b4c0268af50c7219643d282d70f5a1e3c39e87070f4e1d6408b802910e621dc0528ae3096a326c1d283d11cfe11a41bc838101d6075403580a704c20f1c132829d0476101c2bb40a794ce04ac082806714bd01ae1d282410ad2098412f85670542104c03585351d85029656986e70149013600d801515f2045c01480c310f235ec1ba836515c6023c2b780a6802b030c026801515ea128c2c24015818601342c78ad318662b8c1d28014809b2bdc05a8a170b7e26fc162801b005218d408b80c3011e24f40268c72816b08c4061401b80362be406380b90186023c1188ac3142e2ecc47389508037006c061858f0946305c05a40c7818e2be41d380c8819b0b2486640c9818e2be423f80c9016a006e57b8ad302460c9400d40c98c0e029a063c47f15a6121457182b50186032411680c681933a4421481150276032431388f28193040c263847a818f21e41c8889e81872bcc319808f1586030c57c8ee90f5202e45d98951066a43842e086968187023c827864d015e2b4c5798029022e0c640478ac310f22ecc4a8833501862b8c240817d0e7e2bda061c319124a11cc62884508173023c05340b5816a2bcc57a8a67095626fc05c859515a621543c083250f1a1ee43238ae281730c9418840b58d022bd4533858f0b9a074c61d8ad315c60e944df90d1184102be1928186814f36ec56140a58762023c82740a18baa367203bc539059501b615b857c80af163c6134015864a3772002c005016a1442002cedf0d85000e11982310142015c5a280a500ee1a1c2c78c350a720f7400a80031806437c0368559011e08b42668edf012605ac0b087e91d3e142449c80e10d0e029c018811307ce001427580e90a49029e07080ab06e6062476f800502c2024a036c0a100ae2d14052858f186a005403689df011e029a036c0a50b1e1a1c02b80a1168a000c10f807701c240c461a806d07ba174c057808f0c4a0d1c05c40af94621f4c27c84fb181a13ac51a40a180ae2d14052858f014208c42e68fd30fa2029434380570b9a163c5a280a11fa608c404786251982029c05783471f6e02e2058c4e90b8a1a5a057ca2106762842053ca3712e22c3c04682c3172228e2050c68700ae1734050877d0c1e029428d851309d613cc29c8c0321be15641188cc101ce174465a83e700622fb40c781e481431a1c7dd80a50b1e015c5a286872092000c29c8c030b9a13ac27880a701421c6c5db901f1f5e0f9c05882e715b602bc18282d28163)))) (q (q (q (ReplayFast.packedGroup 6 0x8e6ee8a6d1bd610140708d5f01c636d406280ad121201fc6f883b9137602040a48cf108be01c40e380cb004502066af8db518fa32dc040812f17921acc35b86f30eaa07bc1648d9480ff29b40708d5f01c636d4056890902ae33c40e38081069e01fa040c27b1ffa1f7a03fc90902c231f47fd839f196d01f666c81591b3d01ee5c189f304822aaa03cca9b15b9016686f838b158d012619b8042801b00343d38058801b01e403d823100fe048c053876f0f0601241a6800d0cae01f404081530b8221bc2a884c306ea119c43840a7831a012203fc33b009101e603c807f00f71c4c03d8193009101fe0248231031901ee024807b00fe0ccc87a40798e8605fc024833b10d9012602480599dd20032024c049001a1e9c3c18713028601e40798689014e061c420831500b1061e26688e882ff020403d85c11fdd029e00688d5014e21ec4208dcb062a23bc0bf8008814f00340538841068a214a02cc05911dd05fe03e807f09e6233416e87d91a3103ce43f807b00fe03cc115811110660cbc14340f3801a23f44208dcb046a17040c540798f4e061c079887f011e372c11888ef045a01e2079c7a7030e1c4c03d807f011e372c11888ef045a01e40bf883280f301e4344853d0b2203cc3058caa830f08c4389818710fe000c0044187830e0d1440a418780f601fc0bfc32f21e9050e0248143001a21040bf8853068a21ea0bfc231001a21040bf8bad0312209c040807d0f4e1dbc10388230dd220aa0bfc00d10821e9c389807b00fe16fc0bf828710120cdc3ee8177100d050e02487a70f06050c2dd8187031701e403e808100f6372c18a82e711de08ac46b854d073a14ac328862f031e34b463a81af0315063e32880f70a0a00d20c3c54900fa01ec03f8dcb062a23bc3ec8c671a3230fc0d78eac82871e9c3b7871300f201f40408143062a08c40c38bad0a762094261882703131d5c415418780f601fc2df817f050e0cbc3fe41438e2601ec03f8809155a0b9c18a8dcb00f220b45d6822b030e23441b685450285061e3b7807d0102130c46f875711d105fe03d807f13710126006807b00fe0124454817f103e16fc40082c51dd21e9c389828282ff219c006818f009222a403c807d010201fc1738231114218dc77485bb0f4e1c843b7817f065619c4115822f19ea39341ce852b0c36194426086b9112505fe02488a9001a08c445085bb0c6e1874726404991361a1c02487e509e63eea024c00d1136000c45085c110fa219a006c17f001a063c0bf800d0312390444d400d830e064c0068049067e1fea006c04903120034192833f00f6213c42e80030016065c429400d85860624192818702fe17bc16d800d00f633046344049830e0624006817f00fa193402485ef058e0b6c18c82e71a4e38f418640498312012472088f0809306243268195066a01ec03f831905ce128c662839d0092170c2968f3b0a99012603d807f10120b0c13f87150e0a01220cbc39d0a5a1af20c3c19702fe061a0cbc231032a065c0cc88df02fe065c449833503121a0c22684f1033a22fa0ccc1890d0606540d0819b031a0cd4271807d010201ec31985c1033a06643db87bd0dd61db43a481a5097e0ffc22681e709f20df427885271161066e0bf807d010201ec450819f0b82081c1c1819b0ee5068627181890d0605fc03e808100f6130c3b98747089a13c40d088a1114a22320d0c33b067e390441c419f83121a0c0bf888d112213c4112419d810201ec2e083830ee2066e3a38bce833318cc2f641978b9606240bf8199032e226a0ccc5cb03120cec00481978d0643aa0cac00d02fe1f8419d87e4831322040bf833b115900360068189176621820c4c189001b05fc006818683270cec40c418f90ce0d1441f418d867621ea0c3c89b013b0cec004400d9faa05fc04e84b102363ef42dc819300fa01fc1768187031a0654686818f001a169468f8d1b07862f020cac11b138d063e27981ad1f9d06362ad8392813b3ef42568e66801b0274006807d0102350c5e28c9d0fae34da0c3c07b00fe221c41089bb11620ccc16182850ee105fe0c388b902fe1fe40c688351022063c2e385c9122206a4481418f831a20d40c385c502fe1fe4274833700fa02047d9875709e2239446482070c6a39420c6c187188e172c464818d0e4622040bf87f9030e1a2c03e807b00fe0cc419582e310c21d5c18a88ef119a0d6476c828b188506360c3868b00fa02043ba820721d623920bfc18702fe3f2a0c4c3451101061e47a8183950600ba0bfc31511020d14430417d8d9605e60a68e9e82e717142de8a5682db390c7b4415d9082413a013c15d0412009a0aec15d1146009a0aec15d004e18dc2e1827b0a92049c0b28255033611fc1fe4165824e12a412a415d84f605562a48012804f057442088ef020a009c08b81550b8618dc7748c011c9a1e9c197861b0eb21ca42218bb31299009e13d8549004e057417383151e463a920aec16d06662ea2013c1170b86009c0b286171082195c1998b0b022e170c13d854903360df46408a12804f21040ae816d0666312401341718b8630020b2c269108205940b6c637022e170c77741658b860ccc67a8b3082bb210408b85c30c2e0ccc599415583260cdc2e1827b0a92185c08b8209066e170c123861719ea280477481170b861e9c3d887830e5a) (ReplayFast.packedGroup 6 0x13e03888a3009d04ce0478023025a000c099413f867e26ca099caa1067e3ba43d48231027e2572096cb2d067e2a9a03bc5390462000c71480db00ee0dd45448267130618c40388ee918021ea44658365025a2a3c099813f0b8a24b209fc13f067e289209fc631016104ce4a08271140d04b64bf8271148501c61ef813f066226f4560812d15e22a6c03885e3150a2992096c13f066204cc57583df158204b412381438b96049209fc12d07be04cc338866f0fde25744c2813f131618dc12382e711de372c082822b1c9a33d4295898713b619444bf862f1afa032c4b9413f923e2a6c03885e3128209044c34133846204b6096892d06622852096c32f066e253a052c9a504820292095c5b9024b05b4115831511de372c16e81250256001c18482e101e20b3c1af412b9682158a092c8ef1b9614fc328818f135a16d40a38fff08d9045617c824705f229f207bc6330c6a27f44f28059004503ae7ba8f1a81a32d2c5c340bf82c2059c4848c448137008c05f40898996049414040058462008c0478575000901f6243802880e706f447d81c080bf16f457e403b80c60832002c00300ea046400286310076017c0398741127101ce002833f1411017e01d80051a620dd407b403b9a620dd429c85cd0c6201d408c805f00ea046469885390b9a0dd4318803b144202e44ac403b800a242c0018ee90f5a1c1c5988a79184209041d18261121e001448588450482277417a8f03195e367c03e82bb02d205ac0758bd100761774044405f923202e44cf403b8c6234c41ba853900ea046400285cd0076281405c893a807718dc6988375022a330c4228241083a1e9417a80731e06365c5ee8caf03ae0d2438e861d0a6614d402f840f0076034417e80eb01350456318853900ea04642e68a2b0172258a07bc6310a7201d408c85cd067e266c05c891480eb163c03a8231196903d603a8cb481d3085c30840d5829e2c8c19d8ae681a716cc66440a391460572041c03d046201a658b806901462c6c01f8b1d1dd21e9c4ad8ba11cae2af2034cbb3094d00fe01e803f094d00f601e8a2301aa2c6425380a316360b6c77c805d8632008c2c68db4807b03a458b80a31636288c2df80d51632129c17c888b163a3ba43d387ad0f4a1e0c383869f05ae008c4e48ef90762132c3ae85f90c6e176c2ec85d31c9a3c0c132852b0c3614bc298823701a600f402e824d18c21be437d8b11010601a427e812d08d503a625380d5002e2c6206ac0a31636175425380d5163a193405180e9162e157c2e48539000e03d206acee90f5a1a7c0518b1b01aa288c26589c881ab0354074c0a3163603a458e8445094e193411b80f5863231fa074c5bb19e9028e0518b1d01ea03a408b8a13151a300207ac0f501ab08c458b40a381462c644e480c901a903d625380f501922c7207ac0a308222c62074c0e9163a3ba43d3878300062c5c0518b190a5a17042a640e981462c644e48e4101ab029c53940a38052000c58b82e9163a287404fc5c700463f4c123401780460c5c02a400d801a005a04dc00d1d8502260068242810700343494069801a3b5a02ac5870a6e03a432885c921be34c4154838f01ee0bda011c31717ae020c00280fd004601542ce901f0aae154c2d840558ca20b9c0418055000a0864034856d0c5e198c35c82e70dce008c02a808f05ee041404d833b0111026e5878b09036e136c582408995b22b44566848309b501a6047806881070c4c17380050046020c641809e81073a7c5d98055011e020c3128105043e008c0028123096a035459f81171ba219040518c7907ee408c29188da8107008c00282e70462320c2ce402385ce19341858023000a03f4118808f010619d434085df05b2166a041c64d05ce0c3432681790ccd008e011864d05ce2434185402380aa023c011806990d62222011c53b011e128c16d805502660014326805505ce08cc11685530d72390428386191b65001618b82e705ee044c02888a30046194402a800506e2020c0448bb31376023c6f8809b045608c43b380691b6a0b244448b0f0faa0db40db40699db204fa011c005010602245d9831700aa26ec173808f0dce008c04d822f04620bdc4518069022602cc2b185cb0c2a31b483480ef13f5026e16d81331b69001602a86e7043e020c04483171146008c6f88b3f0d0e07f42e384cd1bba001422d8df4810b08ac3478d228107020c18b817c8107020c18b82e705ee0c5c0a6830881070154328862317660c5c173808f2036407c80980ad017a0bdc1fd80f513760dc46da857f05922aea02ac31700aa2fb402a82e7002202140418e9f02920584187809b013f1674001859e810b0b9c2d6408394da0044189896f05ce015417b814902c2048c6de81fa80ab020c18b814302560b9c02a87b510b60414091814d1ebe1934328859d013d020e0a1831705ce3d240a1831702560b9c047808501060dac32682f7020a053416a809f9bba2fdc1de81148107023c0418142810b0b9c328836b01070c5c11882e705ee29c40a38559010a021c04190a3013d050e18b83090d96194432682d500223172057c0af02461eba00fc01f001d04be06d8233001d042e0858b2c81e73a9c5b840e39dca3a8c51240e1896600ba065c22f0cc503163248e84814f0904040c325007101fe1628f01207d01c619185e30071)) (q (ReplayFast.packedGroup 6 0x12619f8a0c801f026c017808f00760014698837521be17248558699007e08c4119822d0c6e196c16d8389001e030416489d9120a3712007c7ad0d3e026c34e8049188206fc51585d3001e15ea024c2c5219900fe11886370cb61eb434f87a70e861ea42e485390c62033c4d5803f0092267c05883f9123213840c2800a8093033c31b80c10672267201fc9b10182266a01dc02f0b9214e4118808f01363ba43d387ad0e861a7c01d803d007e1a74272837b0be60fe4564403f811e00bc118803b0cae04640018ee90f5218c44af80b1144d00ee0178657011e08c401d81190006045c19f892318021714504403b807600bc118808f013600fc19f8a62807f3ba43d6869f019a00fc199833f01be2a5a01fca3f159217ca01dcee90f5a1a7c3d38743005e08c431b85c90a72026c01d80cf1356030462589a2807700bc118808f0cae026c08c80031a7a244c03e90770b8a00ce19f899a805f00840ae824701da026c010808f183e129a010c08f14f9003e2e48c3701d5002e0058059001e1bfa005c08f001600847538059095a00bc59586831d3a27340538a768043016459380e1001700fc010827b0016012401d803280430084029803f04622baa010c33b0042003c1a28a7680a700fc024800b0076292201fc049007e003c2e3800b1fa60572024c03f001e016c4d9863d004227340298049046203044d2405b807e014c024800f0042016453b903f0f4e1eb4389869f04622894044832f15810166007809e80a7003c010812c8093003c010812d0042012400786ff059204fa024c03f001e00cc31b85bb185a196c2e987a70f060124050809f0016003c01f863700422cac29f90d31eea31842c08b1f0442137c2534049807e057431b865b0f4e1e0c010800b009228947f58fa706ea0e0c04d8069024e165a024c03f0c6e196c3d3833f140e0ccc1fa4033801e2a8c05b8021804200fc0078840804300fc00580490462437c29c8021003600cc02989bd142a0a8c3308233045a23bc2ea818f15d9014e005804902ee2a840298033009200fc0058177046201640058a4716e6041c07d85d3093d0166024800b02ee27aa029c049001605dc4f580490b9200fc29c855f18da00cc2ea82310c6e1b4c052403380160124118801b00422bba00dc689003500860478049007e002c1188ee90f4e05dc86f8051006600c4010853d1516045c029832f148d014e31880770efd014629c85c90276018c7fe806b0545013e09d806d04ee3ff2024c00b116a2dc201dc03b023100fe0058af1068a2ecc554400f9766002e005800f01c2013c0298051001e002c0248ea7007e016c5508633067e289406280591165016e02d8aa28093014401f80e300ba014c027807116560e5c0248a2480e301740288053009e0cfc5038aa5071a012202ec0af001d0146027800f007e02bc3268eb700a21b9c21d823480a7013c007803f123e26144ae892d05860cfc4a080c905b62624360805d130d013e007800b007e01c402789ed00a62a8c02d80a716f1016e2f180b680a703cc0648b7b0b7a27b454d8b2905922de41d385d500f2314c2fa404f801e01c402d807501aa260c0278a9b063219341d3808105ce18cc4f58053126e2caa027c0d513d6027c02d807501aa013c4c18071097a1e34007800b01c229dc3228b2a809f013c00740d5801e1a0c06a84f108990356007800b095a1a0c74e802f00b601c404f84a705262caa040cb7f05262d5a03ac00f0016165403a8325177101d600786811f7602bc27b405b8016003c753805b0b1a0c7c7b0405b9d4e178c593400f807e003c0388b7d00b62cbc03a89930b8208240404075801e035452d807481ab003c01f85c116f901d6007805b165e088c007805b165e00fc5be807100ea311c040cb59070639c203ac00f007e2df452686331166262a02dc00f06762bc2005c00f00ea026c01f8071015e0c94085847f0242120402d800b16ce04245b8405b93ce04244f5400b864a008c087800b00b6035404082411531043e04d837f064a043c08b8b750b7639c2090c325015e008c090410b864a02bc011810b0243048432484d3005104864f08a91014e2d52085c08f0046042c4ae833f1281042e273809b021601c42e0854a8217023c011803f01c72a8c05bc33f16510166071810a809f033c5bf80a7154d00fe118800f009e02dc01f8a4d131627c45c08059058a0d4c5ac403f816e013c070803f18ee04b201fc0b703a604ac0388133144a273401f863518e204845954133816e0cec19f8c7714c904ae27284e912e502de047812b016e30aa095c08f0046013c096804f011e0b6c04d807101c602dc34e841b11fd02de011809f867e3c5a03ac023011e3662027c00f00ea000c5bb400f809e18dc007809f0256313c5b18bbf058a196c05b87a70e260fca04fc00f0256260c0018b4d19ea027c0b1814e8257003c0388c00801f013c038800f00ef19b431b8fe90b8a292a007c04f0e4a17bc099804f0e4a08cc24d822d0a7a003c0278725093601da027c12b0b8201c460084dd009e1df40a6414f89d2261a0a6c14d00e23004011804f045e08ac2e58f6908062602095c23100e2053c1188aeb02560536118814c829f2d34600404f8462013c0a6c24715460d14575404f846218c477487a7009e2bac4c2898d11d604ae19d812b1651) (ReplayFast.packedGroup 6 0x172c29f805300ae2d3403084fb0cb610743d385d30ede00ea030c027068a2b9202bc04f116a002c02983450011014e013800f0022008402780bb0c6229a454e8065084e251445a8aaa809f003c013801114f9007e29f8f7504a617ac0fa401185ce007c007805300222ecc009401180a6003c00f804f022200440138bb304122d1c4988b4b20ed014e828800f009e009c00f81110a7e194477487a70c622ecc51d8053129625dc3bf4053804e28ec5a6880c809f007c2bc858b0009007e00f880b0b96004429f86510c5e018402b847f000a014c02784411f4a185418b88ab01ca04f42b888f880c3003c405853f0ca218bc013888500a62d0a02bc5cb009e3e942f4853f0ca218bc029855504e6007c405800f1ad2015c279809103f207040de82f51c89015e29f86510c5e172c02985550516003c6b4880b110a2c4c00f824f000a009c4b09077062e12bc6e883f718f1013e115868e803f172c008853f0ca218bc2108ee9001e013c08b801f00a714fc328862f0872202c115822f0f75007e3d287c50f4e1dbc013800b139612ec1ed801f1f49013e405853f0ca22214317401f8ba63992008c00f0021005e6f883cb20d1003e2e48005046202d426c800f0462001411990df0b9202d41168035030a1e2400b89db09b20dd4862801f015101165b285a10cc225ea01fc0271262300201ec095000900de02b80f48067009c01b803f0066274419f89b6806700dc01f8045046200f4019899e807b18dc0028003019e234c25785c9046216fc02784d91dd203043d3803d13a61f2c27c904512262e92027c5390b9208c4002863106ea016c05c8919067e2452022c037007e273c19f89b4807f001400f803f046208cc11690df0a7a033c82889a70b7e082408b802f180100fe013905113e500de01b88ef020a082477487a70eb21b9c82889e9022e030a01bcee90f522ecc0138631006e274448c82310162267a01bc027006e0cec4e04037976600141188913006e234c00189ab123a300201bc2311dd21ea45d98631124202c44d3402f865e0022015c4dd089e045a013c027005600bc314842d0856172c115803f027500be0158549006e00bc08e8246807f021c0654037914600ae0158841026a129a015cee90f4e1e0c3ac8037005500ee2fb8e32806f22bc045402b9766170432b8ee90f4e1e0c3d480270c62153446b852b045e08ac01580610efe002c02284e912f203bc3f5848c8057009c0a188d8804f00fc01386891082152447783151385009e02985bb004e00fc4208ee90f4e1e0c17c85490cae372c18a8f23046a1f647f68551000200ac10a80e91b4a1664328804f0e021cec01b85d3007500de77487ad0d3e08e401b8da0809f3ba43d387831fda1eb434f870705f2092c12682bf009e4372029c027007e21044778105176624d41048a3f09ce1b9c6be8a44804f009c828803f80a600fc013405380a600fc51340538676014a033ca51026204a2029c009007f00fc0298bb3007d014e2a4802f09e612bc101811b02de037201fc1550b8218c40298ee90f521e9c3c1803f00ce154201fc03f00d6249c5d0806880d700fc77487a700a601ac080892a80d73ba43d3806b05860fd2035cee90f4e245c48e88bc807f3ba43d8872d0f4e00fc035810d123a084a035cb651dd21e9c0298631092100fe774803f0f4d01a6029817080cf0dd41be90bb01362e9c005405380ce014c77487a71766040423e405380a6280a033c0a30c6e0014250866f0cb61e9c3c180ff118d014e2a482f90c7a00bc420815d048e13cc3be865b0f4e1e0c02981650222154417c8383094d014e31e82f91082091c0ae84f30a921df432d87a70f0600bc0598053094e018e2e08c1280a71284029405b870e14e486f85c9045a1a640c2806d0275004602d8141062e0c4c011849d002205d202dc6e700b6018c107813680c7016c1238ce880bb091c08a8a7a80b708045d9820302ba29f202cc4810135014657f80590dce014202ccc07166e016455b88ef062a016c5b7800b15fe2ecc4ca88cd02f634cc828850680b7016c02c8ab680b7301c59b88ef062a016c5c3868b01a5016e6038b37062a0b9c5c387571906172c7914059868a2bfa026c2f9009a012a029c1271f2a221412a4051868a2ada027c2a10556097a024ca8b000900fe0808082800b008c002403b8dae3d04302401586360b82007c5c90a72013a002c02f0a72437c32b803b000a09642ac800f018e000c6058233045a198c04d812308a6119c54386550a0e18bc1788e1517da02fc4a1815702be0bea007c02f007600142ac8c0b0462023c04d800f007e18dc32d87a9002a249c46386310b6d005631b865b0f5a1c1c3d4823105b615646058631002a244c2db8918802b0b1400a403f813600bc047803b000a003c01f8637018100fe04d802f011e00ec002800f046200cc11882db0592005438487b11dd1003e11882db0ab2302c31b80cf0cb61eb4383800f002a0b0c02440158ab20994033896c801f18dc32d87a9046218c451680b112c9001601d802f0b9214e486f8231011e195c318809b1a62001485583750d3218dc32d87ad0f621c1c396803f001e005451680b912ca06140284015846608b469885c9011e0b6c1c4809b00920b0c77e826504be079c033823713b21a3433d8dc509ea11241e28cc10029))) (q (q (ReplayFast.packedGroup 6 0x276a001c003046201443fb8007002600c4038803d00ba0e0c00d87a10f0e1aac025833f010a0052003c0471766000c11887f7000e011c02e801b007a01143de875f0462014421288af01f1001e19d8003005e1a1c035907e80070184038803d00b6000c02887f7000e00b401080110706010c03682b0805b01c4016800f8676003a016c01b00e2016c01e80030fee018402880650ce61c6419d806f1035001e01380830e82001a001c02d000600ba016c0030139006e03a80570092126c2e2801b005a04bc04740758b8208c4028402d8676008200bc02d0676005a039c10510b6011a038cbb3008d01be046801a80db0f6c691804a8017135c005406b89d6002a034c5c10289017e2e5816c809b18cc49b404181920f8201ec05f00820c1c01e4005800a0132028c00500a1019e00280f680cb0014853404b800a012a030c0051389017e0028a5a80bb001442b405b800a0efa02bc0051341014e0028228809f00141db4041800a0102024c00514a9011e0028a80808b0014844403f800a364a01ec0051ac100de00288f6806b00145744033800a2db2018c005159500be0028b34805b001459d402b800a27e2013c005148100860028a2e803f00145c4401d800a2ac200dc005143d005e0028b02802b00145374013800a2b82008c00512cd003e0028956800f25f4002c0050462001c013800f002200241a280128023001c01388b5158a0d145d98a7a801f0054008800f004e0cec57d4011800a001c32f833b0066009c57e85bd00210056003802700120ce4009cbb31555004616480a0800b00540028011004e004c00b8a69156a0cbc19d8a7b11aa13745f04017800a001c0138345067e1c7c5624013802600560028011004e3042009c00f002200cc01380051c022bec1a28ab2800b001c0248013002a001c0028177005d0056003800502ee002400881b88027001c0028177022e195c0038005003600440108c00800b001c00984f3001e00dc29c85c921be195c0028233045a016c33d835b015a02f404b80150f8600c41b981c300e614740ad83d2802b0bd45e34013800e00dc77487a70092045c0088631127a00843bf40119766001e008800f003e00742e485390462001c0098015118e005c00890df046608b40028013080608c400e800f0066011460040178d3a0cec0fb4015862a23bc3458cc88027003c00f801d0022172429c8007045a08c400988ef06b6427c00a401380260044116823321be3ba43d380050c62005c015877e802f007400882310026005c0078033175e38040508067144d005e17787951801004e00e8011046216f42e28a50802300740088033003e00b40138013045e172c2ef86570d1a19ec115800f0b32001401a84ed062e1b9c42d811301a2035c30f8373000e36dc00b4035914613da008c011005a007400786570b32009c00f8ee90f4e001431889610efe16e4088805f1ed200f43738317095e37c419d8b20802300b400e800f0cae1664002802712ee1fcc5b48011007a26a417a81b0805b009c77487a90c6200b42dc85cb12622d4c34b402d804e007c6e5801d1dd21ea43188f69005a044436b8a0112621f642b1869702761d5c69c402d824a007a00ec01f062e0074016800f000a171c343893f0456007c173822f03020a5c74f85190b8e12bc089803508aa0a2c2b5403581ce024a016c01d003e08bc11885c71dd21e9c3b780270cae34e4016800b062e228c373885b022613dc4e58507020a1d2c6fa88c307b607fc2d7402d803e0c5c00e802d06de22542b9402d803a007c74f822b05ce08bc11885c7001e00cc0138657006a00b401885451bf60f9417f80d105160c240a48476806b007c74f8105045608bc11880270cae00fc84a80f1006a1b9c461403f803e003c8258614803b007401f8013003e011c002403f803a171c00f80051f62137401f8047a1be00ee116803b10c900fe77487a7004e18c449882af0efd00ee01880db140100762e3801f000a000c50084cd008e04ec31486230a8e3c8400e8864807323bc34489c28043298c1a281f6803f00ec1908033000a003c00f82310076008401c8209008a242c000824114c64144393803f066e282201fc0331322380449740218076007c86f8005025e00fc00f8231001e00cc0b98021008a1bf4007803f007600cc4a3899700fe41444c74021807e00ec007801f121608b411985390b92437c00286570c621ba43318ee900421ea400080b1131d00fe00f8231001e295c49985bd10fa286a01dc01f04622d3a01cc59101e9008617a82f1091e405a00fc02714fa003c01383210072414403d401192ee2d342508ff0801f00cc0078011003e00ec01f8021009e0bc48614021801e007c0138011004200ec01f862d09e6015c2188c1503223c5404c403f801e009c00880210076287400f81110a7e00fc02984311ade2d0c6008bbd1201014e00780270022008401d801f00a600fa02bc00f003e009c00880210076014e25780dc807f003c0138011003e00cc0278b53001e009c00880210076287400f8111007d013e0138631022a017450587411289007e02785cb003e1d5c01dc011001e009c674401f809e003c01380110042202c2e5853f0296007c01d864f18c2174c2f485eb083a13e4674868b092a02ac037847b0b6a3d0c859403b804e003c008863b0016) (ReplayFast.packedGroup 4 0x140c05784b109a6129c324805917c63762002ce410007001400188a3008d001610480038006023c00380050bde002418a801100aa012c2ea800b0c6a019c5cf8b9d004e44547bd82c51731002e00280090006023c18a801100aa012c2ea863f05ce23bc003800f00a6003400d877f0f9205443cc84f90cee1a2c2fa82bb06ae051c7c78fe50602002a008c003000e002400782e7062a0014006805300a201340258f231905002e01f800a801f000c1908201023620c40128f6b06ad003601e8003116a045a003c00d00060024118805111de0414003905100d2108c01940078006017c118805105ce0c540028653000e1f8c025400d800641440144009801a0d140078008801b003c00e4005801e00ac0068011001e004c00e80030d12004c6478cb10032023c00283ef05a1004e0018cb10072000c0478cb1006e00ea008c3210005001e6e58006801f4144001400d8006414400f40038006005c0228071001a003c008400d801a01c402e801b000600f40098071007a18d400d86970f0a08c403180508027008402786350ce61c6453a400d80e60cd431a8071007a006c2e78c230e061cac3cc875b008e0b9c011806105920d440f483170dce0cec01a83410846148c22388c50096194402a830b00a208dc26782630bb20032003c2e70456)) (q (ReplayFast.packedGroup 2 0x413c001800717720014753890b0b2612b467d9051135e29ac53e80010482002482f8a0300161afc0018ba30f161cb4341835102060132005c6c114fd0026001800520a2001c7538a6b135e242c000824110762ee42c98a7d0a5a04242818683095a199c31382f7020a025406c84a6800f000c00290510212) (ReplayFast.packedGroup 1 0x3064a000c0c180030002008c607800300020b9c326830d000a0c2c011901f063e04e4020867501fa3adc08f856a800b000c63b80228003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27191 : (runProg 6 (evenMask 217) (s27191,get4 s27191 0) p27191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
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
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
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
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4139 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z796 76),(R Z5190 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1977,Z6862,Z1977,Z1977⟩,⟨Z2911,(R Z7803 u104 104),Z2911,Z2911⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1098 u18 18),Z5441,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2244,(R Z7011 u104 104),Z2244,Z2244⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z431 65),Z4686,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,(R Z5579 u93 93),Z1375,Z1375⟩,⟨Z2428,(R (R Z7285 u52 52) u104 104),Z2428,Z2428⟩,Z3506⟩,⟨⟨Z625,(R Z5022 u48 48),Z625,Z625⟩,⟨Z1727,Z5835,Z1727,Z1727⟩,⟨(R Z2665 u99 99),(R Z7589 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4207,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5235,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,Z6885,Z2083,Z2083⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7830 u52 52) u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4447,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5481 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2279,Z7064,Z2279,Z2279⟩,Z3337⟩,⟨⟨(R u76 Z481 76),(R (R Z4914 u48 48) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5619,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2502 u104 104),Z7340,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3591⟩,⟨⟨Z669,(R Z5061 u84 84),Z669,Z669⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R Z2718 u84 84),(R (R Z7645 u28 28) u99 99),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z5275,Z926,Z926⟩,⟨Z2157,(R Z6910 u99 99),Z2157,Z2157⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z332 71),(R Z4562 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1191,(R Z5513 u93 93),Z1191,Z1191⟩,⟨(R Z2320 u61 61),(R (R Z7156 u52 52) u99 99),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3388⟩,⟨⟨(R u76 Z529 76),Z4958,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5666,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u121 Z2547 121),(R Z7382 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨(R Z704 u94 94),(R (R Z5109 u84 84) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1831,Z6767,Z1831,Z1831⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7717 u99 99),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4363,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5421 u93 93),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z2204,(R Z6964 u99 99),Z2204,Z2204⟩,Z3117⟩,⟨⟨(R u71 Z365 71),Z4628,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1234 u84 84),(R Z5549 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z7238 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3446⟩,⟨⟨(R u76 Z587 76),Z4985,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,(R Z5772 u48 48),Z1659,Z1659⟩,⟨Z2632,(R Z7461 u99 99),Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u71 Z746 71),(R Z5149 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1908,(R Z6829 u28 28),Z1908,Z1908⟩,⟨(R u117 Z2852 117),(R (R Z7754 u28 28) u104 104),(R u117 Z2852 117),(R u117 Z2852 117)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4167 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,(R Z5215 u48 48),Z800,Z800⟩,⟨(R u7 Z1987 7),(R Z6866 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2925 u104 104),(R Z7811 u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4424,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u18 18),(R Z5447 u48 48),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7021 u99 99),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R u126 Z3305 126)⟩,⟨⟨Z458,Z4700,Z458,Z458⟩,⟨(R Z1388 u95 95),Z5590,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2449,Z7296,Z2449,Z2449⟩,Z3515⟩,⟨⟨(R Z646 u93 93),Z5033,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,(R Z5850 u48 48),Z1746,Z1746⟩,⟨Z2697,(R Z7593 u28 28),Z2697,Z2697⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4226 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),Z6890,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2961 121),(R Z7843 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4459,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5486,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u76 Z2283 76),(R Z7077 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3355⟩,⟨⟨(R u90 Z486 90),Z4925,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u31 Z1461 31),Z5626,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2506 u104 104),(R Z7346 u99 99),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3613⟩,⟨⟨Z678,(R Z5067 u84 84),Z678,Z678⟩,⟨Z1787,Z6727,Z1787,Z1787⟩,⟨(R u117 Z2758 117),(R (R Z7671 u52 52) u99 99),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,Z5286,Z940,Z940⟩,⟨Z2173,(R Z6925 u99 99),Z2173,Z2173⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),Z4583,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R Z5518 u93 93),Z1200,Z1200⟩,⟨Z2326,Z7173,Z2326,Z2326⟩,Z3415⟩,⟨⟨(R u76 Z574 76),(R Z4966 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5691 u48 48),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2560,(R Z7416 u99 99),Z2560,Z2560⟩,Z3677⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5117 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1858,Z6775,Z1858,Z1858⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7729,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3882⟩⟩,⟨⟨⟨Z157,(R Z4372 u93 93),Z157,Z157⟩,⟨Z1028,(R Z5425 u93 93),Z1028,Z1028⟩,⟨Z2213,(R Z6982 u28 28),Z2213,Z2213⟩,(R Z3121 u122 122)⟩,⟨⟨Z387,(R Z4651 u48 48),Z387,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5557 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7247,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3456⟩,⟨⟨(R u76 Z591 76),Z4992,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1692 65),(R Z5796 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u52 52),(R Z7474 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3729⟩,⟨⟨Z761,(R (R Z5158 u48 48) u84 84),Z761,Z761⟩,⟨(R u38 Z1925 38),Z6835,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u117 Z2863 117),(R (R Z7760 u28 28) u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4183 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,(R Z5223 u93 93),Z804,Z804⟩,⟨(R u7 Z1996 7),(R Z6875 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u104 104),(R (R Z7821 u52 52) u99 99),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z287,Z4435,Z287,Z287⟩,⟨(R u82 Z1114 82),Z5465,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2271,(R Z7030 u104 104),Z2271,Z2271⟩,Z3318⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4723,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1392 u95 95),Z5608,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2453 u127 127),(R Z7302 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3524⟩,⟨⟨(R Z651 u93 93),(R Z5039 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1758,Z6057,Z1758,Z1758⟩,⟨Z2704,(R Z7605 u99 99),Z2704,Z2704⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4235,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5248,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u121 Z2121 121),Z6895,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z324 71),Z4475,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5492 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2287 76),(R (R Z7130 u28 28) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3375⟩,⟨⟨(R Z514 u12 12),Z4931,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1510 62),(R Z5633 u48 48),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2516 57),(R Z7358 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3642⟩,⟨⟨Z687,(R Z5089 u84 84),Z687,Z687⟩,⟨Z1818,(R Z6741 u99 99),Z1818,Z1818⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7693 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4344 u48 48),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z958,(R Z5295 u48 48),Z958,Z958⟩,⟨(R Z2185 u122 122),(R Z6936 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z340 7),Z4599,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,(R Z5524 u93 93),Z1217,Z1217⟩,⟨Z2336,(R Z7195 u99 99),Z2336,Z2336⟩,Z3424⟩,⟨⟨(R u76 Z578 76),(R (R Z4972 u48 48) u93 93),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5761 u48 48),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7437 u99 99),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3692⟩,⟨⟨(R u7 Z720 7),(R Z5121 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6791 u52 52),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u126 Z2816 126),(R Z7744 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3914⟩⟩,⟨⟨⟨Z164,(R Z4391 u93 93),Z164,Z164⟩,⟨(R Z1049 u53 53),Z5431,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2222,(R Z6993 u28 28),Z2222,Z2222⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z415 65),(R Z4663 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5564 u93 93),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u126 Z2386 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3471⟩,⟨⟨(R u76 Z595 76),Z5000,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),(R Z5817 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2646,(R Z7482 u104 104),Z2646,Z2646⟩,Z3737⟩,⟨⟨(R Z782 u48 48),(R Z5170 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u38 Z1937 38),(R (R Z6843 u28 28) u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2888,(R (R Z7764 u28 28) u52 52),Z2888,Z2888⟩,(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4199 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5229 u93 93),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2023 71),(R Z6879 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),(R (R (R Z7825 u52 52) u99 99) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4442 u48 48),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1129,Z5473,Z1129,Z1129⟩,⟨(R u76 Z2275 76),Z7060,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3324⟩,⟨⟨Z473,(R Z4908 u84 84),Z473,Z473⟩,⟨(R u90 Z1424 90),Z5612,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2490,(R Z7333 u28 28),Z2490,Z2490⟩,Z3534⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨Z1762,(R Z6493 u28 28),Z1762,Z1762⟩,⟨(R Z2714 u84 84),(R Z7623 u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4315 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z919,Z5268,Z919,Z919⟩,⟨(R u121 Z2128 121),(R Z6899 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),Z4495,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5501,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z7145 u99 99),Z2310,Z2310⟩,Z3382⟩,⟨⟨(R u76 Z522 76),(R Z4952 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u31 Z1554 31),Z5645,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7372 u104 104),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3649⟩,⟨⟨(R Z699 u94 94),(R (R Z5102 u84 84) u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1823,Z6756,Z1823,Z1823⟩,⟨Z2772,(R Z7705 u99 99),Z2772,Z2772⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z5305,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2189,(R Z6941 u104 104),Z2189,Z2189⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z5530 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),(R Z7225 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨(R u76 Z582 76),Z4979,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5766,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u82 Z2602 82),(R (R Z7446 u28 28) u99 99),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3708⟩,⟨⟨(R u71 Z733 71),(R Z5128 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6813 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u63 Z2833 63),(R (R Z7750 u28 28) u99 99),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3939⟩⟩,⟨⟨⟨Z194,(R (R Z4396 u48 48) u93 93),Z194,Z194⟩,⟨(R Z1070 u93 93),(R Z5436 u48 48),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2239 u99 99),(R Z6997 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z424 65),Z4675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R Z5570 u48 48) u93 93),Z1341,Z1341⟩,⟨Z2401,(R Z7270 u52 52),Z2401,Z2401⟩,Z3500⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨Z1714,Z5823,Z1714,Z1714⟩,⟨Z2661,(R Z7578 u28 28),Z2661,Z2661⟩,Z3753⟩,⟨⟨Z788,(R (R Z5176 u48 48) u84 84),Z788,Z788⟩,⟨(R u38 Z1945 38),(R Z6856 u99 99),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7798 u99 99) u104 104),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4154 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R Z5208 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1981 7),(R Z6863 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,(R Z7808 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4421,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1099 u18 18),Z5444,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2245,(R (R Z7017 u99 99) u104 104),Z2245,Z2245⟩,(R u126 Z3302 126)⟩,⟨⟨Z436,Z4687,Z436,Z436⟩,⟨Z1376,(R Z5584 u93 93),Z1376,Z1376⟩,⟨Z2438,(R Z7286 u104 104),Z2438,Z2438⟩,Z3509⟩,⟨⟨Z629,(R Z5029 u48 48),Z629,Z629⟩,⟨(R u38 Z1729 38),(R Z5838 u48 48),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2693,(R (R Z7590 u28 28) u99 99),Z2693,Z2693⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4215,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z5237,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2086 57),Z6886,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R Z7831 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4450,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z5482,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2280,(R Z7072 u28 28),Z2280,Z2280⟩,Z3351⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4922,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1433 90),Z5620,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2503,(R Z7341 u52 52),Z2503,Z2503⟩,Z3595⟩,⟨⟨Z670,(R Z5063 u84 84),Z670,Z670⟩,⟨Z1771,Z6723,Z1771,Z1771⟩,⟨(R u117 Z2746 117),(R (R Z7647 u28 28) u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z5277,Z930,Z930⟩,⟨Z2159,Z6920,Z2159,Z2159⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z333 71),Z4568,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R (R Z5514 u48 48) u93 93),Z1193,Z1193⟩,⟨(R Z2321 u61 61),(R Z7163 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3390⟩,⟨⟨Z535,(R Z4959 u48 48),Z535,Z535⟩,⟨(R u31 Z1564 31),Z5669,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨Z705,(R (R Z5112 u84 84) u93 93),Z705,Z705⟩,⟨Z1833,(R Z6772 u99 99),Z1833,Z1833⟩,⟨(R u62 Z2790 62),(R Z7723 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4364,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5422 u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2207,(R Z6966 u104 104),Z2207,Z2207⟩,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z366 71),Z4631,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R Z5552 u48 48) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2358 62),(R Z7241 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3447⟩,⟨⟨(R u76 Z588 76),Z4986,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),Z5777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z7462,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R (R Z5150 u48 48) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1909 117),Z6831,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2854 117),(R Z7756 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4168 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z801 76),Z5216,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1990 7),(R (R Z6867 u52 52) u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2926,(R Z7813 u52 52),Z2926,Z2926⟩⟩,⟨⟨Z247,Z4429,Z247,Z247⟩,⟨(R u82 Z1103 82),Z5448,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7027 u104 104),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,(R u126 Z3306 126)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4702,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1389 u95 95),(R Z5591 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2450 u127 127),(R Z7297 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3517⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨Z1752,Z5854,Z1752,Z1752⟩,⟨Z2698,(R Z7594 u28 28),Z2698,Z2698⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4227 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5242,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u121 Z2115 121),(R Z6891 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R (R Z7844 u52 52) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4462,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5488 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),Z7078,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3357⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R Z1472 u61 61),Z5627,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2507,Z7349,Z2507,Z2507⟩,Z3615⟩,⟨⟨Z679,(R Z5070 u84 84),Z679,Z679⟩,⟨Z1788,(R Z6729 u52 52),Z1788,Z1788⟩,⟨(R u117 Z2761 117),(R Z7683 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z5289,Z941,Z941⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z337 7),Z4590,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1201,(R Z5519 u93 93),Z1201,Z1201⟩,⟨Z2330,(R Z7178 u28 28),Z2330,Z2330⟩,Z3417⟩,⟨⟨(R u76 Z575 76),(R Z4967 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u31 Z1574 31),Z5695,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2581 u52 52),(R Z7421 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3679⟩,⟨⟨(R u7 Z714 7),(R Z5118 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1859,Z6785,Z1859,Z1859⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7732 u52 52),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3883⟩⟩,⟨⟨⟨Z160,(R Z4376 u93 93),Z160,Z160⟩,⟨Z1044,(R Z5426 u93 93),Z1044,Z1044⟩,⟨Z2215,(R Z6985 u99 99),Z2215,Z2215⟩,(R Z3123 u122 122)⟩,⟨⟨(R u1 Z389 1),(R Z4654 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5560 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z2377 126),(R (R Z7250 u28 28) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3458⟩,⟨⟨(R u76 Z592 76),Z4994,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1694 65),(R Z5797 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,(R Z7479 u104 104),Z2640,Z2640⟩,Z3732⟩,⟨⟨(R Z779 u12 12),(R (R Z5165 u48 48) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1928 38),Z6838,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u117 Z2864 117),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4184 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z5225 u93 93),Z808,Z808⟩,⟨(R u7 Z1997 7),(R (R Z6876 u52 52) u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u104 104),(R Z7822 u99 99),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨Z294,Z4439,Z294,Z294⟩,⟨(R u82 Z1115 82),(R Z5466 u48 48),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u76 Z2272 76),(R Z7032 u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3319⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4904 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1393 u95 95),Z5609,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2481,Z7303,Z2481,Z2481⟩,Z3528⟩,⟨⟨Z652,(R Z5040 u48 48),Z652,Z652⟩,⟨(R Z1759 u102 102),(R Z6061 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2706,(R Z7607 u104 104),Z2706,Z2706⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4243,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5249,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u121 Z2123 121),(R Z6896 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z325 71),Z4478,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z5494,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2288 76),(R (R Z7132 u28 28) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3376⟩,⟨⟨(R Z515 u12 12),Z4932,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1515 62),(R Z5635 u48 48),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2521 57),(R Z7359 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩,⟨⟨Z689,(R Z5094 u84 84),Z689,Z689⟩,⟨Z1819,(R Z6743 u104 104),Z1819,Z1819⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7694 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5300,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2186 u122 122),Z6938,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z341 7),Z4600,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R (R Z5525 u48 48) u93 93),Z1222,Z1222⟩,⟨Z2339,(R Z7200 u52 52),Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R Z4973 u93 93),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1649,Z5762,Z1649,Z1649⟩,⟨(R u82 Z2590 82),Z7440,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3694⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5122 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6808 u28 28),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2825,(R Z7745 u28 28),Z2825,Z2825⟩,Z3915⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4393 u48 48) u93 93),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u117 Z1053 117),Z5433,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2234,(R (R Z6994 u28 28) u99 99),Z2234,Z2234⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4666 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5566 u48 48) u93 93),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u126 Z2390 126),(R Z7256 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩,⟨⟨(R u76 Z596 76),Z5013,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1706 u99 99),(R Z5818 u48 48),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2648,(R Z7484 u52 52),Z2648,Z2648⟩,Z3738⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5172 u48 48) u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u38 Z1939 38),(R Z6844 u28 28),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7765 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4200 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5230 u93 93),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u38 Z2042 38),Z6880,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u57 Z2945 57),(R (R Z7826 u99 99) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4443 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5474 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2276,(R Z7061 u99 99),Z2276,Z2276⟩,Z3326⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4909 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u76 Z1426 76),Z5614,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2493,Z7335,Z2493,Z2493⟩,Z3550⟩,⟨⟨Z658,(R Z5058 u84 84),Z658,Z658⟩,⟨(R Z1763 u102 102),(R Z6513 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2715 u84 84),(R Z7624 u104 104),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z5269,Z921,Z921⟩,⟨Z2131,Z6900,Z2131,Z2131⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z329 71),Z4506,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5509 u93 93),Z1182,Z1182⟩,⟨(R Z2316 u61 61),(R Z7147 u104 104),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3384⟩,⟨⟨(R u76 Z523 76),Z4953,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5650,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2541 121),(R Z7377 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R Z701 u94 94),(R (R Z5103 u84 84) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1825,(R Z6757 u99 99),Z1825,Z1825⟩,⟨(R u62 Z2783 62),(R Z7707 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨Z2194,Z6942,Z2194,Z2194⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4612,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u84 84),(R Z5542 u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2346 u125 125),(R Z7233 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3441⟩,⟨⟨(R u76 Z583 76),Z4981,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5768 u48 48),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u82 Z2605 82),(R (R Z7448 u28 28) u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5129 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,Z6814,Z1871,Z1871⟩,⟨(R u63 Z2834 63),(R (R Z7751 u28 28) u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z3947 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5437,Z1076,Z1076⟩,⟨(R Z2240 u99 99),(R Z6998 u28 28),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1358 31),(R Z5572 u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u63 Z2413 63),(R (R Z7273 u99 99) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3501⟩,⟨⟨Z609,Z5018,Z609,Z609⟩,⟨(R u38 Z1723 38),Z5825,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2662 u99 99),(R Z7583 u104 104),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3754⟩,⟨⟨(R u76 Z790 76),(R Z5180 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1947 38),(R Z6858 u104 104),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2905,(R Z7799 u99 99),Z2905,Z2905⟩,(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4162 u48 48) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,Z5209,Z798,Z798⟩,⟨(R u7 Z1984 7),(R (R Z6864 u99 99) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,(R Z7809 u104 104),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1100,Z5445,Z1100,Z1100⟩,⟨Z2250,(R Z7018 u99 99),Z2250,Z2250⟩,(R u126 Z3303 126)⟩,⟨⟨Z440,Z4688,Z440,Z440⟩,⟨Z1377,Z5588,Z1377,Z1377⟩,⟨Z2440,(R Z7288 u52 52),Z2440,Z2440⟩,Z3510⟩,⟨⟨Z632,Z5030,Z632,Z632⟩,⟨Z1740,(R Z5840 u48 48),Z1740,Z1740⟩,⟨Z2694,(R Z7591 u28 28),Z2694,Z2694⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4219,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z7832 u52 52) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5483,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u76 Z2281 76),Z7074,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3352⟩,⟨⟨(R u90 Z483 90),(R Z4923 u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5623,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2504 u104 104),Z7342,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3606⟩,⟨⟨Z676,(R Z5065 u84 84),Z676,Z676⟩,⟨Z1773,(R Z6724 u99 99),Z1773,Z1773⟩,⟨(R u117 Z2755 117),(R (R Z7650 u28 28) u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z5282,Z932,Z932⟩,⟨Z2160,(R Z6922 u28 28),Z2160,Z2160⟩,(R u57 Z3033 57)⟩,⟨⟨Z334,Z4571,Z334,Z334⟩,⟨Z1195,(R Z5515 u93 93),Z1195,Z1195⟩,⟨Z2323,(R (R Z7165 u52 52) u104 104),Z2323,Z2323⟩,Z3412⟩,⟨⟨Z545,Z4960,Z545,Z545⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5673 u48 48),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7393 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3674⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,Z6773,Z1836,Z1836⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7725 u52 52) u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4370 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5423 u93 93),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z2209,(R Z6969 u52 52),Z2209,Z2209⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4643,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1250 57),(R Z5553 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7243 u104 104),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3449⟩,⟨⟨(R u76 Z589 76),Z4988,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1669 1),Z5781,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2635 u52 52),(R Z7463 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3725⟩,⟨⟨(R Z754 u95 95),(R Z5155 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u117 Z1914 117),(R Z6832 u99 99),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2855 117),(R (R Z7757 u28 28) u52 52),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z802 76),Z5219,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1993 7),(R Z6869 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u104 104),Z7814,(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u38 Z267 38),Z4431,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1105,Z5451,Z1105,Z1105⟩,⟨Z2269,(R Z7028 u104 104),Z2269,Z2269⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z462 u12 12),Z4703,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1390 u95 95),Z5595,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2451 u127 127),Z7299,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3519⟩,⟨⟨(R Z649 u93 93),(R Z5036 u48 48),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,Z5855,Z1753,Z1753⟩,⟨Z2700,(R (R Z7595 u28 28) u52 52),Z2700,Z2700⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4231,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5244,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7845 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4463,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5489 u48 48),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2285,(R Z7097 u28 28),Z2285,Z2285⟩,Z3359⟩,⟨⟨Z506,Z4929,Z506,Z506⟩,⟨(R u62 Z1504 62),Z5629,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2509 57),(R Z7356 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨Z680,(R Z5071 u84 84),Z680,Z680⟩,⟨Z1790,(R Z6738 u28 28),Z1790,Z1790⟩,⟨(R u117 Z2764 117),(R (R Z7690 u28 28) u99 99),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4342 u48 48),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z943,Z5290,Z943,Z943⟩,⟨Z2180,(R Z6927 u104 104),Z2180,Z2180⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z338 7),(R Z4594 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,(R Z5522 u93 93),Z1206,Z1206⟩,⟨Z2332,(R Z7186 u52 52),Z2332,Z2332⟩,Z3420⟩,⟨⟨(R u76 Z576 76),(R Z4969 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,(R Z5754 u48 48),Z1606,Z1606⟩,⟨(R (R Z2582 u18 18) u52 52),(R Z7434 u28 28),(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),(R Z5119 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1860,(R Z6786 u99 99),Z1860,Z1860⟩,⟨(R u126 Z2809 126),(R (R Z7741 u28 28) u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3899⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4383 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1046 u53 53),(R Z5428 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2219,(R Z6987 u104 104),Z2219,Z2219⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z392 1),(R Z4655 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5561 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩,⟨⟨(R u76 Z593 76),(R Z4995 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1695 65),(R Z5800 u48 48),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2643,(R Z7480 u104 104),Z2643,Z2643⟩,Z3733⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5166 u84 84),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u38 Z1931 38),(R Z6840 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2876 u127 127),(R (R Z7762 u28 28) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4195,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z5227 u93 93),Z811,Z811⟩,⟨(R u71 Z2018 71),(R Z6877 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2937 57),(R (R Z7823 u99 99) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4440,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u82 Z1121 82),Z5467,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2273,Z7033,Z2273,Z2273⟩,Z3322⟩,⟨⟨(R u76 Z470 76),(R Z4906 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 Z1421 90),(R Z5610 u48 48),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2486,Z7306,Z2486,Z2486⟩,Z3530⟩,⟨⟨Z653,Z5045,Z653,Z653⟩,⟨(R Z1760 u102 102),(R Z6409 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2709,(R (R Z7613 u99 99) u104 104),Z2709,Z2709⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4247,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5250,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u121 Z2125 121),Z6897,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z326 71),(R Z4486 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5496,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2289,(R Z7133 u28 28),Z2289,Z2289⟩,Z3378⟩,⟨⟨(R Z518 u12 12),Z4934,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5636 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2522 57),(R (R Z7360 u28 28) u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3645⟩,⟨⟨Z693,(R (R Z5095 u48 48) u84 84),Z693,Z693⟩,⟨Z1820,Z6744,Z1820,Z1820⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7695 u28 28) u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4348,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z966 u84 84),Z5301,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2187 u122 122),(R Z6939 u99 99),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R Z5526 u93 93),Z1223,Z1223⟩,⟨(R Z2342 u125 125),(R Z7217 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩,⟨⟨(R u76 Z580 76),(R Z4974 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1650,Z5763,Z1650,Z1650⟩,⟨(R u82 Z2596 82),(R Z7442 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),(R Z5124 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6810,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u63 Z2830 63),(R (R Z7746 u28 28) u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3923⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4394 u48 48) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u117 Z1056 117),Z5434,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2236 u99 99),(R Z6995 u28 28),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z421 65),(R Z4667 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5567 u48 48) u93 93),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u126 Z2393 126),(R Z7265 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3475⟩,⟨⟨(R u76 Z597 76),(R Z5014 u48 48),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,(R Z5820 u48 48),Z1712,Z1712⟩,⟨Z2657,Z7487,Z2657,Z2657⟩,Z3739⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z5173 u48 48) u84 84),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u38 Z1942 38),(R Z6845 u28 28),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7766 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4202,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5232 u93 93),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u38 Z2043 38),(R Z6881 u52 52),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u57 Z2946 57),(R Z7827 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4444 u48 48),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5475,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2277 76),Z7062,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3328⟩,⟨⟨(R u76 Z479 76),(R Z4911 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨Z2499,(R Z7336 u99 99),Z2499,Z2499⟩,Z3572⟩,⟨⟨Z663,(R (R Z5059 u84 84) u93 93),Z663,Z663⟩,⟨(R Z1764 u102 102),(R (R Z6561 u28 28) u52 52),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2716 u84 84),(R (R Z7625 u52 52) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4318,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R Z5270 u48 48),Z922,Z922⟩,⟨Z2136,Z6901,Z2136,Z2136⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z330 71),Z4554,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R Z5511 u93 93),Z1187,Z1187⟩,⟨(R Z2318 u61 61),(R (R Z7153 u99 99) u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3385⟩,⟨⟨(R u76 Z525 76),Z4954,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u31 Z1558 31),Z5664,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u121 Z2542 121),(R (R Z7378 u99 99) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3656⟩,⟨⟨(R Z702 u94 94),(R (R Z5107 u84 84) u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1827,(R Z6759 u104 104),Z1827,Z1827⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R Z7713 u99 99) u104 104),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4359,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z5418 u93 93),Z976,Z976⟩,⟨Z2196,Z6945,Z2196,Z2196⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),(R Z5543 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2348,(R Z7236 u52 52),Z2348,Z2348⟩,Z3443⟩,⟨⟨(R u76 Z585 76),Z4983,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5769 u48 48),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R Z2607 u122 122),(R Z7449 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3712⟩,⟨⟨(R u71 Z740 71),(R (R Z5131 u48 48) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1876 38),(R Z6816 u52 52),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u63 Z2843 63),(R (R (R Z7752 u28 28) u52 52) u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4403 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5438,Z1079,Z1079⟩,⟨(R Z2241 u99 99),(R (R Z6999 u28 28) u52 52),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u65 Z428 65),Z4683,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),(R Z5574 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2420 63),(R Z7274 u99 99),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3503⟩,⟨⟨Z620,Z5019,Z620,Z620⟩,⟨(R u38 Z1724 38),Z5826,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2663 u99 99),(R Z7586 u52 52),(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3756⟩,⟨⟨(R u76 Z791 76),(R Z5181 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u38 Z1948 38),Z6859,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2908,(R (R Z7801 u52 52) u99 99),Z2908,Z2908⟩,(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4163 u48 48) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z5214,Z799,Z799⟩,⟨(R u7 Z1986 7),(R Z6865 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2922,(R (R Z7810 u52 52) u104 104),Z2922,Z2922⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4423,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1101 u18 18),Z5446,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2256,(R (R Z7020 u52 52) u99 99),Z2256,Z2256⟩,(R u126 Z3304 126)⟩,⟨⟨Z447,Z4699,Z447,Z447⟩,⟨Z1381,Z5589,Z1381,Z1381⟩,⟨(R Z2448 u127 127),(R Z7292 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3512⟩,⟨⟨Z638,Z5031,Z638,Z638⟩,⟨Z1741,(R Z5841 u48 48),Z1741,Z1741⟩,⟨Z2695,(R (R Z7592 u28 28) u104 104),Z2695,Z2695⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4223,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R Z5240 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2095 57),Z6889,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7836 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4458,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5485,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,(R Z7075 u99 99),Z2282,Z2282⟩,Z3353⟩,⟨⟨(R u90 Z485 90),Z4924,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1439 76),(R Z5625 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2505 u104 104),(R Z7343 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3611⟩,⟨⟨Z677,(R (R Z5066 u48 48) u84 84),Z677,Z677⟩,⟨Z1779,(R Z6726 u104 104),Z1779,Z1779⟩,⟨(R u117 Z2757 117),(R (R Z7668 u99 99) u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4334,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z938,(R Z5285 u48 48),Z938,Z938⟩,⟨Z2161,Z6924,Z2161,Z2161⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z335 7),Z4580,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R Z5516 u93 93),Z1197,Z1197⟩,⟨Z2325,(R Z7168 u52 52),Z2325,Z2325⟩,Z3413⟩,⟨⟨(R u76 Z573 76),Z4961,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5680 u48 48),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7413 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3675⟩,⟨⟨(R u7 Z710 7),(R Z5115 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1843 u52 52),(R Z6774 u104 104),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7728 u52 52),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4371 u93 93),Z141,Z141⟩,⟨Z1023,(R (R Z5424 u48 48) u93 93),Z1023,Z1023⟩,⟨Z2210,(R Z6972 u28 28),Z2210,Z2210⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z386 u104 104),(R Z4650 u48 48),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5554 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u62 Z2367 62),(R Z7246 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩,⟨⟨(R u76 Z590 76),Z4989,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1672 1),Z5790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),Z7467,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3727⟩,⟨⟨Z758,(R Z5157 u84 84),Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z6834 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2857,(R (R Z7759 u28 28) u104 104),Z2857,Z2857⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4180 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z803 76),(R Z5222 u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1995 7),(R Z6874 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2928 u104 104),(R (R Z7818 u99 99) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z268,Z4434,Z268,Z268⟩,⟨(R u82 Z1108 82),Z5452,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2270,(R (R Z7029 u52 52) u104 104),Z2270,Z2270⟩,Z3317⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4704,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1391,Z5596,Z1391,Z1391⟩,⟨(R Z2452 u127 127),(R Z7300 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3521⟩,⟨⟨(R Z650 u93 93),(R Z5037 u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1754,Z5866,Z1754,Z1754⟩,⟨Z2703,(R Z7596 u28 28),Z2703,Z2703⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5245,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u121 Z2119 121),(R Z6894 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7847 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5491 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2286 76),(R Z7105 u52 52),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3373⟩,⟨⟨Z512,(R Z4930 u48 48),Z512,Z512⟩,⟨(R u62 Z1509 62),Z5630,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2515 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3620⟩,⟨⟨Z683,(R (R Z5088 u84 84) u93 93),Z683,Z683⟩,⟨Z1791,Z6740,Z1791,Z1791⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7692 u28 28) u104 104),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4343 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z5292 u48 48),Z954,Z954⟩,⟨(R Z2183 u122 122),Z6928,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z339 7),(R Z4595 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,(R Z5523 u93 93),Z1210,Z1210⟩,⟨Z2334,(R Z7192 u28 28),Z2334,Z2334⟩,Z3422⟩,⟨⟨(R u76 Z577 76),(R Z4971 u93 93),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1614 31),Z5755,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2584 u18 18) u52 52),Z7436,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3691⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5120 u48 48) u84 84),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1864,(R Z6788 u104 104),Z1864,Z1864⟩,⟨(R u126 Z2813 126),(R (R Z7743 u28 28) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4387 u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1047 u53 53),(R Z5429 u93 93),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2221,(R Z6990 u52 52),Z2221,Z2221⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z398 1),(R Z4662 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5563 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2384 126),(R Z7254 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3470⟩,⟨⟨(R u76 Z594 76),Z4996,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R (R Z7481 u52 52) u104 104),Z2644,Z2644⟩,Z3735⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R Z5169 u84 84),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u38 Z1935 38),(R (R Z6841 u28 28) u99 99),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2878,(R Z7763 u28 28),Z2878,Z2878⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5228 u48 48) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),Z6878,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R (R Z7824 u99 99) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4441 u48 48),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1126 u94 94),Z5470,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,(R Z7058 u28 28),Z2274,Z2274⟩,Z3323⟩,⟨⟨(R u90 Z472 90),(R (R Z4907 u84 84) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5611,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2487,(R Z7322 u28 28),Z2487,Z2487⟩,Z3531⟩,⟨⟨Z654,Z5048,Z654,Z654⟩,⟨(R Z1761 u102 102),(R Z6441 u52 52),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2713,(R (R Z7616 u52 52) u99 99),Z2713,Z2713⟩,Z3825⟩⟩,⟨⟨⟨Z35,(R Z4314 u93 93),Z35,Z35⟩,⟨Z917,Z5256,Z917,Z917⟩,⟨(R u121 Z2126 121),Z6898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5497,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R (R Z7135 u28 28) u52 52),Z2295,Z2295⟩,Z3380⟩,⟨⟨Z519,Z4935,Z519,Z519⟩,⟨(R u62 Z1520 62),Z5641,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2535 121),Z7371,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨Z696,(R Z5096 u84 84),Z696,Z696⟩,⟨Z1822,(R Z6746 u52 52),Z1822,Z1822⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7696 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨(R Z967 u84 84),Z5304,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2188 u122 122),Z6940,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3071⟩,⟨⟨(R u7 Z343 7),Z4603,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R Z5529 u93 93),Z1228,Z1228⟩,⟨(R Z2344 u125 125),(R Z7220 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3428⟩,⟨⟨(R u76 Z581 76),(R Z4977 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5765,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u82 Z2599 82),Z7443,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3707⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5125 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1868 u99 99),(R Z6811 u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2832,(R (R (R Z7749 u28 28) u99 99) u104 104),Z2832,Z2832⟩,Z3927⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4395 u48 48) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1062 117),Z5435,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2237 u99 99),(R (R Z6996 u28 28) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z422 65),(R Z4668 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5569 u48 48) u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2396 u102 102),(R Z7267 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3498⟩,⟨⟨(R u76 Z598 76),Z5015,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u38 Z1713 38),(R Z5821 u48 48),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2660 u99 99),(R Z7568 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3750⟩,⟨⟨(R u76 Z785 76),(R (R Z5175 u48 48) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u38 Z1943 38),(R (R Z6846 u28 28) u52 52),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7768 u28 28) u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5233 u93 93),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z2055 u48 48),Z6884,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2947 57),(R (R Z7828 u52 52) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4446,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5478,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u76 Z2278 76),(R Z7063 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3335⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4913 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u76 Z1430 76),Z5617,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2501 u104 104),Z7339,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3589⟩,⟨⟨Z667,(R Z5060 u84 84),Z667,Z667⟩,⟨Z1767,(R Z6565 u28 28),Z1767,Z1767⟩,⟨(R Z2717 u84 84),(R Z7628 u52 52),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4319,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z5274,Z924,Z924⟩,⟨Z2151,(R Z6907 u28 28),Z2151,Z2151⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z331 71),Z4559,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1189,(R Z5512 u93 93),Z1189,Z1189⟩,⟨(R Z2319 u61 61),(R Z7154 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3386⟩,⟨⟨(R u76 Z526 76),Z4956,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5665 u48 48),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7381 u52 52) u99 99),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3670⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5108 u48 48) u84 84) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1829,(R Z6762 u52 52),Z1829,Z1829⟩,⟨(R u62 Z2787 62),(R (R Z7716 u52 52) u99 99),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4360,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5419 u93 93),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z2198,(R Z6961 u28 28),Z2198,Z2198⟩,Z3114⟩,⟨⟨(R u71 Z363 71),Z4627,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),(R (R Z5544 u48 48) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u62 Z2354 62),Z7237,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3445⟩,⟨⟨(R u76 Z586 76),(R Z4984 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1658 u94 94),(R Z5771 u48 48),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2613,(R (R Z7451 u28 28) u52 52),Z2613,Z2613⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R Z5136 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1897 u53 53),Z6821,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2848 u53 53),(R (R Z7753 u28 28) u99 99),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4411 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1097 u18 18),Z5440,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2242,(R Z7009 u99 99),Z2242,Z2242⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z430 65),Z4684,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5575 u93 93),Z1369,Z1369⟩,⟨(R Z2423 u48 48),(R (R Z7276 u52 52) u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3505⟩,⟨⟨Z621,Z5021,Z621,Z621⟩,⟨Z1726,Z5829,Z1726,Z1726⟩,⟨(R Z2664 u99 99),Z7587,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3763⟩,⟨⟨(R u76 Z795 76),(R Z5185 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u38 Z1949 38),(R Z6861 u52 52),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2909,(R Z7802 u99 99),Z2909,Z2909⟩,(R Z4138 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27191 ok27191)
